import M15_V607T_ScaledTransport

/-! Uniform Cauchy estimates in the actual moving matching region.
The constant term is the exact zero-energy solution; every positive
frequency coefficient is estimated after subtracting the fixed global data. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def movingCentralTaylor (v : State) (w : ℂ) (d : ℝ) (N : ℕ) : State :=
  ∑ m ∈ Finset.range N, w^m • g.innerCoefficient c v d m

theorem scaled_coefficient_and_remainder :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (d : ℝ), 8≤d →
      (∀ m : ℕ, 0<m → ‖g.innerCoefficient c v d m‖≤C*‖v‖/d*(d/2)^m) ∧
      ∀ (w : ℂ), ‖w‖*d≤1 → ∀ N : ℕ, 0<N →
        ‖g.innerFrame c v w d-g.movingCentralTaylor c v w d N‖≤
          2*(C*‖v‖/d)*(‖w‖*d/2)^N := by
  obtain ⟨C,hC,h⟩ := g.scaled_inner_matching c 2 (by norm_num)
  refine ⟨C,hC,fun v d hd => ?_⟩
  have hd0 : 0<d := by linarith
  let P := g.asymptoticData c v
  let F := fun w : ℂ => g.innerFrame c v w d-P
  have hF : Differentiable ℂ F := (g.innerFrame_entire c v d).sub (differentiable_const P)
  let R := 2/d
  have hR : 0<R := by dsimp [R]; positivity
  have hRi : R⁻¹=d/2 := by simp [R,inv_div]
  have hb (w : ℂ) (hw : ‖w‖=R) : ‖F w‖≤C*‖v‖/d := by
    apply h v w d (by linarith)
    rw [hw]
    dsimp [R]
    field_simp
  have hpos (m : ℕ) (hm : 0<m) : fixedTaylor F m=g.innerCoefficient c v d m := by
    unfold F innerCoefficient
    rw [fixedTaylor_sub (g.innerFrame_entire c v d) (differentiable_const P),
      fixedTaylor_constant_positive P hm,sub_zero]
  refine ⟨fun m hm => ?_,fun w hw N hN => ?_⟩
  · rw [← hpos m hm,← hRi]
    exact fixedTaylor_bound hF hR hb m
  · have hratio : ‖w‖/R=‖w‖*d/2 := by rw [div_eq_mul_inv,hRi]; ring
    have hwr : ‖w‖/R≤1/2 := by rw [hratio]; linarith
    have hr := fixedTaylor_remainder hF hR (by positivity) hb hwr N
    have heq : (∑ m ∈ Finset.range N,w^m • fixedTaylor F m)=
        g.movingCentralTaylor c v w d N-P := by
      unfold movingCentralTaylor
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hN),
        ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hN)]
      have hp : (∑ m ∈ (Finset.range N).erase 0,w^m • fixedTaylor F m)=
          ∑ m ∈ (Finset.range N).erase 0,w^m • g.innerCoefficient c v d m := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hpos m (Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1)]
      rw [hp,fixedTaylor_zero hF,g.innerCoefficient_zero]
      simp only [pow_zero,one_smul,F]
      abel
    rw [heq,hratio] at hr
    convert hr using 1
    dsimp [F]
    congr 1
    abel

theorem scaled_central_geometric :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (w : ℂ) (d : ℝ), 8≤d →
      ‖w‖*d≤1 → ∀ N : ℕ, 0<N →
      ‖g.innerFrame c v w d-g.movingCentralTaylor c v w d N‖≤
        2*(C*‖v‖/d)*(1/2:ℝ)^N := by
  obtain ⟨C,hC,h⟩ := g.scaled_coefficient_and_remainder c
  refine ⟨C,hC,fun v w d hd hw N hN => (h v d hd).2 w hw N hN |>.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) N

theorem scaled_central_radial_accuracy :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (w : ℂ) (d : ℝ), 8≤d →
      ‖w‖*d≤1 → ∀ j p N : ℕ, d≤2^j → j*p≤N → 0<N →
      ‖g.innerFrame c v w d-g.movingCentralTaylor c v w d N‖≤
        2*(C*‖v‖/d)*(d⁻¹)^p := by
  obtain ⟨C,hC,h⟩ := g.scaled_central_geometric c
  refine ⟨C,hC,fun v w d hd hw j p N hj hN hn => (h v w d hd hw N hn).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (1/2:ℝ)^N ≤ (1/2:ℝ)^(j*p) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    _ = ((2:ℝ)^j)⁻¹ ^ p := by rw [pow_mul,one_div,inv_pow]
    _ ≤ (d⁻¹)^p := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hj) p

end M15.Normalized.ComplexGeometry.LogGeometry
