import M15_V607U_HomogeneousMoving

/-! Absolute all-cover accuracy for moving central Taylor polynomials,
using point-specific certified starting orders and a common dyadic
refinement. The outgoing frame is exact; the independent homogeneous
perturbation estimate is available for subsequent approximations. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold

theorem homogeneous_dyadic_seed_exists {a b : ℕ→ℂ} {A B : ℂ} {K ε : ℝ}
    (_hK : 0≤K) (hε : 0<ε) (hA : A≠0) (hB : B≠0)
    (h : ∀ N : ℕ, 0<N → ‖A-a N‖≤K*(1/2:ℝ)^N ∧ ‖B-b N‖≤K*(1/2:ℝ)^N) :
    ∃ N : ℕ, 0<N ∧ quotientCertificate (a N) (b N) (4*(K*(1/2:ℝ)^N)) ε := by
  have hlim : Tendsto (fun N : ℕ => K*(1/2:ℝ)^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).const_mul K
  have ha : Tendsto a atTop (𝓝 A) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    rw [norm_sub_rev]
    exact (h N (by omega)).1
  have hb : Tendsto b atTop (𝓝 B) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    rw [norm_sub_rev]
    exact (h N (by omega)).2
  have hE : Tendsto (fun N : ℕ => 4*(K*(1/2:ℝ)^N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul 4
  have hh := quotientCertificate_eventually ha hb hE hA hB hε
  exact (hh.and (eventually_ge_atTop (1:ℕ))).exists.imp fun N hN => ⟨by omega,hN.1⟩

theorem homogeneous_dyadic_seed_refines {a b : ℕ→ℂ} {A B : ℂ} {K ε : ℝ}
    (hK : 0≤K) {N : ℕ} (hN : 0<N)
    (h : ∀ N : ℕ, 0<N → ‖A-a N‖≤K*(1/2:ℝ)^N ∧ ‖B-b N‖≤K*(1/2:ℝ)^N)
    (hc : quotientCertificate (a N) (b N) (4*(K*(1/2:ℝ)^N)) ε) (m : ℕ) :
    a (N+m)≠0 ∧ b (N+m)≠0 ∧
      ‖B/A-b (N+m)/a (N+m)‖≤2*ε*(1/2:ℝ)^m ∧
      ‖A/B-a (N+m)/b (N+m)‖≤2*ε*(1/2:ℝ)^m := by
  obtain ⟨ha,hb⟩ := h N hN
  obtain ⟨hx,hy⟩ := h (N+m) (by omega)
  rw [pow_add,← mul_assoc] at hx hy
  exact dyadic_refinement_pair (by positivity : 0≤K*(1/2:ℝ)^N)
    (by positivity : 0≤(1/2:ℝ)^m) (pow_le_one₀ (by norm_num) (by norm_num))
    hc ha hb hx hy

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem homogeneous_moving_cover_accuracy (R : ℝ) (hR : 0<R)
    (x : ℝ) (hx : 0<x) (hd : 8≤g.generator.distance x)
    (he : ‖energy (g.movingZ x)‖≤R/4) :
    ∃ start : ℤ→ℕ, ∀ j : ℤ,
      let ζ := deck j (g.movingZ x)
      let d := g.generator.distance x
      let w := ((1/d:ℝ):ℂ)
      let z := g.homogeneousMovingFrame c ζ w d
      g.W c ζ≠0 → 0<start j ∧ ∀ m : ℕ,
        let A := g.homogeneousTaylorA c w d (start j+m) z
        let B := g.homogeneousTaylorB c w d (start j+m) z
        A≠0 ∧ B≠0 ∧
          ‖g.impedance c ζ-B/A‖≤(1/2:ℝ)^m ∧
          ‖g.admittance c ζ-A/B‖≤(1/2:ℝ)^m ∧
          ‖g.projectiveOp c R ζ-g.finitePartProjectiveOp c R (energy ζ) A B‖≤(1/2:ℝ)^m := by
  classical
  obtain ⟨C,hC,h⟩ := g.homogeneousTaylor_all_sheets c x hx hd
  let d := g.generator.distance x
  let w := ((1/d:ℝ):ℂ)
  let Z := fun j : ℤ => deck j (g.movingZ x)
  let z := fun j : ℤ => g.homogeneousMovingFrame c (Z j) w d
  let a := fun j N => g.homogeneousTaylorA c w d N (z j)
  let b := fun j N => g.homogeneousTaylorB c w d N (z j)
  let K := fun j => C*‖z j‖/d
  let S := 1+4*g.coreCauchyEnvelope c R
  have hS : 1≤S := by dsimp [S]; linarith [g.coreCauchyEnvelope_pos c R]
  have hS0 : 0<S := zero_lt_one.trans_le hS
  let ε := 1/(2*S)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hd0 : 0<d := by change 8≤d at hd; linarith
  have hbnd (j : ℤ) (N : ℕ) (hN : 0<N) :
      ‖g.centerA c (Z j)-a j N‖≤K j*(1/2:ℝ)^N ∧
      ‖g.centerB c (Z j)-b j N‖≤K j*(1/2:ℝ)^N := h j N hN
  have hseed (j : ℤ) (hw : g.W c (Z j)≠0) :
      ∃ N : ℕ, 0<N ∧ quotientCertificate (a j N) (b j N) (4*(K j*(1/2:ℝ)^N)) ε := by
    obtain ⟨ha,hb⟩ := g.center_ne_of_W c hw
    exact homogeneous_dyadic_seed_exists (by dsimp [K]; positivity) hε ha hb (hbnd j)
  let start := fun j => if hw : g.W c (Z j)≠0 then Nat.find (hseed j hw) else 1
  refine ⟨start,fun j => ?_⟩
  dsimp only
  intro hw
  change g.W c (Z j)≠0 at hw
  have hstart : 0<start j ∧ quotientCertificate (a j (start j)) (b j (start j)) (4*(K j*(1/2:ℝ)^(start j))) ε := by
    dsimp only [start]
    rw [dif_pos hw]
    exact Nat.find_spec (hseed j hw)
  refine ⟨hstart.1,fun m => ?_⟩
  obtain ⟨an,bn,hi,hj⟩ := homogeneous_dyadic_seed_refines (by dsimp [K]; positivity)
    hstart.1 (hbnd j) hstart.2 m
  change ‖g.impedance c (Z j)-b j (start j+m)/a j (start j+m)‖≤_ at hi
  change ‖g.admittance c (Z j)-a j (start j+m)/b j (start j+m)‖≤_ at hj
  have heps : 2*ε*(1/2:ℝ)^m=(1/2:ℝ)^m/S := by dsimp [ε]; field_simp [hS0.ne'] <;> ring
  rw [heps] at hi hj
  have hu := div_le_self (show 0≤(1/2:ℝ)^m by positivity) hS
  refine ⟨an,bn,hi.trans hu,hj.trans hu,?_⟩
  let e := energy (Z j)
  let A := a j (start j+m)
  let B := b j (start j+m)
  change ‖g.projectiveOp c R (Z j)-g.finitePartProjectiveOp c R e A B‖≤_
  unfold projectiveOp finitePartProjectiveOp
  rw [show g.crossOp c R e+g.admittance c (Z j) • g.evenOp c R e+g.impedance c (Z j) • g.oddOp c R e-
    (g.crossOp c R e+(A/B) • g.evenOp c R e+(B/A) • g.oddOp c R e)=
    (g.admittance c (Z j)-A/B) • g.evenOp c R e+(g.impedance c (Z j)-B/A) • g.oddOp c R e by
      simp only [sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) (ContinuousLinearMap.opNorm_smul_le _ _)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))).trans ?_
  rw [← mul_add]
  have he' : ‖e‖≤R/4 := by simpa only [e,Z,energy,deck_exp] using he
  have hs := g.resummedCoreScale_envelope c R hR he'
  have hsum : ‖g.evenOp c R e‖+‖g.oddOp c R e‖≤S := by
    change 1+‖g.evenOp c R e‖+‖g.oddOp c R e‖≤S at hs
    linarith
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hS0.ne'] <;> ring)

end M15.Normalized.ComplexGeometry.LogGeometry
