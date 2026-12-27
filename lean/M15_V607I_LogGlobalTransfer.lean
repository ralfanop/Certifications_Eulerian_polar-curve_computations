import M15_V607I_FiniteSheetTransfer

/-! Actual endpoint log polynomials are transported without an assumed
approximate-denominator nonvanishing. For fixed independent truncation
orders, this follows from the mixed error and the linear parity bound. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

def logEndpointError (E H : ℕ→ℝ) (d : ℝ) (N L : ℕ) : ℝ :=
  E N*(1/d^2)^(N+1)+∑ j ∈ Finset.range (N+1),
    H j*(Real.log (Real.log d)/Real.log d)^L*(1/d^2)^j

theorem logEndpointError_nonneg {E H : ℕ→ℝ} (hE : ∀ j, 0≤E j) (hH : ∀ j, 0≤H j)
    {d : ℝ} (hd : Real.exp 1≤d) (N L : ℕ) :
    0≤logEndpointError E H d N L := by
  have hd0 := (Real.exp_pos 1).trans_le hd
  have hl : 1≤Real.log d := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hd
  have hll : 0≤Real.log (Real.log d) := Real.log_nonneg hl
  unfold logEndpointError
  apply add_nonneg (mul_nonneg (hE N) (by positivity))
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hH j) (by positivity)) (by positivity))

theorem logEndpointError_bounded {E H : ℕ→ℝ} (hE : ∀ j, 0≤E j) (hH : ∀ j, 0≤H j)
    {d : ℝ} (hd : Real.exp 1≤d) (N L : ℕ) :
    logEndpointError E H d N L≤E N+∑ j ∈ Finset.range (N+1), H j := by
  have hd0 := (Real.exp_pos 1).trans_le hd
  have hd1 : 1≤d := (Real.one_le_exp_iff.mpr (by norm_num)).trans hd
  have hl : 1≤Real.log d := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hd
  have hl0 := zero_lt_one.trans_le hl
  have hll : 0≤Real.log (Real.log d) := Real.log_nonneg hl
  have ht : Real.log (Real.log d)/Real.log d≤1 := by
    apply (div_le_one hl0).mpr
    linarith [Real.log_le_sub_one_of_pos hl0]
  have hr : 1/d^2≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
  unfold logEndpointError
  apply add_le_add
  · exact mul_le_of_le_one_right (hE N) (pow_le_one₀ (by positivity) hr)
  · apply Finset.sum_le_sum
    intro j hj
    have h1 := mul_le_of_le_one_right (hH j) (pow_le_one₀ (by positivity) ht (n:=L))
    exact (mul_le_of_le_one_right (mul_nonneg (hH j) (by positivity) : 0≤H j*(Real.log (Real.log d)/Real.log d)^L)
      (pow_le_one₀ (by positivity) hr (n:=j))).trans h1

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ}
variable (m : MovingFamily g c 0)

def logPolynomialMomentum (_m : MovingFamily g c 0)
    (p : FormalMultilinearSeries ℝ LogTriple ℂ) (x : ℝ) (N L : ℕ) : ℂ :=
  I*g.movingQ x-logPolynomialEndpoint p g.generator x N L/(g.generator.distance x:ℂ)^3

theorem logPolynomialMomentum_bound :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) (movingPotentialLogGerm k n c z)) ∧
      ∀ L : ℕ, ∃ T : ℝ, 1≤T ∧ ∃ E H : ℕ→ℝ, (∀ j, 0≤E j) ∧ (∀ j, 0≤H j) ∧
        ∀ x≥T, ∀ hx : m.cutoff<x, ∀ N : ℕ,
          ‖m.exactLogMomentum hx-m.logPolynomialMomentum p x N L‖ ≤
            logEndpointError E H (g.generator.distance x) N L/g.generator.distance x^3 := by
  obtain ⟨p,hp,h⟩ := actual_log_polynomial_endpoint_mixed g.hk g.hn c
  obtain ⟨S,hS,hr⟩ := m.realRay_eventual_regular
  refine ⟨p,hp,fun L => ?_⟩
  obtain ⟨T,hT,E,H,hE,hH,hL⟩ := h L
  refine ⟨max T S,hT.trans (le_max_left _ _),E,H,hE,hH,fun x hx hx' N => ?_⟩
  have hD := g.movingD_pos (m.pos_of_cutoff hx')
  have hf := (hr x ((le_max_right _ _).trans hx) hx').1
  have hd : (m.realRay hx').R<x := (m.realRay_R hx').trans_lt (m.ray_lt hx')
  have hb := hL x ((le_max_left _ _).trans hx) (m.realRay hx') hd N
  have hm := (m.realRay hx').endpoint_logMomentum_error g.hk (m.pos_of_cutoff hx') hf
    (logPolynomialEndpoint p g.generator x N L)
  unfold exactLogMomentum logPolynomialMomentum logEndpointError
  rw [← (m.realRay hx').logarithmicMomentum_eq hf]
  exact hm.le.trans (div_le_div_of_nonneg_right hb (by positivity))

/-- Unconditional error bounds for the actual scalar ratios and the
weighted operator, for each fixed pair of independent truncation orders.
In particular the approximate denominators are nonzero eventually. -/
theorem logPolynomialGlobal_bounds (R : ℝ) (hR : 0<R) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) (movingPotentialLogGerm k n c z)) ∧
      ∀ L : ℕ, ∃ E H : ℕ→ℝ, (∀ j, 0≤E j) ∧ (∀ j, 0≤H j) ∧
        ∃ K : ℝ, 0<K ∧ ∀ N : ℕ, ∀ᶠ x : ℝ in atTop,
          let d := g.generator.distance x
          let e := LogGeometry.energy (g.movingZ x)
          let b := m.logPolynomialMomentum p x N L
          g.transferA c e d b≠0 ∧ g.transferB c e d b≠0 ∧
          ‖g.impedance c (g.movingZ x)-g.transferImpedance c e d b‖≤K*logEndpointError E H d N L/d ∧
          ‖g.admittance c (g.movingZ x)-g.transferAdmittance c e d b‖≤K*logEndpointError E H d N L/d ∧
          ‖g.projectiveOp c R (g.movingZ x)-g.transferOp c R e d b‖≤K*logEndpointError E H d N L/d := by
  obtain ⟨p,hp,h⟩ := m.logPolynomialMomentum_bound
  obtain ⟨C,δ,M,hC,hδ,hM,hglobal⟩ := g.finite_sheet_momentum_global c {0} R hR
  obtain ⟨S,hS,hreg⟩ := m.realRay_eventual_regular
  let K := (max 1 M)*2/δ^2
  have hK : 0<K := by unfold K; positivity
  refine ⟨p,hp,fun L => ?_⟩
  obtain ⟨T,hT,E,H,hE,hH,hL⟩ := h L
  refine ⟨E,H,hE,hH,K,hK,fun N => ?_⟩
  let D := E N+∑ j ∈ Finset.range (N+1), H j
  have hD : 0≤D := add_nonneg (hE N) (Finset.sum_nonneg (fun j _ => hH j))
  have hdist := real_distance_atTop g.hk n
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop S,eventually_gt_atTop m.cutoff,
    hdist.eventually (eventually_ge_atTop (max (Real.exp 1) (2*C*D/δ+1))),hglobal] with x hx hxS hx' hd hg
  dsimp only
  let d := g.generator.distance x
  let e := LogGeometry.energy (g.movingZ x)
  let a := m.exactLogMomentum hx'
  let b := m.logPolynomialMomentum p x N L
  let ε := logEndpointError E H d N L
  have hd1 := (le_max_left (Real.exp 1) (2*C*D/δ+1)).trans hd
  have hd0 : 0<d := (Real.exp_pos 1).trans_le hd1
  have hdD : 2*C*D/δ+1≤d := (le_max_right (Real.exp 1) (2*C*D/δ+1)).trans hd
  have hε := logEndpointError_nonneg hE hH hd1 N L
  have hεD : ε≤D := logEndpointError_bounded hE hH hd1 N L
  have ha : ‖a-b‖≤ε/d^3 := hL x hx hx' N
  have he : ‖a-b‖≤δ/(2*C*d^2) := by
    refine ha.trans ((div_le_div_of_nonneg_right hεD (by positivity)).trans ?_)
    apply (div_le_div_iff₀ (by positivity : 0<d^3) (by positivity : 0<2*C*d^2)).mpr
    have hh : 2*C*D≤δ*d := by
      have hh' := (div_le_iff₀ hδ).mp (show 2*C*D/δ≤d by linarith)
      simpa [mul_comm] using hh'
    have HH := mul_le_mul_of_nonneg_right hh (sq_nonneg d)
    convert HH using 1 <;> ring
  have hf := (hreg x hxS hx').1
  have hae : g.movingSheetMomentum c 0 x=a := by
    unfold LogGeometry.movingSheetMomentum
    rw [LogGeometry.deck_zero,m.realRay_logMomentum_global hx' hf]
  have htrans := hg 0 (by simp) b
  dsimp only at htrans
  rw [LogGeometry.deck_zero,hae] at htrans
  obtain ⟨_,_,hAn,hBn,hI,hA,hOp⟩ := htrans he
  have hscalar : (2*d^2/δ^2)*‖a-b‖≤K*ε/d := by
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
    calc
      _ = (2/δ^2)*ε/d := by field_simp [hd0.ne',hδ.ne']; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hd0.le
        exact mul_le_mul_of_nonneg_right (by unfold K; rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)) hε
  have hoperator : (M*(2*d^2/δ^2))*‖a-b‖≤K*ε/d := by
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
    calc
      _ = (M*2/δ^2)*ε/d := by field_simp [hd0.ne',hδ.ne']; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hd0.le
        exact mul_le_mul_of_nonneg_right (by unfold K; gcongr; exact le_max_right _ _) hε
  exact ⟨hAn,hBn,hI.trans hscalar,hA.trans hscalar,hOp.trans hoperator⟩

end MovingFamily
end M15.Normalized.ComplexGeometry
