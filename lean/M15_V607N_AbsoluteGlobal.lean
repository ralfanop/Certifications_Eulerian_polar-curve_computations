import M15_V607N_AbsoluteEndpoint
import M15_V607I_LogGlobalTransfer

/-! Canonical absolute radial endpoint log polynomials are transported without an assumed
approximate-denominator nonvanishing. For fixed independent truncation
orders, this follows from the mixed error and the linear parity bound. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

def absoluteMixedError (E d : ℝ) (N L : ℕ) : ℝ :=
  E*(1/d^2)^(N+1)+((N:ℝ)+1)/(Real.log d)^L

theorem absoluteMixedError_nonneg {E d : ℝ} (hE : 0≤E) (hd : Real.exp 1≤d) (N L : ℕ) :
    0≤absoluteMixedError E d N L := by
  have hl : 1≤Real.log d := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hd
  unfold absoluteMixedError
  positivity

theorem absoluteMixedError_bounded {E d : ℝ} (hE : 0≤E) (hd : Real.exp 1≤d) (N L : ℕ) :
    absoluteMixedError E d N L≤E+(N:ℝ)+1 := by
  have hd0 := (Real.exp_pos 1).trans_le hd
  have hd1 : 1≤d := (Real.one_le_exp_iff.mpr (by norm_num)).trans hd
  have hl : 1≤Real.log d := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hd
  have hrl : 1/d^2≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hlp : 1≤(Real.log d)^L := one_le_pow₀ hl
  have hb := mul_le_of_le_one_right hE (pow_le_one₀ (by positivity) hrl (n:=N+1))
  have hc := div_le_self (show 0≤(N:ℝ)+1 by positivity) hlp
  unfold absoluteMixedError
  linarith

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ}
variable (m : MovingFamily g c 0)
include m

/-- Transfer every canonical principal outgoing radial sector, truncated
at an independently chosen logarithmic order, to the actual global ratios
and bounded-core resolvent. No approximate-denominator hypothesis. -/
theorem absolutePrincipalGlobal_accuracy (R : ℝ) (hR : 0<R) :
    ∃ K : ℝ, 0<K ∧ ∀ N L : ℕ, ∃ E : ℝ, 0≤E ∧ ∀ᶠ x : ℝ in atTop,
      let d := g.generator.distance x
      let e := LogGeometry.energy (g.movingZ x)
      let b := absoluteJostMomentum (g:=g) (c:=c) x N L
      g.transferA c e d b≠0 ∧ g.transferB c e d b≠0 ∧
      ‖g.impedance c (g.movingZ x)-g.transferImpedance c e d b‖≤K*absoluteMixedError E d N L/d ∧
      ‖g.admittance c (g.movingZ x)-g.transferAdmittance c e d b‖≤K*absoluteMixedError E d N L/d ∧
      ‖g.projectiveOp c R (g.movingZ x)-g.transferOp c R e d b‖≤K*absoluteMixedError E d N L/d := by
  obtain ⟨C,δ,M,hC,hδ,hM,hglobal⟩ := g.finite_sheet_momentum_global c {0} R hR
  obtain ⟨S,hS,hreg⟩ := m.realRay_eventual_regular
  let K := (max 1 M)*2/δ^2
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,fun N L => ?_⟩
  obtain ⟨E,hE,hL⟩ := m.absoluteMomentum_accuracy N L
  refine ⟨E,hE,?_⟩
  let D := E+(N:ℝ)+1
  have hD : 0≤D := by unfold D; positivity
  have hdist := real_distance_atTop g.hk n
  filter_upwards [hL,eventually_ge_atTop S,eventually_gt_atTop m.cutoff,
    hdist.eventually (eventually_ge_atTop (max (Real.exp 1) (2*C*D/δ+1))),hglobal] with x hx hxS hx' hd hg
  dsimp only
  let d := g.generator.distance x
  let e := LogGeometry.energy (g.movingZ x)
  let a := m.exactLogMomentum hx'
  let b := absoluteJostMomentum (g:=g) (c:=c) x N L
  let ε := absoluteMixedError E d N L
  have hd1 := (le_max_left (Real.exp 1) (2*C*D/δ+1)).trans hd
  have hd0 : 0<d := (Real.exp_pos 1).trans_le hd1
  have hdD : 2*C*D/δ+1≤d := (le_max_right (Real.exp 1) (2*C*D/δ+1)).trans hd
  have hε := absoluteMixedError_nonneg hE hd1 N L
  have hεD : ε≤D := absoluteMixedError_bounded hE hd1 N L
  have ha : ‖a-b‖≤ε/d^3 := hx hx'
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
