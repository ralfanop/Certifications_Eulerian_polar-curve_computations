import M15_V607C_Approximation
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-! A finite polynomial in the logarithm at each power cannot account
for a nonzero inverse-logarithmic sheet jump. This is an obstruction to
the classical finite-log-polynomial scale, not to richer asymptotic
scales including inverse logarithms. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial M15.Threshold
open scoped Topology
namespace M15.Threshold

def expNeg (t : ℝ) := Real.exp (-t)

theorem expNeg_limit : Tendsto expNeg atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero

theorem expNeg_poly_limit (P : Polynomial ℝ) :
    Tendsto (fun t => expNeg t*P.eval t) atTop (𝓝 0) := by
  simpa [expNeg,Real.exp_neg,div_eq_mul_inv,mul_comm] using P.tendsto_div_exp_atTop

theorem poly_eval_zero (P : Polynomial ℝ) (h : Tendsto (fun t => P.eval t) atTop (𝓝 0)) : P=0 :=
  leadingCoeff_eq_zero.mp ((P.tendsto_nhds_iff.mp h).1)

def expHorner (P : ℕ → Polynomial ℝ) : ℕ → ℝ → ℝ
  | 0,t => (P 0).eval t
  | N+1,t => (P 0).eval t+expNeg t*expHorner (fun j => P (j+1)) N t

theorem expHorner_shift_limit (P : ℕ → Polynomial ℝ) (N : ℕ) :
    Tendsto (fun t => expNeg t*expHorner P N t) atTop (𝓝 0) := by
  induction N generalizing P with
  | zero => exact expNeg_poly_limit (P 0)
  | succ N ih =>
    have h := (expNeg_poly_limit (P 0)).add (expNeg_limit.mul (ih (fun j => P (j+1))))
    simpa [expHorner,mul_add,mul_assoc] using h

theorem expHorner_eq_zero_of_scaled_limit (P : ℕ → Polynomial ℝ) (N : ℕ)
    (h : Tendsto (fun t => expHorner P N t/(expNeg t)^N) atTop (𝓝 0)) :
    ∀ j ≤ N, P j=0 := by
  induction N generalizing P with
  | zero =>
    intro j hj
    have hj' : j=0 := by omega
    subst j
    exact poly_eval_zero _ (by simpa [expHorner] using h)
  | succ N ih =>
    have hS := h.mul (expNeg_limit.pow (N+1))
    have he : Tendsto (expHorner P (N+1)) atTop (𝓝 0) := by
      apply (by simpa only [zero_mul] using hS : Tendsto _ atTop (𝓝 (0:ℝ))).congr
      intro t
      exact div_mul_cancel₀ _ (pow_ne_zero _ (Real.exp_ne_zero _))
    have h0 := he.sub (expHorner_shift_limit (fun j => P (j+1)) N)
    have hP : P 0 = 0 := poly_eval_zero _ (by simpa [expHorner] using h0)
    have hs : Tendsto (fun t => expHorner (fun j => P (j+1)) N t/(expNeg t)^N) atTop (𝓝 0) := by
      apply h.congr
      intro t
      simp only [expHorner,hP,eval_zero,zero_add,pow_succ]
      field_simp [show expNeg t ≠ 0 from Real.exp_ne_zero _]
      ring
    intro j hj
    cases j with
    | zero => exact hP
    | succ j => exact ih (fun j => P (j+1)) hs j (by omega)

theorem expHorner_zero_of_coeffs (P : ℕ → Polynomial ℝ) (N : ℕ)
    (h : ∀ j ≤ N, P j=0) (t : ℝ) : expHorner P N t=0 := by
  induction N generalizing P with
  | zero => simp [expHorner,h 0 le_rfl]
  | succ N ih =>
    simp [expHorner,h 0 (by omega),ih (fun j => P (j+1)) (fun j hj => h (j+1) (by omega))]

/-- A nonzero (t^{-2}e^{-Nt}) coefficient cannot be represented by
a degree-N exponential series with finite polynomial coefficients and
an error little-o of that scale. -/
theorem finite_log_polynomial_obstruction (F : ℝ → ℝ) (P : ℕ → Polynomial ℝ) (N : ℕ)
    {L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun t => t^2*(F t/(expNeg t)^N)) atTop (𝓝 L)) :
    ¬ Tendsto (fun t => t^2*((F t-expHorner P N t)/(expNeg t)^N)) atTop (𝓝 0) := by
  intro he
  have hS : Tendsto (fun t => t^2*(expHorner P N t/(expNeg t)^N)) atTop (𝓝 L) := by
    apply (by simpa only [sub_zero] using h.sub he : Tendsto _ atTop (𝓝 L)).congr
    intro t
    ring
  have hsmall := hS.mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)
  have hz : Tendsto (fun t => expHorner P N t/(expNeg t)^N) atTop (𝓝 0) := by
    apply (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using hsmall : Tendsto _ atTop (𝓝 (0:ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp [ht.ne',show expNeg t ≠ 0 from Real.exp_ne_zero _]; ring
  have hp := expHorner_eq_zero_of_scaled_limit P N hz
  have hconst : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 L) := by
    apply hS.congr
    intro t
    rw [expHorner_zero_of_coeffs P N hp t,zero_div,mul_zero]
  exact hL (tendsto_nhds_unique hconst tendsto_const_nhds)

theorem finite_log_polynomial_obstruction_next_order (F : ℝ → ℝ) (P : ℕ → Polynomial ℝ) (N : ℕ)
    {L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun t => t^2*(F t/(expNeg t)^N)) atTop (𝓝 L))
    (C : ℝ) :
    ¬ ∀ᶠ t in atTop, |F t-expHorner P N t| ≤ C*(expNeg t)^(N+1) := by
  intro herror
  apply finite_log_polynomial_obstruction F P N hL h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun t => C*(t^2*expNeg t)) atTop (𝓝 0) := by
    simpa [expNeg] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [herror] with t ht
  have hp : 0 < expNeg t := Real.exp_pos _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_of_pos (pow_pos hp _)]
  have hh : |F t-expHorner P N t|/(expNeg t)^N ≤ C*expNeg t := by
    apply (div_le_iff₀ (pow_pos hp _)).mpr
    simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using ht
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)

end M15.Threshold
