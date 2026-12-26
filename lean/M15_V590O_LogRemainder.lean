import M15_V590N_ThresholdSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Threshold

theorem exp_neg_linear_lower {t : ℝ} (_ht : 0 ≤ t) :
    1-t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]

theorem exp_neg_quadratic_upper {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1-t+t^2/2 := by
  let f := fun x : ℝ => 1-x+x^2/2-Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f (-1+x+Real.exp (-x)) x := by
    convert (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub ((hasDerivAt_neg x).exp) using 1 <;> simp only [id_eq] <;> ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      linarith [exp_neg_linear_lower (interior_subset hx : 0 ≤ x)]
  have hh := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  simpa [f] using hh

theorem exp_neg_cubic_lower {t : ℝ} (ht : 0 ≤ t) :
    1-t+t^2/2-t^3/6 ≤ Real.exp (-t) := by
  let f := fun x : ℝ => Real.exp (-x)-(1-x+x^2/2-x^3/6)
  have hd (x : ℝ) : HasDerivAt f (1-x+x^2/2-Real.exp (-x)) x := by
    convert ((hasDerivAt_neg x).exp).sub
      ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add
        (((hasDerivAt_id x).pow 2).div_const 2)).sub (((hasDerivAt_id x).pow 3).div_const 6)) using 1 <;> simp only [id_eq] <;> ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      linarith [exp_neg_quadratic_upper (interior_subset hx : 0 ≤ x)]
  have hh := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  simpa [f] using hh

def laplaceRemainder (s d : ℝ) : ℝ :=
    ∫ u in (0:ℝ)..d, Real.exp (-s*u)-1+s*u

theorem laplaceRemainder_nonneg {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    0 ≤ laplaceRemainder s d := by
  apply intervalIntegral.integral_nonneg hd
  intro u hu
  have h := exp_neg_linear_lower (mul_nonneg hs hu.1)
  rw [← neg_mul] at h
  linarith

theorem laplaceRemainder_quadratic_upper {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    laplaceRemainder s d ≤ s^2*d^3/6 := by
  have h : (∫ u in (0:ℝ)..d, s^2*u^2/2) = s^2*d^3/6 := by
    simp_rw [show ∀ u : ℝ, s^2*u^2/2 = (s^2/2)*u^2 from fun u => by ring]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    ring
  rw [← h]
  apply intervalIntegral.integral_mono_on hd
  · exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-s*u)-1+s*u)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u : ℝ => s^2*u^2/2)).intervalIntegrable _ _
  intro u hu
  have hh := exp_neg_quadratic_upper (mul_nonneg hs hu.1)
  rw [← neg_mul,mul_pow] at hh
  linarith

theorem laplaceRemainder_cubic_lower {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    s^2*d^3/6-s^3*d^4/24 ≤ laplaceRemainder s d := by
  have h : (∫ u in (0:ℝ)..d, s^2*u^2/2-s^3*u^3/6) = s^2*d^3/6-s^3*d^4/24 := by
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (fun u : ℝ => s^2*u^2/2)).intervalIntegrable 0 d)
      ((by fun_prop : Continuous (fun u : ℝ => s^3*u^3/6)).intervalIntegrable 0 d)]
    simp_rw [show ∀ u : ℝ, s^2*u^2/2 = (s^2/2)*u^2 from fun u => by ring,
      show ∀ u : ℝ, s^3*u^3/6 = (s^3/6)*u^3 from fun u => by ring]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,integral_pow]
    ring
  rw [← h]
  apply intervalIntegral.integral_mono_on hd
  · exact (by fun_prop : Continuous (fun u : ℝ => s^2*u^2/2-s^3*u^3/6)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-s*u)-1+s*u)).intervalIntegrable _ _
  intro u hu
  have hh := exp_neg_cubic_lower (mul_nonneg hs hu.1)
  rw [← neg_mul,mul_pow,mul_pow] at hh
  linarith

theorem laplaceRemainder_linear_upper {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    laplaceRemainder s d ≤ s*d^2/2 := by
  have h : (∫ u in (0:ℝ)..d, s*u) = s*d^2/2 := by
    rw [intervalIntegral.integral_const_mul,integral_id]; ring
  rw [← h]
  apply intervalIntegral.integral_mono_on hd
  · exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-s*u)-1+s*u)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u : ℝ => s*u)).intervalIntegrable _ _
  intro u hu
  have hh : Real.exp (-s*u) ≤ 1 := by rw [← Real.exp_zero,Real.exp_le_exp]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.1
  linarith

theorem laplaceRemainder_cont (s : ℝ) : Continuous (laplaceRemainder s) :=
  continuous_primitive (fun a b => (by fun_prop : Continuous (fun u : ℝ => Real.exp (-s*u)-1+s*u)).intervalIntegrable a b) 0

end M15.Threshold
