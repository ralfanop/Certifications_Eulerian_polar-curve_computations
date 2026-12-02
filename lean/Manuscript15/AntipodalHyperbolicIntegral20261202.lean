import Manuscript15.AntipodalHyperbolicMoments20261202
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Real
namespace Manuscript15.AntipodalHyperbolicIntegral20261202
open Manuscript15.AntipodalDirichletTraces20261201
open Manuscript15.AntipodalHyperbolicMoments20261202

theorem moment_integrable (n : ℕ) :
    IntegrableOn (momentTerm n) (Ioi 0) := by
  by_cases hn : n=0
  · subst n
    have he : momentTerm 0 = (fun _ : ℝ => (0:ℝ)) := by funext t; simp [momentTerm]
    rw [he]
    exact integrable_zero _ _ _
  · have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := 3) (b := 2*(n:ℝ)) (by norm_num) (by norm_num) (by positivity)
    have h' : IntegrableOn (fun t : ℝ => (n:ℝ)*(t^3*Real.exp (-(2*(n:ℝ)*t)))) (Ioi 0) := by
      unfold IntegrableOn at *
      simpa only [Real.rpow_ofNat,Real.rpow_one,neg_mul] using h.const_mul (n:ℝ)
    apply Integrable.mono' h'
    · apply Continuous.aestronglyMeasurable
      unfold momentTerm
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs,abs_momentTerm n t ht]

theorem pointwise_moment_sum (t : ℝ) (ht : 0 < t) :
    (∑' n : ℕ, momentTerm n t) = t^3/(4*(Real.cosh t)^2) := by
  have h := (signed_exponential_trace t ht).mul_right (t^3)
  have hh := h.tsum_eq
  change (∑' n : ℕ, momentTerm n t) = _ at hh
  rw [hh]
  ring

theorem moment_interchange :
    (∑' n : ℕ, ∫ t : ℝ in Ioi 0, momentTerm n t) =
      ∫ t : ℝ in Ioi 0, (∑' n : ℕ, momentTerm n t) := by
  apply integral_tsum_of_summable_integral_norm moment_integrable
  simpa only [Real.norm_eq_abs] using absolute_moments_summable

theorem hyperbolic_integral_series :
    (∫ t : ℝ in Ioi 0, t^3/(Real.cosh t)^2) =
      4*(∑' n : ℕ, ∫ t : ℝ in Ioi 0, momentTerm n t) := by
  rw [moment_interchange,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change t^3/(Real.cosh t)^2 = 4*(∑' n : ℕ, momentTerm n t)
  rw [pointwise_moment_sum t ht]
  ring

theorem signed_moment (n : ℕ) :
    (∫ t : ℝ in Ioi 0, momentTerm n t) =
      -((-1:ℝ)^n)*((3/8:ℝ)*term 3 n) := by
  have he : ∀ t ∈ Ioi (0:ℝ), momentTerm n t =
      -((-1:ℝ)^n)*|momentTerm n t| := by
    intro t ht
    rw [abs_momentTerm n t ht]
    unfold momentTerm
    rw [show -Real.exp (-2*t)=(-1)*Real.exp (-2*t) by ring,mul_pow,← Real.exp_nat_mul]
    rw [show (n:ℝ)*(-2*t)=-(2*(n:ℝ)*t) by ring]
    ring
  calc
    _ = ∫ t : ℝ in Ioi 0, -((-1:ℝ)^n)*|momentTerm n t| :=
      setIntegral_congr_fun measurableSet_Ioi he
    _ = _ := by rw [integral_const_mul,absolute_moment]

set_option maxHeartbeats 4000000 in
theorem signed_moments_sum :
    (∑' n : ℕ, ∫ t : ℝ in Ioi 0, momentTerm n t) = (9/32:ℝ)*Z 3 := by
  have hs := summable_term 3 (by norm_num)
  have ha : Summable (fun n : ℕ => -((-1:ℝ)^n)*((3/8:ℝ)*term 3 n)) := by
    apply Summable.of_norm_bounded (hs.mul_left (3/8:ℝ))
    intro n
    simp [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ term 3 n by unfold term; positivity)]
  have he : (∑' n : ℕ, -((-1:ℝ)^(2*n))*((3/8:ℝ)*term 3 (2*n))) = -(3/8:ℝ)*Zminus 3 := by
    simp_rw [pow_mul,show (-1:ℝ)^2=1 by norm_num,one_pow]
    unfold Zminus
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    ring
  have ho : (∑' n : ℕ, -((-1:ℝ)^(2*n+1))*((3/8:ℝ)*term 3 (2*n+1))) = (3/8:ℝ)*Zplus 3 := by
    simp_rw [pow_add,pow_mul,show (-1:ℝ)^2=1 by norm_num,one_pow,pow_one,one_mul,neg_neg,one_mul]
    unfold Zplus
    rw [tsum_mul_left]
  have hae : Summable (fun n : ℕ => -((-1:ℝ)^(2*n))*((3/8:ℝ)*term 3 (2*n))) := by
    exact ha.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by
      intro a b h
      change 2*a=2*b at h
      omega)
  have hao : Summable (fun n : ℕ => -((-1:ℝ)^(2*n+1))*((3/8:ℝ)*term 3 (2*n+1))) := by
    exact ha.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by
      intro a b h
      change 2*a+1=2*b+1 at h
      omega)
  have h := tsum_even_add_odd (f := fun n : ℕ => -((-1:ℝ)^n)*((3/8:ℝ)*term 3 n)) hae hao
  rw [he,ho] at h
  simp_rw [signed_moment]
  rw [← h]
  obtain ⟨hm,hp,_⟩ := fifth_trace_fractions
  rw [hm,hp]
  ring

theorem hyperbolic_integral :
    (∫ t : ℝ in Ioi 0, t^3/(Real.cosh t)^2) = (9/8:ℝ)*Z 3 := by
  rw [hyperbolic_integral_series,signed_moments_sum]
  ring

end Manuscript15.AntipodalHyperbolicIntegral20261202
#print axioms Manuscript15.AntipodalHyperbolicIntegral20261202.moment_integrable
#print axioms Manuscript15.AntipodalHyperbolicIntegral20261202.pointwise_moment_sum
#print axioms Manuscript15.AntipodalHyperbolicIntegral20261202.moment_interchange
#print axioms Manuscript15.AntipodalHyperbolicIntegral20261202.hyperbolic_integral_series
#print axioms Manuscript15.AntipodalHyperbolicIntegral20261202.signed_moment
#print axioms Manuscript15.AntipodalHyperbolicIntegral20261202.signed_moments_sum
#print axioms Manuscript15.AntipodalHyperbolicIntegral20261202.hyperbolic_integral
