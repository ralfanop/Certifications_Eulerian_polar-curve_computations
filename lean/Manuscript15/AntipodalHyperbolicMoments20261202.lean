import Manuscript15.AntipodalDirichletTraces20261201
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Exact half-line exponential moments for the hyperbolic trace.
This proves summability of the integrals of the absolute values of
the actual signed summands, before the Bochner integral interchange. -/
noncomputable section
open MeasureTheory Set
namespace Manuscript15.AntipodalHyperbolicMoments20261202
open Manuscript15.AntipodalDirichletTraces20261201

def momentTerm (n : ℕ) (t : ℝ) : ℝ :=
  -((n:ℝ)*(-Real.exp (-2*t))^n)*t^3

theorem gamma_four : Real.Gamma 4 = 6 := by
  norm_num [show (4:ℝ)=(3:ℕ)+1 by norm_num, Real.Gamma_nat_eq_factorial]

theorem exponential_moment (r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, t^3*Real.exp (-(r*t))) = 6/r^4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := r)
    (by norm_num) hr
  rw [show (4:ℝ)-1=(3:ℕ) by norm_num,Real.rpow_natCast,
    show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,gamma_four] at h
  rw [h]
  ring

theorem abs_momentTerm (n : ℕ) (t : ℝ) (ht : 0 < t) :
    |momentTerm n t| = (n:ℝ)*(t^3*Real.exp (-(2*(n:ℝ)*t))) := by
  unfold momentTerm
  rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_pow,
    abs_neg,abs_of_pos (Real.exp_pos _),abs_of_nonneg (by positivity : 0 ≤ t^3),
    ← Real.exp_nat_mul]
  congr 1
  rw [show (n:ℝ)*(-2*t)=-(2*(n:ℝ)*t) by ring]
  ring

theorem absolute_moment (n : ℕ) :
    (∫ t : ℝ in Ioi 0, |momentTerm n t|) = (3/8:ℝ)*term 3 n := by
  by_cases hn : n=0
  · subst n
    simp [momentTerm,term,Real.zero_rpow (by norm_num : (3:ℝ) ≠ 0)]
  · have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc
      _ = ∫ t : ℝ in Ioi 0, (n:ℝ)*(t^3*Real.exp (-(2*(n:ℝ)*t))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact abs_momentTerm n t ht
      _ = (n:ℝ)*(6/(2*(n:ℝ))^4) := by
        rw [integral_const_mul,exponential_moment _ (by positivity)]
      _ = _ := by
        unfold term
        rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
        field_simp [hp.ne'] <;> ring

theorem absolute_moments_summable :
    Summable (fun n : ℕ => ∫ t : ℝ in Ioi 0, |momentTerm n t|) := by
  simp_rw [absolute_moment]
  exact (summable_term 3 (by norm_num)).mul_left (3/8:ℝ)

theorem absolute_moments_total :
    (∑' n : ℕ, ∫ t : ℝ in Ioi 0, |momentTerm n t|) = (3/8:ℝ)*Z 3 := by
  simp_rw [absolute_moment]
  rw [tsum_mul_left]
  rfl

end Manuscript15.AntipodalHyperbolicMoments20261202
#print axioms Manuscript15.AntipodalHyperbolicMoments20261202.gamma_four
#print axioms Manuscript15.AntipodalHyperbolicMoments20261202.exponential_moment
#print axioms Manuscript15.AntipodalHyperbolicMoments20261202.abs_momentTerm
#print axioms Manuscript15.AntipodalHyperbolicMoments20261202.absolute_moment
#print axioms Manuscript15.AntipodalHyperbolicMoments20261202.absolute_moments_summable
#print axioms Manuscript15.AntipodalHyperbolicMoments20261202.absolute_moments_total
