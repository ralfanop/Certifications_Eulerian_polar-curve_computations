import Mathlib

noncomputable section
open Set MeasureTheory

namespace Manuscript15.NormalizedGaussianMoments

def moment (b : ℝ) (r : ℕ) : ℝ :=
  ∫ x : ℝ in Ioi 0, x^(2*r+2) * Real.exp (-b*x^2)

def G (r : ℕ) : ℝ :=
  (Nat.factorial (2*r+1):ℝ)/(4^r*(r.factorial:ℝ))

/-- Direct specialization of the Gamma integral under the positive square substitution. -/
theorem moment_gamma (b : ℝ) (hb : 0 < b) (r : ℕ) :
    moment b r = (1/b)^((r:ℝ)+3/2) * Real.Gamma ((r:ℝ)+3/2)/2 := by
  let a : ℝ := (r:ℝ)+3/2
  have ha : 0 < a := by dsimp [a]; positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb
  rw [← integral_comp_rpow_Ioi_of_pos (p := (2:ℝ)) (by norm_num)] at h
  have he : (∫ x : ℝ in Ioi 0,
      (2*x^((2:ℝ)-1)) • ((x^(2:ℝ))^(a-1) * Real.exp (-(b*x^(2:ℝ))))) =
      2 * moment b r := by
    rw [moment, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hx
    have hp : (x^(2:ℝ))^(a-1) = x^(2*r+1) := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
      congr 1
      dsimp [a]
      push_cast
      ring
    dsimp only
    rw [hp]
    norm_num [Real.rpow_one, Real.rpow_two, smul_eq_mul, pow_succ]
    ring
  rw [he] at h
  change moment b r = (1/b)^a * Real.Gamma a/2
  linarith

theorem moment_pos (b : ℝ) (hb : 0 < b) (r : ℕ) : 0 < moment b r := by
  rw [moment_gamma b hb r]
  positivity

/-- Specialized factorial recurrence for the manuscript's normalized moment coefficient. -/
theorem G_succ (r : ℕ) : G (r+1) = ((r:ℝ)+3/2)*G r := by
  have hf : (r.factorial:ℝ) ≠ 0 := by positivity
  have hp : (4:ℝ)^r ≠ 0 := by positivity
  have hr : (r:ℝ)+1 ≠ 0 := by positivity
  unfold G
  rw [show 2*(r+1)+1 = (2*r+1)+1+1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ (n := r),
    pow_succ]
  push_cast
  field_simp [hf, hp, hr]
  <;> ring

/-- Gamma ratio needed for the actual Gaussian normalization. -/
theorem gamma_ratio (r : ℕ) :
    Real.Gamma ((r:ℝ)+3/2) = G r * Real.Gamma (3/2) := by
  induction r with
  | zero => norm_num [G]
  | succ r ih =>
    rw [Nat.cast_succ, show (r:ℝ)+1+3/2 = ((r:ℝ)+3/2)+1 by ring,
      Real.Gamma_add_one (by positivity), ih, G_succ]
    ring

/-- Exact normalized moment on the half line, at arbitrary positive scale. -/
theorem moment_normalized (b : ℝ) (hb : 0 < b) (r : ℕ) :
    moment b r / moment b 0 = (1/b)^r * G r := by
  have hm : moment b 0 ≠ 0 := ne_of_gt (moment_pos b hb 0)
  apply (div_eq_iff hm).2
  rw [moment_gamma b hb r, moment_gamma b hb 0, gamma_ratio r]
  rw [Real.rpow_add (by positivity : 0 < 1/b), Real.rpow_natCast]
  simp only [Nat.cast_zero, zero_add]
  ring

/-- Literal Gaussian moment factor used in the order-30 proof. -/
theorem moment_M (M : ℝ) (hM : 0 < M) (r : ℕ) :
    moment (M/6) r / moment (M/6) 0 = 6^r * G r/M^r := by
  rw [moment_normalized (M/6) (by positivity), show 1/(M/6) = 6/M by ring,
    div_pow]
  ring

end Manuscript15.NormalizedGaussianMoments

#print axioms Manuscript15.NormalizedGaussianMoments.moment_gamma
#print axioms Manuscript15.NormalizedGaussianMoments.moment_pos
#print axioms Manuscript15.NormalizedGaussianMoments.G_succ
#print axioms Manuscript15.NormalizedGaussianMoments.gamma_ratio
#print axioms Manuscript15.NormalizedGaussianMoments.moment_normalized
#print axioms Manuscript15.NormalizedGaussianMoments.moment_M
