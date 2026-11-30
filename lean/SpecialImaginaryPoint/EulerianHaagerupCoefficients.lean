import Mathlib

/-! M14 Haagerup revision (2026-11-30), §§8.7 and 11.6.
Exact coefficient and algebraic identities. The analytic integral / complex
continuation and full Grothendieck inequality are not asserted by this file. -/
namespace M14.Haagerup
open Finset
open scoped BigOperators
noncomputable section

def arcMoment (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4^n
def catMoment (n : ℕ) : ℝ := (catalan n : ℝ) / 4^n
def greenCoeff (n : ℕ) : ℝ := arcMoment n ^ 2
def haagerupCoeff (n : ℕ) : ℝ := catMoment n * arcMoment n

theorem catalan_binomial (n : ℕ) :
    ((n : ℝ) + 1) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
  exact_mod_cast succ_mul_catalan_eq_centralBinom n

theorem cat_arc (n : ℕ) : ((n : ℝ) + 1) * catMoment n = arcMoment n := by
  unfold catMoment arcMoment
  rw [← mul_div_assoc, catalan_binomial]

theorem coeff_product (n : ℕ) :
    haagerupCoeff n = (catalan n : ℝ) * (Nat.centralBinom n : ℝ) / 16^n := by
  unfold haagerupCoeff catMoment arcMoment
  have h : (4 : ℝ)^n * 4^n = 16^n := by rw [← mul_pow]; norm_num
  rw [div_mul_div_comm, h]

theorem coeff_division (n : ℕ) :
    ((n : ℝ) + 1) * haagerupCoeff n = greenCoeff n := by
  unfold haagerupCoeff greenCoeff
  rw [← mul_assoc, cat_arc, pow_two]

theorem coeff_nonneg (n : ℕ) : 0 ≤ haagerupCoeff n := by
  unfold haagerupCoeff catMoment arcMoment
  positivity

theorem coeff_zero : haagerupCoeff 0 = 1 := by
  norm_num [haagerupCoeff, catMoment, arcMoment, catalan_zero, Nat.centralBinom_zero]

theorem arc_recurrence (n : ℕ) :
    ((n : ℝ)+1)*arcMoment (n+1) = ((n : ℝ)+1/2)*arcMoment n := by
  have h : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) =
      2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold arcMoment
  rw [pow_succ, ← mul_div_assoc, h]
  ring

theorem hypergeometric_recurrence (n : ℕ) :
    (((n : ℝ)+1)*((n : ℝ)+2))*haagerupCoeff (n+1) =
      ((n : ℝ)+1/2)^2*haagerupCoeff n := by
  have h := coeff_division (n+1)
  push_cast at h
  have h0 := coeff_division n
  have hr := arc_recurrence n
  unfold greenCoeff at h h0
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  calc
    _ = ((n : ℝ)+1)^2 * (((n : ℝ)+2)*haagerupCoeff (n+1)) := by ring
    _ = ((n : ℝ)+1)^2 * arcMoment (n+1)^2 := by
      rw [show (n:ℝ)+2 = (n:ℝ)+1+1 by ring, h]
    _ = (((n : ℝ)+1)*arcMoment (n+1))^2 := by ring
    _ = (((n : ℝ)+1/2)*arcMoment n)^2 := by rw [hr]
    _ = _ := by rw [mul_pow, ← h0]; ring

/-- Exact coefficient identity for differentiation of k times the kernel. -/
theorem derivative_coefficient (n : ℕ) :
    (Real.pi/4)*haagerupCoeff n*(2*(n:ℝ)+2) =
      (Real.pi/2)*greenCoeff n := by
  calc
    _ = (Real.pi/2)*(((n:ℝ)+1)*haagerupCoeff n) := by ring
    _ = _ := by rw [coeff_division]

/-- Real integrand identity on the principal positive square-root branch. -/
theorem elliptic_integrand (k s : ℝ) (hk : k ≠ 0) (h : 0 < 1-k^2*s^2) :
    (Real.sqrt (1-k^2*s^2) - (1-k^2)/Real.sqrt (1-k^2*s^2))/k =
      k*(1-s^2)/Real.sqrt (1-k^2*s^2) := by
  have hsq := Real.sq_sqrt h.le
  have hd : Real.sqrt (1-k^2*s^2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  field_simp [hk, hd] <;> nlinarith [hsq]

theorem root_reticular (k J : ℝ) (hk : k ≠ 0) :
    (8*Real.pi*J/k = Real.pi*(1+k)/8) ↔ J = k*(1+k)/64 := by
  constructor
  · intro h
    have he := (div_eq_iff hk).mp h
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination (1/8:ℝ)*he
  · intro h
    rw [h]
    field_simp [hk] <;> ring

theorem candidate_gamma_algebra (g p : ℝ) (hg : g ≠ 0) (hp : p ≠ 0)
    (hs : 0 < 2*p) (hd : g^4-8*p^2 ≠ 0) :
    1/(g^2/(4*Real.sqrt (2*p)) - p/(4*(g^2/(4*Real.sqrt (2*p))))) =
      4*Real.sqrt (2*p)*g^2/(g^4-8*p^2) := by
  have hr : Real.sqrt (2*p) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hsq := Real.sq_sqrt hs.le
  have he : g^2/(4*Real.sqrt (2*p)) - p/(4*(g^2/(4*Real.sqrt (2*p)))) =
      (g^4-8*p^2)/(4*Real.sqrt (2*p)*g^2) := by
    field_simp [hg, hr] <;> nlinarith [congrArg (fun x : ℝ => p*x) hsq]
  rw [he]
  field_simp [hg, hr, hd]

theorem product_power (x y : ℝ) (n : ℕ) :
    (x^2*y^2)^n = x^(2*n)*y^(2*n) := by
  rw [mul_pow, pow_mul, pow_mul]

theorem product_support (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ x^2*y^2 ∧ x^2*y^2 ≤ 1 := by
  have hx2 : x^2 ≤ 1 := by
    have := abs_le.mp hx
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith [this.2])
      (show 0 ≤ 1+x by linarith [this.1])]
  have hy2 : y^2 ≤ 1 := by
    have := abs_le.mp hy
    nlinarith [mul_nonneg (show 0 ≤ 1-y by linarith [this.2])
      (show 0 ≤ 1+y by linarith [this.1])]
  exact ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sq_nonneg y)]⟩

theorem stieltjes_positive (s x : ℝ) (hs : 0 ≤ s) :
    0 < 2/(1+Real.sqrt (1+s*x^2)) := by positivity

theorem stieltjes_zero (x : ℝ) :
    2/(1+Real.sqrt (1+(0:ℝ)*x^2)) = 1 := by norm_num

#print axioms catalan_binomial
#print axioms cat_arc
#print axioms coeff_product
#print axioms coeff_division
#print axioms coeff_nonneg
#print axioms coeff_zero
#print axioms arc_recurrence
#print axioms hypergeometric_recurrence
#print axioms derivative_coefficient
#print axioms elliptic_integrand
#print axioms root_reticular
#print axioms candidate_gamma_algebra
#print axioms product_power
#print axioms product_support
#print axioms stieltjes_positive
#print axioms stieltjes_zero

end
end M14.Haagerup
