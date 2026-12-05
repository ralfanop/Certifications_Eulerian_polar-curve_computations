import Mathlib

noncomputable section
open Finset
open scoped PowerSeries

namespace Manuscript15.CentralSlopeGenerators

/-- Euler's even zeta value, normalized exactly as in the manuscript. -/
def lam (l : ℕ) : ℚ :=
  6^l * ((-1:ℚ)^(l+1) * 2^(2*l-1) * bernoulli (2*l)) /
    ((l:ℚ) * ((2*l).factorial:ℚ))

theorem lam_zeta (l : ℕ) (hl : l ≠ 0) :
    (lam l : ℝ) =
      6^l * (∑' n : ℕ, 1/(n:ℝ)^(2*l)) / ((l:ℝ)*Real.pi^(2*l)) := by
  rw [(hasSum_zeta_nat hl).tsum_eq]
  have hp : Real.pi ^ (2*l) ≠ 0 := by positivity
  have hf : ((2*l).factorial:ℝ) ≠ 0 := by positivity
  have hn : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  simp only [lam, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
  field_simp [hp, hf, hn] <;> ring

/-- Formal exponent in h, with polynomial variable Y=y². -/
def exponentSeries : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun j => match j with
  | 0 => 0
  | k+1 => Polynomial.monomial (k+2) (-lam (k+2))

def exponentialSeries : PowerSeries (Polynomial ℚ) :=
  (PowerSeries.exp (Polynomial ℚ)).subst exponentSeries

def p (j : ℕ) : Polynomial ℚ := PowerSeries.coeff j exponentialSeries

theorem exponent_hasSubst : PowerSeries.HasSubst exponentSeries := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [exponentSeries]

/-- The formal chain rule on the literal exponential generator. -/
theorem generator_derivative :
    PowerSeries.derivative exponentialSeries =
      exponentialSeries * PowerSeries.derivative exponentSeries := by
  unfold exponentialSeries
  rw [PowerSeries.derivative_subst exponent_hasSubst, PowerSeries.derivative_exp]

/-- Exact coefficient recurrence in polynomial form, before Gaussian integration. -/
theorem polynomial_recurrence (j : ℕ) :
    p (j+1) * ((j:Polynomial ℚ)+1) =
      ∑ ij ∈ Nat.antidiagonal j,
        p ij.1 * (Polynomial.monomial (ij.2+2) (-lam (ij.2+2)) *
          ((ij.2:Polynomial ℚ)+1)) := by
  have h := congrArg (PowerSeries.coeff j) generator_derivative
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h
  simpa only [p, PowerSeries.coeff_derivative, exponentSeries,
    PowerSeries.coeff_mk] using h

def G (r : ℕ) : ℚ := ((2*r+1).factorial:ℚ)/(4^r*(r.factorial:ℚ))

def c (j : ℕ) : ℚ :=
  ∑ r ∈ (p j).support, (p j).coeff r * G r

/-- Each summand of the literal shifted generating function. -/
def shiftedSeries (a b : ℚ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.X^k * PowerSeries.rescale b
    (PowerSeries.binomialSeries ℚ (-a-(k:ℚ)))

def shiftedGenerator (a b : ℚ) (J : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (J+1), PowerSeries.C (c k) * shiftedSeries a b k

def shiftedCoeff (a b : ℚ) (j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (j+1), c k * Ring.choose (-a-(k:ℚ)) (j-k) * b^(j-k)

def d (j : ℕ) : ℚ := shiftedCoeff (3/2) 2 j
def e (j : ℕ) : ℚ := shiftedCoeff (5/2) 3 j

theorem shifted_coeff (a b : ℚ) (j : ℕ) :
    PowerSeries.coeff j (shiftedGenerator a b j) = shiftedCoeff a b j := by
  unfold shiftedGenerator shiftedCoeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j := by omega
  simp only [PowerSeries.coeff_C_mul, shiftedSeries,
    PowerSeries.coeff_X_pow_mul', if_pos hkj, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  ring

theorem d_generator (j : ℕ) :
    PowerSeries.coeff j (shiftedGenerator (3/2) 2 j) = d j :=
  shifted_coeff _ _ _

theorem e_generator (j : ℕ) :
    PowerSeries.coeff j (shiftedGenerator (5/2) 3 j) = e j :=
  shifted_coeff _ _ _

/-- Analytic realization of the binomial factor in each shifted summand.
Only the finite generating truncations are used; no convergence of the full asymptotic
series is asserted. -/
theorem analytic_shift_factor (a b x : ℝ) (k : ℕ) (hx : |b*x| < 1) :
    HasSum (fun m : ℕ => Ring.choose (-a-(k:ℝ)) m * (b*x)^m)
      ((1+b*x)^(-a-(k:ℝ))) := by
  have hb : b*x ∈ Metric.eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs]
    exact hx
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := -a-(k:ℝ))).hasSum_sub hb
  convert h using 1
  · funext m
    simp [binomialSeries, FormalMultilinearSeries.ofScalars]
  · ring

end Manuscript15.CentralSlopeGenerators

#print axioms Manuscript15.CentralSlopeGenerators.lam_zeta
#print axioms Manuscript15.CentralSlopeGenerators.exponent_hasSubst
#print axioms Manuscript15.CentralSlopeGenerators.generator_derivative
#print axioms Manuscript15.CentralSlopeGenerators.polynomial_recurrence
#print axioms Manuscript15.CentralSlopeGenerators.shifted_coeff
#print axioms Manuscript15.CentralSlopeGenerators.d_generator
#print axioms Manuscript15.CentralSlopeGenerators.e_generator
#print axioms Manuscript15.CentralSlopeGenerators.analytic_shift_factor
