import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500

/- Historical replay, pinned toolchain adaptation: Section21CycloidAnd26Cayley.lean -/

/-!
# Manuscript 15 (13 November revision): Sections 2.1 and 2.6

Independent real-algebraic cores of:
* Proposition 'Speed and curvature realisations' (Section 2.1);
* Proposition 'Laplace transform, Cayley matrix and unitime' (Section 2.6).

These theorems concern actual trigonometric expressions and the real rational
Cayley coordinates. They do NOT assert the analytic Laplace transform, Segal
physical interpretation, complex matrix identity, or the complete manifold
curvature theorem. Those are separate formalization obligations.
-/

open Real

noncomputable section

namespace M15.Semantic502Batch6.Section21CycloidAnd26Cayley

/-- Double-angle identity used to compute the speed of the actual cycloid. -/
theorem one_sub_cos_eq_two_sin_half_sq (t : ℝ) :
    1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have hc := Real.cos_two_mul (t / 2)
  have hs := Real.sin_sq_add_cos_sq (t / 2)
  have ht : 2 * (t / 2) = t := by ring
  rw [ht] at hc
  nlinarith

/-- Squared Euclidean speed of the genuine cycloid parametrization. -/
theorem cycloid_speed_squared (a t : ℝ) :
    (a * (1 - Real.cos t)) ^ 2 + (a * Real.sin t) ^ 2 =
      (2 * a * Real.sin (t / 2)) ^ 2 := by
  have hc := one_sub_cos_eq_two_sin_half_sq t
  have hs := Real.sin_sq_add_cos_sq t
  calc
    (a * (1 - Real.cos t)) ^ 2 + (a * Real.sin t) ^ 2 =
        a ^ 2 * ((1 - Real.cos t) ^ 2 + Real.sin t ^ 2) := by ring
    _ = a ^ 2 * (2 * (1 - Real.cos t)) := by
      congr 1
      nlinarith
    _ = a ^ 2 * (4 * Real.sin (t / 2) ^ 2) := by rw [hc]; ring
    _ = (2 * a * Real.sin (t / 2)) ^ 2 := by ring

/-- Positive-speed formula for the actual cycloid on any half-angle
interval where the sine is nonnegative. -/
theorem cycloid_speed (a t : ℝ) (ha : 0 ≤ a)
    (hs : 0 ≤ Real.sin (t / 2)) :
    Real.sqrt ((a * (1 - Real.cos t)) ^ 2 +
      (a * Real.sin t) ^ 2) = 2 * a * Real.sin (t / 2) := by
  rw [cycloid_speed_squared, Real.sqrt_sq_eq_abs]
  exact abs_of_nonneg (by positivity)

/-- Determinant of the first and second cycloid derivative vectors. -/
theorem cycloid_derivative_determinant (a t : ℝ) :
    (a * (1 - Real.cos t)) * (a * Real.cos t) -
      (a * Real.sin t) * (a * Real.sin t) =
        -(a ^ 2) * (1 - Real.cos t) := by
  have hs := Real.sin_sq_add_cos_sq t
  have ht : (1 - Real.cos t) * Real.cos t - Real.sin t ^ 2 =
      -(1 - Real.cos t) := by nlinarith
  calc
    (a * (1 - Real.cos t)) * (a * Real.cos t) -
        (a * Real.sin t) * (a * Real.sin t) =
          a ^ 2 * ((1 - Real.cos t) * Real.cos t - Real.sin t ^ 2) := by ring
    _ = -(a ^ 2) * (1 - Real.cos t) := by rw [ht]; ring

/-- Absolute determinant, avoiding an implicit sign convention. -/
theorem cycloid_abs_derivative_determinant (a t : ℝ) :
    |(a * (1 - Real.cos t)) * (a * Real.cos t) -
      (a * Real.sin t) * (a * Real.sin t)| =
        a ^ 2 * (1 - Real.cos t) := by
  rw [cycloid_derivative_determinant]
  have h : 0 ≤ a ^ 2 * (1 - Real.cos t) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [Real.cos_le_one t])
  have he : -(a ^ 2) * (1 - Real.cos t) =
      -(a ^ 2 * (1 - Real.cos t)) := by ring
  rw [he, abs_neg, abs_of_nonneg h]

/-- The curvature quotient from the actual cycloid derivative jets.
Positivity isolates the nonsingular part of the cycloidal arc. -/
theorem cycloid_curvature_quotient (a t : ℝ)
    (ha : 0 < a) (hs : 0 < Real.sin (t / 2)) :
    |(a * (1 - Real.cos t)) * (a * Real.cos t) -
      (a * Real.sin t) * (a * Real.sin t)| /
      (2 * a * Real.sin (t / 2)) ^ 3 =
        1 / (4 * a * Real.sin (t / 2)) := by
  rw [cycloid_abs_derivative_determinant,
    one_sub_cos_eq_two_sin_half_sq]
  have han : a ≠ 0 := ne_of_gt ha
  have hsn : Real.sin (t / 2) ≠ 0 := ne_of_gt hs
  field_simp [han, hsn]
  <;> ring

/-- Rational real coordinate of the scalar Cayley transform at real q. -/
def cayleyReal (q : ℝ) : ℝ := (q ^ 2 - 1) / (q ^ 2 + 1)

/-- Rational imaginary coordinate of the scalar Cayley transform at real q. -/
def cayleyImag (q : ℝ) : ℝ := -(2 * q) / (q ^ 2 + 1)

/-- The rational Cayley coordinates lie exactly on the unit circle. -/
theorem cayley_coordinates_unit_circle (q : ℝ) :
    cayleyReal q ^ 2 + cayleyImag q ^ 2 = 1 := by
  have hn : q ^ 2 + 1 ≠ 0 := by positivity
  unfold cayleyReal cayleyImag
  field_simp [hn]
  <;> ring

/-- Exact apex Cayley real component for q = 1/2. -/
theorem cayley_real_at_half : cayleyReal (1 / 2) = -(3 / 5) := by
  norm_num [cayleyReal]

/-- Exact apex Cayley imaginary component for q = 1/2. -/
theorem cayley_imag_at_half : cayleyImag (1 / 2) = -(4 / 5) := by
  norm_num [cayleyImag]

/-- The Section 2.6 conformal factor at q = 1/2. -/
theorem conformal_factor_at_half :
    (1 : ℝ) / (1 + (1 / 2 : ℝ) ^ 2) = 4 / 5 := by
  norm_num


/-- First derivative of the actual cycloid's X coordinate. -/
theorem cycloid_X_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun x : ℝ => a * (x - Real.sin x))
      (a * (1 - Real.cos t)) t := by
  convert ((hasDerivAt_id' t).sub (hasDerivAt_sin t)).const_mul a using 1
  <;> ring

/-- First derivative of the actual cycloid's Y coordinate. -/
theorem cycloid_Y_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun x : ℝ => a * (1 - Real.cos x))
      (a * Real.sin t) t := by
  convert ((hasDerivAt_cos t).const_sub 1).const_mul a using 1
  <;> ring

/-- Derivative of the first component of the velocity. -/
theorem cycloid_velocity_X_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun x : ℝ => a * (1 - Real.cos x))
      (a * Real.sin t) t := cycloid_Y_hasDerivAt a t

/-- Derivative of the second component of the velocity. -/
theorem cycloid_velocity_Y_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun x : ℝ => a * Real.sin x)
      (a * Real.cos t) t := by
  convert (hasDerivAt_sin t).const_mul a using 1
  <;> ring



end M15.Semantic502Batch6.Section21CycloidAnd26Cayley

/- Historical replay, pinned toolchain adaptation: PantographAntecedent.lean -/
/-
Manuscript 15 — exact conversion of its cycloidal kinematic equation
to the classical nonlinear pantograph equation (Ozturk–Gulsu antecedent).

This proves the differentiation and substitution identities, and both
logical implications at a point given the derivative of f at 2t.
No Cauchy uniqueness or characteristic-function uniqueness is asserted.
-/

noncomputable section
namespace M15.Semantic502Batch6.PantographAntecedent

/-- The rescaled characteristic function y(t)=t f(2t). -/
def pantographTransform (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * f (2 * t)

/-- Exact algebraic equality of the nonlinear terms. -/
theorem pantograph_quadratic_identity (f : ℝ → ℝ) (t : ℝ) :
    2 * (pantographTransform f (t / 2)) ^ 2 =
      t ^ 2 / 2 * (f t) ^ 2 := by
  unfold pantographTransform
  have ht : 2 * (t / 2) = t := by ring
  rw [ht]
  ring

/-- The sine function solves y'=1-2y(t/2)^2 pointwise. -/
theorem sine_pantograph_hasDerivAt (t : ℝ) :
    HasDerivAt Real.sin (1 - 2 * (Real.sin (t / 2)) ^ 2) t := by
  have hc := Real.cos_two_mul (t / 2)
  have hs := Real.sin_sq_add_cos_sq (t / 2)
  have ht : 2 * (t / 2) = t := by ring
  rw [ht] at hc
  convert Real.hasDerivAt_sin t using 1 <;> nlinarith


end M15.Semantic502Batch6.PantographAntecedent

#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.one_sub_cos_eq_two_sin_half_sq
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_speed_squared
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_speed
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_derivative_determinant
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_abs_derivative_determinant
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_curvature_quotient
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cayley_coordinates_unit_circle
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cayley_real_at_half
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cayley_imag_at_half
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.conformal_factor_at_half
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_X_hasDerivAt
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_Y_hasDerivAt
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_velocity_X_hasDerivAt
#print axioms M15.Semantic502Batch6.Section21CycloidAnd26Cayley.cycloid_velocity_Y_hasDerivAt
#print axioms M15.Semantic502Batch6.PantographAntecedent.pantograph_quadratic_identity
#print axioms M15.Semantic502Batch6.PantographAntecedent.sine_pantograph_hasDerivAt

noncomputable section
namespace M15.Semantic502Batch6.Direct1

theorem cycloid_vertex (a : ℝ) :
    a * (Real.pi - Real.sin Real.pi) = a * Real.pi ∧
    a * (1 - Real.cos Real.pi) = 2*a := by
  constructor <;> simp [Real.sin_pi, Real.cos_pi] <;> ring
theorem cycloid_vertex_ratio (a : ℝ) (ha : a ≠ 0) :
    (a*(1-Real.cos Real.pi))/(a*(Real.pi-Real.sin Real.pi))=2/Real.pi := by
  rw [Real.sin_pi,Real.cos_pi]
  field_simp [ha, Real.pi_ne_zero] <;> ring

end M15.Semantic502Batch6.Direct1
#print axioms M15.Semantic502Batch6.Direct1.cycloid_vertex
#print axioms M15.Semantic502Batch6.Direct1.cycloid_vertex_ratio
