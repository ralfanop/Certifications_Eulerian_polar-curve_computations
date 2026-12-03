import BisectionRepairs
import WoodhouseContinuity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-!
Exact, deliberately restricted repairs for Peters et al. (2024), Theorems 5.6 and 6.5.

§5.6: one-dimensional free-particle kinetic action and its complex phase at a
fixed duration. This is an explicit finite-dimensional model, NOT a proof
that an unregularized Feynman path integral exists.

§6.5: a sharp necessary-and-sufficient condition for complex cumulative
subarc bisection. Unlike real-valued intermediate-value arguments, a complex
curve need not pass through the midpoint of its endpoint chord.
-/

namespace Peters2024
noncomputable section

/-- Fixed-duration free-particle action, with mass m and time T. -/
def oneDimFreeAction (m T a b : ℝ) : ℝ :=
  m * (b - a)^2 / (2 * T)

/-- The complex exponential of the classical action (units ℏ = 1).
This phase alone is not the full normalized Feynman propagator. -/
def oneDimFreePhase (m T a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (oneDimFreeAction m T a b : ℂ))

/-- Reflection of the starting point about the endpoint preserves the action
when the duration is the same. -/
theorem freeAction_reflection (m T a b : ℝ) :
    oneDimFreeAction m T (2 * b - a) b = oneDimFreeAction m T a b := by
  unfold oneDimFreeAction
  ring

theorem freePhase_reflection (m T a b : ℝ) :
    oneDimFreePhase m T (2 * b - a) b = oneDimFreePhase m T a b := by
  unfold oneDimFreePhase
  rw [freeAction_reflection]

theorem freeAction_equal_of_squared_displacement (m T a b c : ℝ)
    (h : (b - a)^2 = (b - c)^2) :
    oneDimFreeAction m T a b = oneDimFreeAction m T c b := by
  unfold oneDimFreeAction
  rw [h]

theorem freePhase_equal_of_squared_displacement (m T a b c : ℝ)
    (h : (b - a)^2 = (b - c)^2) :
    oneDimFreePhase m T a b = oneDimFreePhase m T c b := by
  unfold oneDimFreePhase
  rw [freeAction_equal_of_squared_displacement m T a b c h]

/-- Equidistant endpoints about b have identical free-particle phases. -/
theorem freePhase_symmetric_endpoints (m T b r : ℝ) :
    oneDimFreePhase m T (b-r) b = oneDimFreePhase m T (b+r) b := by
  apply freePhase_equal_of_squared_displacement
  ring

/-- Example with NON-antipodal starting points relative to 0. -/
theorem freePhase_nonantipodal_example :
    oneDimFreePhase 1 1 0 1 = oneDimFreePhase 1 1 2 1 ∧
    (0 : ℝ) ≠ -(2 : ℝ) := by
  constructor
  · apply freePhase_equal_of_squared_displacement
    norm_num
  · norm_num

/-- Same displacement but different times does not force equal actions. -/
theorem freeAction_duration_obstruction :
    oneDimFreeAction 1 1 0 1 ≠ oneDimFreeAction 1 2 0 1 := by
  norm_num [oneDimFreeAction]

/-- The explicitly defined free-particle phase is continuous in its initial
position. This makes it eligible for an antipodal argument after an actual
continuous sphere-valued or sphere-parameterized model is specified. -/
theorem continuous_oneDimFreePhase (m T b : ℝ) :
    Continuous (fun a : ℝ => oneDimFreePhase m T a b) := by
  have h : Continuous (fun a : ℝ => oneDimFreeAction m T a b) := by
    unfold oneDimFreeAction
    fun_prop
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp h))

/-- A complex subarc integral can be bisected EXACTLY when its cumulative
trace visits the chord midpoint. Mere continuity does not imply this. -/
theorem complex_subarc_bisection_iff_midpoint (F : ℝ → ℂ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, F t - F 0 = F 1 - F t) ↔
    (∃ t ∈ Set.Icc (0 : ℝ) 1, F t + F t = F 0 + F 1) := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    linear_combination h
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    linear_combination h

/-- A complex affine cumulative trace satisfies the correct subarc
bisection statement. This is a sufficient contour geometry, not a claim
about all contours in the printed §6.5. -/
theorem complex_affine_subarc_bisection (w v : ℂ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (w + (t : ℂ) * v) - w = (w + v) - (w + (t : ℂ) * v) := by
  refine ⟨1 / 2, ?_, ?_⟩
  · constructor <;> norm_num
  · norm_num
    ring


/-- Complex scalar identity explaining the different Woodhouse/Peters
normalizations. It is valid even at a = 0. -/
theorem complex_I_normalization (a z : ℂ) :
    a⁻¹ * z = Complex.I * ((a * Complex.I)⁻¹ * z) := by
  rw [mul_inv_rev]
  simp [← mul_assoc, Complex.I_ne_zero]

/-- Woodhouse's 1/(2πi) convention, using exactly the same unit-circle
integrand as the published Peters et al. 1/(2π) convention. -/
def woodhouse1992Integral {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (p : X) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    circleIntegral (fun z => woodhouseIntegrand ξ τ f p z / z) 0 1

/-- Φ_Peters = i Φ_Woodhouse for the two stated normalization conventions.
The factor is algebraic and does not imply general complex subarc bisection. -/
theorem peters_woodhouse_I_factor {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (p : X) :
    woodhouseIntegral ξ τ f p = Complex.I * woodhouse1992Integral ξ τ f p := by
  simpa [woodhouseIntegral, woodhouse1992Integral] using
    complex_I_normalization (2 * (Real.pi : ℂ))
      (circleIntegral (fun z => woodhouseIntegrand ξ τ f p z / z) 0 1)


end
end Peters2024

#print axioms Peters2024.freeAction_reflection
#print axioms Peters2024.freePhase_reflection
#print axioms Peters2024.freeAction_equal_of_squared_displacement
#print axioms Peters2024.freePhase_equal_of_squared_displacement
#print axioms Peters2024.freePhase_symmetric_endpoints
#print axioms Peters2024.freePhase_nonantipodal_example
#print axioms Peters2024.freeAction_duration_obstruction
#print axioms Peters2024.continuous_oneDimFreePhase
#print axioms Peters2024.complex_subarc_bisection_iff_midpoint
#print axioms Peters2024.complex_affine_subarc_bisection
#print axioms Peters2024.complex_I_normalization
#print axioms Peters2024.peters_woodhouse_I_factor
