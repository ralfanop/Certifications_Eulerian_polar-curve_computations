import Peters56_65Repairs
import BorsukUlamTwo
import Mathlib.Tactic.Ring

/-!
A concrete conditional successor to the Peters et al. (2024) Feynman result:
a one-dimensional free-particle kernel of fixed duration whose scalar
prefactor depends on duration, but not on the initial or final positions.
We prove continuity and its sphere-parameterized Borsuk–Ulam consequence.

This is NOT a construction of the infinite-dimensional Feynman path integral,
nor a claim that arbitrary curved-surface propagators have this form.

For Woodhouse's complex contours, we also prove that nonzero complex changes
of normalization preserve the existence (or failure) of an exact subarc
bisection. In particular, multiplying by i cannot repair a false bisection
assertion.
-/

namespace Peters2024
noncomputable section

/-- A time-dependent scalar prefactor times the exact fixed-duration free
phase. The prefactor can be the usual free-particle normalization in a
chosen physical model, where the additional assumptions m>0 and T>0 apply. -/
def freeModelKernel (A : ℝ → ℂ) (m T a b : ℝ) : ℂ :=
  A T * oneDimFreePhase m T a b

theorem freeModelKernel_reflection (A : ℝ → ℂ) (m T a b : ℝ) :
    freeModelKernel A m T (2*b-a) b = freeModelKernel A m T a b := by
  simp [freeModelKernel, freePhase_reflection]

theorem freeModelKernel_equal_of_squared_displacement
    (A : ℝ → ℂ) (m T a b c : ℝ)
    (h : (b-a)^2 = (b-c)^2) :
    freeModelKernel A m T a b = freeModelKernel A m T c b := by
  simp [freeModelKernel, freePhase_equal_of_squared_displacement m T a b c h]

theorem freeModelKernel_nonantipodal (A : ℝ → ℂ) :
    freeModelKernel A 1 1 0 1 = freeModelKernel A 1 1 2 1 := by
  apply freeModelKernel_equal_of_squared_displacement
  norm_num

/-- The actual position-dependent kernel of this explicit model is
continuous; no convergence hypothesis is smuggled into the statement. -/
theorem continuous_freeModelKernel (A : ℝ → ℂ) (m T b : ℝ) :
    Continuous (fun a : ℝ => freeModelKernel A m T a b) := by
  exact continuous_const.mul (continuous_oneDimFreePhase m T b)

/-- Any continuous assignment of real initial positions to the 2-sphere
produces an antipodally coincident free-model kernel. The Borsuk–Ulam
theorem used is the independent Mathlib-only dimension-two proof. -/
theorem freeModelKernel_antipodal_sphere (A : ℝ → ℂ)
    (m T b : ℝ) (u : Sphere 2 → ℝ) (hu : Continuous u) :
    ∃ p : Sphere 2,
      freeModelKernel A m T (u p) b =
      freeModelKernel A m T (u (-p)) b := by
  let F : Sphere 2 → ℂ := fun p => freeModelKernel A m T (u p) b
  have hF : Continuous F := (continuous_freeModelKernel A m T b).comp hu
  obtain ⟨p, hp⟩ := borsukUlam_two (complexCoordinates ∘ F)
    (continuous_complexCoordinates.comp hF)
  exact ⟨p, injective_complexCoordinates hp⟩

/-- Exact subarc bisection is invariant under every nonzero complex
normalization factor, not just positive real rescaling. -/
theorem complex_bisection_iff_scaled (c : ℂ) (hc : c ≠ 0)
    (F : ℝ → ℂ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, F t - F 0 = F 1 - F t) ↔
    (∃ t ∈ Set.Icc (0 : ℝ) 1,
      c * F t - c * F 0 = c * F 1 - c * F t) := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    calc
      c * F t - c * F 0 = c * (F t - F 0) := by ring
      _ = c * (F 1 - F t) := by rw [h]
      _ = c * F 1 - c * F t := by ring
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    have hh : c * (F t - F 0) = c * (F 1 - F t) := by
      calc
        c * (F t - F 0) = c * F t - c * F 0 := by ring
        _ = c * F 1 - c * F t := h
        _ = c * (F 1 - F t) := by ring
    exact mul_left_cancel₀ hc hh

/-- In particular, the Peters/Woodhouse factor i cannot change the
validity of the complex subarc-bisection property. -/
theorem complex_bisection_iff_I_factor (F : ℝ → ℂ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, F t - F 0 = F 1 - F t) ↔
    (∃ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.I * F t - Complex.I * F 0 =
      Complex.I * F 1 - Complex.I * F t) :=
  complex_bisection_iff_scaled Complex.I Complex.I_ne_zero F

end
end Peters2024

#print axioms Peters2024.freeModelKernel_reflection
#print axioms Peters2024.freeModelKernel_equal_of_squared_displacement
#print axioms Peters2024.freeModelKernel_nonantipodal
#print axioms Peters2024.continuous_freeModelKernel
#print axioms Peters2024.freeModelKernel_antipodal_sphere
#print axioms Peters2024.complex_bisection_iff_scaled
#print axioms Peters2024.complex_bisection_iff_I_factor
