import Mathlib

/-!
Candidate proof for M14.125 Eq. (73), source identity
81e3d727a107bddc64eadf0d1132a8a06fd9701ffb6934fca7016c40a1783031.
The actual complex function is differentiated, not an abstract jet assumed
to satisfy a Riccati equation. Domains exclude zero, poles and (for PIII)
zeros of w. Formula cross-checked against the later author PDF, p.22.
-/
noncomputable section
namespace Manuscript14.PainleveIII
open Filter Topology

def w (z : ℂ) : ℂ := 1 / z - Complex.cos z / Complex.sin z

def riccati (z : ℂ) : ℂ := w z ^ 2 - 2 * w z / z + 1

theorem w_hasDerivAt (z : ℂ) (hz : z ≠ 0) (hs : Complex.sin z ≠ 0) :
    HasDerivAt w (riccati z) z := by
  have h1 := (hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id z) hz
  have h2 := (Complex.hasDerivAt_cos z).div (Complex.hasDerivAt_sin z) hs
  have h := h1.sub h2
  convert h using 1
  · unfold w
    rfl
  · unfold riccati w
    have ht := Complex.sin_sq_add_cos_sq z
    field_simp [hz, hs]
    linear_combination ht

theorem w_deriv (z : ℂ) (hz : z ≠ 0) (hs : Complex.sin z ≠ 0) :
    deriv w z = riccati z :=
  (w_hasDerivAt z hz hs).deriv

theorem riccati_hasDerivAt (z : ℂ) (hz : z ≠ 0) (hs : Complex.sin z ≠ 0) :
    HasDerivAt riccati
      (2 * w z * riccati z - 2 * riccati z / z + 2 * w z / z^2) z := by
  have hw := w_hasDerivAt z hz hs
  have hsq := hw.pow 2
  have hdiv := ((hasDerivAt_const z (2 : ℂ)).mul hw).div (hasDerivAt_id z) hz
  have h := (hsq.sub hdiv).add (hasDerivAt_const z (1 : ℂ))
  convert h using 1
  · unfold riccati
    rfl
  · field_simp [hz]
    <;> ring

theorem w_second_deriv (z : ℂ) (hz : z ≠ 0) (hs : Complex.sin z ≠ 0) :
    deriv (deriv w) z =
      2 * w z * riccati z - 2 * riccati z / z + 2 * w z / z^2 := by
  have he : deriv w =ᶠ[𝓝 z] riccati := by
    filter_upwards [continuousAt_id.eventually_ne hz,
      Complex.continuous_sin.continuousAt.eventually_ne hs] with y hy hsy
    exact w_deriv y hy hsy
  have h := riccati_hasDerivAt z hz hs
  have hd : HasDerivAt (deriv w)
      (2 * w z * riccati z - 2 * riccati z / z + 2 * w z / z^2) z := by
    first
    | exact h.congr_of_eventuallyEq he
    | exact h.congr_of_eventuallyEq he.symm
  exact hd.deriv

/-- Actual third Painlevé identity of Eq. (73) on its nonsingular domain. -/
theorem eq73_painleveIII (z : ℂ) (hz : z ≠ 0) (hs : Complex.sin z ≠ 0)
    (hw : w z ≠ 0) :
    deriv (deriv w) z =
      (deriv w z)^2 / w z - deriv w z / z +
        (3 - (w z)^2) / z + (w z)^3 - 1 / w z := by
  rw [w_second_deriv z hz hs, w_deriv z hz hs]
  unfold riccati
  field_simp [hz, hw] <;> ring

#print axioms w_hasDerivAt
#print axioms w_deriv
#print axioms riccati_hasDerivAt
#print axioms w_second_deriv
#print axioms eq73_painleveIII
end Manuscript14.PainleveIII
