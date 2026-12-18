import Manuscript13.EllisBronnikov20261124

/-! Manuscript 13 Proposition 4.11, 25 November CROSS_CONNECTIONS.
Use the certified radius derivatives, not new proofs of the classical
warped-product divergence and Ricci identities. The radial action is the
actual iterated real derivative of the radial flux; by complexification
it applies separately to real and imaginary parts of the scalar field.
The Ricci block uses the classical ultrastatic warped-product formula. -/
namespace Manuscript13.EllisGeometricReduction20261218
noncomputable section
open Manuscript13.EllisBronnikov20261124
open Matrix
open scoped BigOperators

def amplitude (a : ℝ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ := ψ u / radius a u

def flux (a : ℝ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  radius a u ^ 2 * deriv (amplitude a ψ) u

theorem flux_identity (a : ℝ) (ha : 0 < a) (ψ : ℝ → ℝ)
    (hψ : Differentiable ℝ ψ) (u : ℝ) :
    flux a ψ u = radius a u * deriv ψ u - (u / radius a u) * ψ u := by
  have hr := ne_of_gt (radius_pos a u ha)
  have hd := (hψ u).hasDerivAt.div (radius_derivative a u ha) hr
  unfold flux
  change radius a u ^ 2 * deriv (fun x => ψ x / radius a x) u = _
  have hd' : HasDerivAt (fun x => ψ x / radius a x) _ u := hd
  rw [hd'.deriv]
  field_simp [hr] <;> ring

theorem flux_derivative (a : ℝ) (ha : 0 < a) (ψ : ℝ → ℝ)
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (u : ℝ) :
    HasDerivAt (flux a ψ)
      (radius a u * deriv (deriv ψ) u - (a^2 / radius a u^3) * ψ u) u := by
  have he : flux a ψ = fun x =>
      radius a x * deriv ψ x - (x / radius a x) * ψ x :=
    funext (flux_identity a ha ψ hψ)
  rw [he]
  convert ((radius_derivative a u ha).mul (hψ' u).hasDerivAt).sub
    ((radius_slope_derivative a u ha).mul (hψ u).hasDerivAt) using 1 <;> ring

/-- Negative spatial Laplacian on an angular mode of eigenvalue ℓ(ℓ+1).
The warped-product divergence formula is the classical input here. -/
def radialAction (a L : ℝ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  -(deriv (flux a ψ) u / radius a u^2) +
    L / radius a u^2 * amplitude a ψ u

theorem radial_reduction (a : ℝ) (ha : 0 < a) (ℓ : ℕ) (ψ : ℝ → ℝ)
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (u : ℝ) :
    radius a u * radialAction a ((ℓ : ℝ) * ((ℓ : ℝ)+1)) ψ u =
      -deriv (deriv ψ) u + ((ℓ : ℝ) * ((ℓ : ℝ)+1) / (u^2+a^2)
        + potential a u) * ψ u := by
  have hr := ne_of_gt (radius_pos a u ha)
  unfold radialAction amplitude
  rw [(flux_derivative a ha ψ hψ hψ' u).deriv]
  rw [← radius_sq a u, ← radial_potential_identity a u ha]
  field_simp [hr] <;> ring

theorem separated_equation_iff (a : ℝ) (ha : 0 < a) (ℓ : ℕ) (ω : ℝ)
    (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) (u : ℝ) :
    radialAction a ((ℓ : ℝ)*((ℓ : ℝ)+1)) ψ u = ω^2 * amplitude a ψ u ↔
      -deriv (deriv ψ) u + ((ℓ : ℝ)*((ℓ : ℝ)+1)/(u^2+a^2) + potential a u)*ψ u =
        ω^2 * ψ u := by
  have hr := ne_of_gt (radius_pos a u ha)
  have h := radial_reduction a ha ℓ ψ hψ hψ' u
  have hscale : radius a u * (ω^2 * amplitude a ψ u) = ω^2 * ψ u := by
    unfold amplitude
    field_simp [hr] <;> ring
  rw [← h, ← hscale]
  constructor
  · intro hA
    rw [hA]
  · intro hA
    exact mul_left_cancel₀ hr hA

/-- Radial two-dimensional block of the Lorentz metric. -/
def radialMetric : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]

/-- Classical warped-product Ricci identities specialized to the certified radius. -/
def radialRicci (a u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, -2 * ((a^2 / radius a u^3) / radius a u)]

def radialNull : Fin 2 → ℝ := ![1, 1]

def contraction (T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i, ∑ j, radialNull i * T i j * radialNull j

theorem metric_null : contraction radialMetric = 0 := by
  norm_num [contraction, radialMetric, radialNull, Fin.sum_univ_two]

theorem ricci_null (a u : ℝ) (ha : 0 < a) :
    contraction (radialRicci a u) = -2 * potential a u := by
  simp [contraction, radialRicci, radialNull, Fin.sum_univ_two,
    radial_potential_identity a u ha]

def radialEinstein (a u scalarCurvature : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  radialRicci a u - (scalarCurvature / 2) • radialMetric

theorem einstein_null (a u scalarCurvature : ℝ) (ha : 0 < a) :
    contraction (radialEinstein a u scalarCurvature) = -2 * potential a u := by
  simp [contraction, radialEinstein, radialMetric, radialRicci, radialNull,
    Fin.sum_univ_two, radial_potential_identity a u ha] <;> ring

def radialEffective (a u scalarCurvature G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (8 * Real.pi * G)⁻¹ • radialEinstein a u scalarCurvature

theorem effective_null (a u scalarCurvature G : ℝ) (ha : 0 < a) (hG : 0 < G) :
    contraction (radialEffective a u scalarCurvature G) =
      -potential a u / (4 * Real.pi * G) := by
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hg : G ≠ 0 := ne_of_gt hG
  simp [contraction, radialEffective, radialEinstein, radialMetric, radialRicci, radialNull,
    Fin.sum_univ_two, radial_potential_identity a u ha] <;>
    field_simp [hp, hg] <;> ring

theorem effective_null_strict (a u scalarCurvature G : ℝ) (ha : 0 < a) (hG : 0 < G) :
    contraction (radialEffective a u scalarCurvature G) < 0 := by
  rw [effective_null a u scalarCurvature G ha hG]
  exact effective_null_energy_negative a u G ha hG

end
end Manuscript13.EllisGeometricReduction20261218

#print axioms Manuscript13.EllisGeometricReduction20261218.amplitude
#print axioms Manuscript13.EllisGeometricReduction20261218.flux
#print axioms Manuscript13.EllisGeometricReduction20261218.flux_identity
#print axioms Manuscript13.EllisGeometricReduction20261218.flux_derivative
#print axioms Manuscript13.EllisGeometricReduction20261218.radialAction
#print axioms Manuscript13.EllisGeometricReduction20261218.radial_reduction
#print axioms Manuscript13.EllisGeometricReduction20261218.separated_equation_iff
#print axioms Manuscript13.EllisGeometricReduction20261218.radialMetric
#print axioms Manuscript13.EllisGeometricReduction20261218.radialRicci
#print axioms Manuscript13.EllisGeometricReduction20261218.radialNull
#print axioms Manuscript13.EllisGeometricReduction20261218.contraction
#print axioms Manuscript13.EllisGeometricReduction20261218.metric_null
#print axioms Manuscript13.EllisGeometricReduction20261218.ricci_null
#print axioms Manuscript13.EllisGeometricReduction20261218.radialEinstein
#print axioms Manuscript13.EllisGeometricReduction20261218.einstein_null
#print axioms Manuscript13.EllisGeometricReduction20261218.radialEffective
#print axioms Manuscript13.EllisGeometricReduction20261218.effective_null
#print axioms Manuscript13.EllisGeometricReduction20261218.effective_null_strict
