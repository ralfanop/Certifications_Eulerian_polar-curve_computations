import Manuscript15.CoerciveFormGraph20261201
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Compact inverse and completeness of the inverse eigenfamily,
using the actual Hilbert form inverse of CoerciveFormGraph20261201.
The periodic weighted Sobolev compact embedding is not asserted here. -/
noncomputable section
open scoped InnerProductSpace
open Module.End
namespace Manuscript15.CoerciveCompactSpectrum20261201
open Manuscript15.CoerciveFormGraph20261201

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem compact_inverse (J : E →L[ℂ] H) (hJ : IsCompactOperator J) :
    IsCompactOperator (inverse J) := by
  change IsCompactOperator (J ∘ J.adjoint)
  exact hJ.comp_clm J.adjoint

theorem inverse_selfAdjoint (J : E →L[ℂ] H) :
    IsSelfAdjoint (inverse J) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.2 (inverse_adjoint J)

theorem eigenfamily_complete (J : E →L[ℂ] H) (hJ : IsCompactOperator J) :
    (⨆ μ : ℂ, eigenspace (inverse J : Module.End ℂ H) μ)ᗮ = ⊥ := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inverse_selfAdjoint J)
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (compact_inverse J hJ) hs

theorem nonzero_eigenspace_finite (J : E →L[ℂ] H) (hJ : IsCompactOperator J)
    (μ : ℂ) (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (eigenspace (inverse J : Module.End ℂ H) μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (compact_inverse J hJ) μ hμ

theorem zero_eigenvector_trivial (J : E →L[ℂ] H)
    (hd : J.range.topologicalClosure = ⊤) (u : H)
    (hu : inverse J u = 0) : u = 0 := by
  apply inverse_injective J hd
  simpa using hu

theorem inverse_eigen_to_graph (J : E →L[ℂ] H) (μ : ℂ) (hμ : μ ≠ 0)
    (u : H) (hu : inverse J u = μ • u) :
    graph J u (μ⁻¹ • u) := by
  change u = inverse J (μ⁻¹ • u)
  rw [map_smul, hu, smul_smul, inv_mul_cancel₀ hμ, one_smul]

theorem graph_eigen_to_inverse (J : E →L[ℂ] H) (lam : ℂ) (hlam : lam ≠ 0)
    (u : H) (hu : graph J u (lam • u)) :
    inverse J u = lam⁻¹ • u := by
  change u = inverse J (lam • u) at hu
  rw [map_smul] at hu
  calc
    inverse J u = lam⁻¹ • (lam • inverse J u) := by
      rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
    _ = lam⁻¹ • u := by rw [← hu]

theorem zero_graph_eigenvector (J : E →L[ℂ] H) (u : H)
    (hu : graph J u 0) : u=0 := by
  simpa [graph] using hu

end Manuscript15.CoerciveCompactSpectrum20261201

#print axioms Manuscript15.CoerciveCompactSpectrum20261201.compact_inverse
#print axioms Manuscript15.CoerciveCompactSpectrum20261201.inverse_selfAdjoint
#print axioms Manuscript15.CoerciveCompactSpectrum20261201.eigenfamily_complete
#print axioms Manuscript15.CoerciveCompactSpectrum20261201.nonzero_eigenspace_finite
#print axioms Manuscript15.CoerciveCompactSpectrum20261201.zero_eigenvector_trivial
#print axioms Manuscript15.CoerciveCompactSpectrum20261201.inverse_eigen_to_graph
#print axioms Manuscript15.CoerciveCompactSpectrum20261201.graph_eigen_to_inverse
#print axioms Manuscript15.CoerciveCompactSpectrum20261201.zero_graph_eigenvector
