import Manuscript15.PeriodicGraphEigenspace20261202
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicGraphSpectralComplete20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedPositiveSpectrum20261202
open Manuscript15.PeriodicWeightedSpectralOrthogonality20261202
open Manuscript15.CoerciveFormGraph20261201
open Manuscript15.CoerciveCompactSpectrum20261201
open Manuscript15.PeriodicGraphEigenspace20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
theorem graph_eigenspace_sup (b : Background T) :
    (⨆ lam : ℂ, graphEigenspace b lam) =
      ⨆ mu : ℂ, eigenspace (weightedInverse b : Module.End ℂ (PivotSpace b)) mu := by
  apply le_antisymm
  · refine iSup_le (fun lam => ?_)
    by_cases h : lam=0
    · rw [h,graph_eigenspace_zero]
      exact bot_le
    · rw [graph_eigenspace_reciprocal b lam h]
      exact le_iSup _ lam⁻¹
  · refine iSup_le (fun mu => ?_)
    by_cases h : mu=0
    · rw [h,inverse_eigenspace_zero]
      exact bot_le
    · have he := graph_eigenspace_reciprocal b mu⁻¹ (inv_ne_zero h)
      rw [inv_inv] at he
      rw [← he]
      exact le_iSup _ mu⁻¹

theorem graph_eigenfamily_complete (b : Background T) :
    (⨆ lam : ℂ, graphEigenspace b lam)ᗮ = ⊥ := by
  rw [graph_eigenspace_sup]
  exact weighted_eigenfamily_complete b

theorem graph_eigenfamily_dense (b : Background T) :
    (⨆ lam : ℂ, graphEigenspace b lam).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,graph_eigenfamily_complete]
  exact Submodule.bot_orthogonal_eq_top
end Manuscript15.PeriodicGraphSpectralComplete20261202
#print axioms Manuscript15.PeriodicGraphSpectralComplete20261202.graph_eigenspace_sup
#print axioms Manuscript15.PeriodicGraphSpectralComplete20261202.graph_eigenfamily_complete
#print axioms Manuscript15.PeriodicGraphSpectralComplete20261202.graph_eigenfamily_dense
