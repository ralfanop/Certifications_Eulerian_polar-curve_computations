import Manuscript15.PeriodicGraphBasisVectors20261202
import Mathlib.Analysis.InnerProductSpace.l2Space
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphHilbertBasis20261202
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
open Manuscript15.PeriodicGraphSpectralComplete20261202
open Manuscript15.PeriodicGraphMultiplicity20261202
open Manuscript15.PeriodicGraphEigenTests20261202
open Manuscript15.PeriodicGraphBasisVectors20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
theorem eigenspace_le_span (b : Background T) (r : ℂ) :
    graphEigenspace b r ≤ Submodule.span ℂ (Set.range (basisVector b)) := by
  by_cases hr : r=0
  · rw [hr,graph_eigenspace_zero]
    exact bot_le
  · intro x hx
    let l : {z : ℂ // z ≠ 0} := ⟨r,hr⟩
    let u : graphEigenspace b r := ⟨x,hx⟩
    have h := congrArg (fun y : graphEigenspace b r => (y : PivotSpace b)) ((localBasis b l).sum_repr u)
    simp only [Submodule.coe_sum,Submodule.coe_smul] at h
    change (∑ i, (localBasis b l).repr u i • basisVector b ⟨l,i⟩) = x at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l,i⟩,rfl⟩)
theorem basis_span (b : Background T) :
    Submodule.span ℂ (Set.range (basisVector b)) = ⨆ r : ℂ, graphEigenspace b r := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (le_iSup (graphEigenspace b) (eigenvalue b i)) (basisVector_eigen b i)
  · exact iSup_le (eigenspace_le_span b)
def graphBasis (b : Background T) : HilbertBasis (EigenIndex b) ℂ (PivotSpace b) :=
  HilbertBasis.mkOfOrthogonalEqBot (basisVector_orthonormal b) (by
    rw [basis_span]
    exact graph_eigenfamily_complete b)
theorem graphBasis_apply (b : Background T) (i : EigenIndex b) :
    graphBasis b i = basisVector b i := by
  unfold graphBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
theorem graphBasis_eigen (b : Background T) (i : EigenIndex b) :
    weightedGraph b (graphBasis b i) (eigenvalue b i • graphBasis b i) := by
  rw [graphBasis_apply]
  exact basisVector_eigen b i
end Manuscript15.PeriodicGraphHilbertBasis20261202
#print axioms Manuscript15.PeriodicGraphHilbertBasis20261202.eigenspace_le_span
#print axioms Manuscript15.PeriodicGraphHilbertBasis20261202.basis_span
#print axioms Manuscript15.PeriodicGraphHilbertBasis20261202.graphBasis_apply
#print axioms Manuscript15.PeriodicGraphHilbertBasis20261202.graphBasis_eigen
