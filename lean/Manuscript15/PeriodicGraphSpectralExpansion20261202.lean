import Manuscript15.PeriodicGraphSpectralDomain20261202
import Mathlib.Analysis.InnerProductSpace.l2Space
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphSpectralExpansion20261202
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
open Manuscript15.PeriodicGraphHilbertBasis20261202
open Manuscript15.PeriodicGraphSpectralCoordinates20261202
open Manuscript15.PeriodicGraphSpectralDomain20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
def spectralOperator (b : Background T) (u : PivotSpace b) (h : spectralDomain b u) : PivotSpace b :=
  (graphBasis b).repr.symm (⟨fun i => eigenvalue b i * coeff b u i,h⟩ : lp (fun _ : EigenIndex b => ℂ) 2)
theorem spectral_operator_graph (b : Background T) (u : PivotSpace b) (h : spectralDomain b u) :
    weightedGraph b u (spectralOperator b u h) := by
  apply (graph_coordinates_iff b u _).2
  intro i
  unfold coeff spectralOperator
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl
theorem spectral_operator_unique (b : Background T) (u f : PivotSpace b) (h : spectralDomain b u)
    (hf : weightedGraph b u f) : spectralOperator b u h = f :=
  weighted_graph_single b (spectral_operator_graph b u h) hf
theorem spectral_operator_expansion (b : Background T) (u : PivotSpace b) (h : spectralDomain b u) :
    HasSum (fun i : EigenIndex b => (eigenvalue b i * coeff b u i) • graphBasis b i)
      (spectralOperator b u h) :=
  (graphBasis b).hasSum_repr_symm (⟨_,h⟩ : lp (fun _ : EigenIndex b => ℂ) 2)
theorem graph_operator_expansion (b : Background T) (u f : PivotSpace b) (h : weightedGraph b u f) :
    HasSum (fun i : EigenIndex b => (eigenvalue b i * coeff b u i) • graphBasis b i) f := by
  have hd := (spectral_domain_iff b u).1 ⟨f,h⟩
  rw [← spectral_operator_unique b u f hd h]
  exact spectral_operator_expansion b u hd
end Manuscript15.PeriodicGraphSpectralExpansion20261202
#print axioms Manuscript15.PeriodicGraphSpectralExpansion20261202.spectral_operator_graph
#print axioms Manuscript15.PeriodicGraphSpectralExpansion20261202.spectral_operator_unique
#print axioms Manuscript15.PeriodicGraphSpectralExpansion20261202.spectral_operator_expansion
#print axioms Manuscript15.PeriodicGraphSpectralExpansion20261202.graph_operator_expansion
