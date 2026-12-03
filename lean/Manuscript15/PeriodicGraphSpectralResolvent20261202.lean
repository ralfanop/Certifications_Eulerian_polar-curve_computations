import Manuscript15.PeriodicGraphSpectralExpansion20261202
import Mathlib.Analysis.InnerProductSpace.l2Space
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphSpectralResolvent20261202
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
open Manuscript15.PeriodicGraphSpectralExpansion20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
theorem shifted_coordinates (b : Background T) (z : ℂ) (u f : PivotSpace b)
    (h : weightedGraph b u (f+z • u)) (i : EigenIndex b) :
    coeff b f i = (eigenvalue b i-z)*coeff b u i := by
  have hh := (graph_coordinates_iff b u (f+z • u)).1 h i
  unfold coeff at hh ⊢
  rw [map_add,map_smul] at hh
  change (graphBasis b).repr f i + z * (graphBasis b).repr u i =
    eigenvalue b i * (graphBasis b).repr u i at hh
  linear_combination hh
theorem shifted_resolvent_expansion (b : Background T) (z : ℂ) (u f : PivotSpace b)
    (h : weightedGraph b u (f+z • u)) (hz : ∀ i : EigenIndex b, eigenvalue b i ≠ z) :
    HasSum (fun i : EigenIndex b => (coeff b f i/(eigenvalue b i-z)) • graphBasis b i) u := by
  have he : ∀ i : EigenIndex b, coeff b f i/(eigenvalue b i-z) = coeff b u i := by
    intro i
    rw [shifted_coordinates b z u f h i,mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hz i))]
  have hfun : (fun i : EigenIndex b => (coeff b f i / (eigenvalue b i - z)) • graphBasis b i) =
      (fun i : EigenIndex b => coeff b u i • graphBasis b i) := by
    funext i
    rw [he i]
  rw [hfun]
  exact (graphBasis b).hasSum_repr u
theorem shifted_resolvent_unique (b : Background T) (z : ℂ) (u v f : PivotSpace b)
    (hu : weightedGraph b u (f+z • u)) (hv : weightedGraph b v (f+z • v))
    (hz : ∀ i : EigenIndex b, eigenvalue b i ≠ z) : u=v :=
  (shifted_resolvent_expansion b z u f hu hz).unique (shifted_resolvent_expansion b z v f hv hz)
end Manuscript15.PeriodicGraphSpectralResolvent20261202
#print axioms Manuscript15.PeriodicGraphSpectralResolvent20261202.shifted_coordinates
#print axioms Manuscript15.PeriodicGraphSpectralResolvent20261202.shifted_resolvent_expansion
#print axioms Manuscript15.PeriodicGraphSpectralResolvent20261202.shifted_resolvent_unique
