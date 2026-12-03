import Manuscript15.PeriodicGraphHilbertBasis20261202
import Mathlib.Analysis.InnerProductSpace.l2Space
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphSpectralCoordinates20261202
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
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
def coeff (b : Background T) (u : PivotSpace b) (i : EigenIndex b) : ℂ :=
  (graphBasis b).repr u i
theorem eigenvalue_ne_zero (b : Background T) (i : EigenIndex b) : eigenvalue b i ≠ 0 := i.1.2
theorem eigenvalue_conj (b : Background T) (i : EigenIndex b) :
    (starRingEnd ℂ) (eigenvalue b i) = eigenvalue b i := by
  apply Complex.ext <;> simp [(basisVector_real b i).1]
theorem inverse_on_basis (b : Background T) (i : EigenIndex b) :
    weightedInverse b (graphBasis b i) = (eigenvalue b i)⁻¹ • graphBasis b i :=
  graph_eigen_to_inverse (pivotEmbedding b) _ (eigenvalue_ne_zero b i) _ (graphBasis_eigen b i)
theorem inverse_coordinates (b : Background T) (u : PivotSpace b) (i : EigenIndex b) :
    coeff b (weightedInverse b u) i = (eigenvalue b i)⁻¹ * coeff b u i := by
  unfold coeff
  rw [(graphBasis b).repr_apply_apply,(graphBasis b).repr_apply_apply,
    ← weighted_symmetry b (graphBasis b i) u,inverse_on_basis,inner_smul_left,map_inv₀,eigenvalue_conj]
theorem graph_coordinates_iff (b : Background T) (u f : PivotSpace b) :
    weightedGraph b u f ↔ ∀ i : EigenIndex b, coeff b f i = eigenvalue b i * coeff b u i := by
  constructor
  · intro h i
    change u = weightedInverse b f at h
    rw [h,inverse_coordinates,← mul_assoc,mul_inv_cancel₀ (eigenvalue_ne_zero b i),one_mul]
  · intro h
    change u = weightedInverse b f
    apply (graphBasis b).repr.injective
    ext i
    change coeff b u i = coeff b (weightedInverse b f) i
    rw [inverse_coordinates,h i,← mul_assoc,inv_mul_cancel₀ (eigenvalue_ne_zero b i),one_mul]
end Manuscript15.PeriodicGraphSpectralCoordinates20261202
#print axioms Manuscript15.PeriodicGraphSpectralCoordinates20261202.eigenvalue_ne_zero
#print axioms Manuscript15.PeriodicGraphSpectralCoordinates20261202.eigenvalue_conj
#print axioms Manuscript15.PeriodicGraphSpectralCoordinates20261202.inverse_on_basis
#print axioms Manuscript15.PeriodicGraphSpectralCoordinates20261202.inverse_coordinates
#print axioms Manuscript15.PeriodicGraphSpectralCoordinates20261202.graph_coordinates_iff
