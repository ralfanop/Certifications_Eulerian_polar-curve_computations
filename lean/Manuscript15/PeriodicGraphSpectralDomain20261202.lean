import Manuscript15.PeriodicGraphSpectralCoordinates20261202
import Mathlib.Analysis.InnerProductSpace.l2Space
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphSpectralDomain20261202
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
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
def spectralDomain (b : Background T) (u : PivotSpace b) : Prop :=
  Memℓp (fun i : EigenIndex b => eigenvalue b i * coeff b u i) 2
theorem spectral_domain_iff (b : Background T) (u : PivotSpace b) :
    (∃ f : PivotSpace b, weightedGraph b u f) ↔ spectralDomain b u := by
  constructor
  · rintro ⟨f,hf⟩
    have h := (graph_coordinates_iff b u f).1 hf
    have he : (fun i : EigenIndex b => eigenvalue b i * coeff b u i) = fun i => (graphBasis b).repr f i := by
      funext i
      exact (h i).symm
    unfold spectralDomain
    rw [he]
    exact lp.memℓp ((graphBasis b).repr f)
  · intro h
    let a : lp (fun _ : EigenIndex b => ℂ) 2 := ⟨_,h⟩
    refine ⟨(graphBasis b).repr.symm a,(graph_coordinates_iff b u _).2 ?_⟩
    intro i
    unfold coeff
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
theorem spectral_domain_sq_iff (b : Background T) (u : PivotSpace b) :
    spectralDomain b u ↔ Summable (fun i : EigenIndex b => ‖eigenvalue b i * coeff b u i‖^2) := by
  unfold spectralDomain
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (memℓp_gen_iff (f := fun i : EigenIndex b => eigenvalue b i * coeff b u i) (by norm_num : 0 < (2:ℝ≥0∞).toReal))
theorem spectral_domain_real_iff (b : Background T) (u : PivotSpace b) :
    (∃ f : PivotSpace b, weightedGraph b u f) ↔ Summable
      (fun i : EigenIndex b => ((eigenvalue b i).re)^2 * ‖coeff b u i‖^2) := by
  rw [spectral_domain_iff,spectral_domain_sq_iff]
  have he : ∀ i : EigenIndex b, ‖eigenvalue b i * coeff b u i‖^2 =
      ((eigenvalue b i).re)^2 * ‖coeff b u i‖^2 := by
    intro i
    have hr : eigenvalue b i = ((eigenvalue b i).re:ℂ) := by
      apply Complex.ext <;> simp [(basisVector_real b i).1]
    rw [norm_mul,mul_pow,hr,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [he]
end Manuscript15.PeriodicGraphSpectralDomain20261202
#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.spectral_domain_iff
#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.spectral_domain_sq_iff
#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.spectral_domain_real_iff
