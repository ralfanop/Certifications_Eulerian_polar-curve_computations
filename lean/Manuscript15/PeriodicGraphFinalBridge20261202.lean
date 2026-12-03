import Manuscript15.PeriodicGraphSpectralResolvent20261202
import Manuscript15.PeriodicResolventHolomorphic20261202
import Manuscript15.PeriodicDifferentialRepresentative20261202
import Manuscript15.PeriodicClassicalWeakEquivalence20261202

noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphFinalBridge20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicGraphBasisVectors20261202
open Manuscript15.PeriodicGraphHilbertBasis20261202
open Manuscript15.PeriodicGraphSpectralCoordinates20261202
open Manuscript15.PeriodicGraphSpectralDomain20261202
open Manuscript15.PeriodicGraphSpectralExpansion20261202
open Manuscript15.PeriodicGraphSpectralResolvent20261202
open Manuscript15.PeriodicWeightedActualResolvent20261202
open Manuscript15.PeriodicDifferentialDomain20261202
open Manuscript15.PeriodicDifferentialOperator20261202
open Manuscript15.PeriodicWeightedFluxGraph20261202
open Manuscript15.PeriodicClassicalWeakEquivalence20261202
open Manuscript15.PeriodicFourierSobolev20261201
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b

theorem disk_denominator_ne_zero (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (i : EigenIndex b) : eigenvalue b i ≠ z := by
  intro he
  have hg := graphBasis_eigen b i
  rw [he] at hg
  have hr := resolvent_recovers b z hz (graphBasis b i) (z • graphBasis b i) hg
  rw [sub_self,map_zero] at hr
  have hn := basisVector_norm b i
  rw [← graphBasis_apply b i,← hr,norm_zero] at hn
  norm_num at hn

theorem actual_resolvent_spectral_expansion (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (f : PivotSpace b) :
    HasSum (fun i : EigenIndex b => (coeff b f i/(eigenvalue b i-z)) • graphBasis b i)
      (resolvent b z hz f) :=
  shifted_resolvent_expansion b z _ f (resolvent_graph b z hz f) (disk_denominator_ne_zero b z hz)

theorem differential_domain_spectral_iff (b : Background T) (x : PivotSpace b) :
    differentialDomain b x ↔ Summable
      (fun i : EigenIndex b => ((eigenvalue b i).re)^2 * ‖coeff b x i‖^2) :=
  (differential_domain_iff b x).trans (spectral_domain_real_iff b x)

theorem actual_operator_spectral_expansion (b : Background T) (x : actualDomain b) :
    HasSum (fun i : EigenIndex b => (eigenvalue b i * coeff b x.1 i) • graphBasis b i)
      (actualOperator b x) :=
  graph_operator_expansion b x.1 _ (operator_graph b x)

theorem graph_classical_tests_iff (b : Background T) (x f : PivotSpace b) :
    weightedGraph b x f ↔ ∃ u : EnergySpace b,
      inclusion T (toSeq b u) = toL2 b x ∧
      classicalTests T (flux b u) (potential b u-source b f) := by
  rw [flux_graph_modes]
  simp_rw [classicalTests_iff]


/-- The coefficient convention is the actual weighted pivot inner product. -/
theorem spectral_coefficient_inner (b : Background T) (x : PivotSpace b) (i : EigenIndex b) :
    coeff b x i = ⟪graphBasis b i,x⟫_ℂ :=
  (graphBasis b).repr_apply_apply x i

theorem differential_domain_inner_iff (b : Background T) (x : PivotSpace b) :
    differentialDomain b x ↔ Summable
      (fun i : EigenIndex b => ((eigenvalue b i).re)^2 * ‖⟪graphBasis b i,x⟫_ℂ‖^2) := by
  simpa only [spectral_coefficient_inner] using differential_domain_spectral_iff b x

theorem actual_operator_inner_expansion (b : Background T) (x : actualDomain b) :
    HasSum (fun i : EigenIndex b =>
      (eigenvalue b i * ⟪graphBasis b i,x.1⟫_ℂ) • graphBasis b i)
      (actualOperator b x) := by
  simpa only [spectral_coefficient_inner] using actual_operator_spectral_expansion b x

theorem actual_resolvent_inner_expansion (b : Background T) (z : ℂ)
    (hz : ‖z‖ < 8/7) (f : PivotSpace b) :
    HasSum (fun i : EigenIndex b =>
      (⟪graphBasis b i,f⟫_ℂ/(eigenvalue b i-z)) • graphBasis b i)
      (resolvent b z hz f) := by
  simpa only [spectral_coefficient_inner] using actual_resolvent_spectral_expansion b z hz f

end Manuscript15.PeriodicGraphFinalBridge20261202
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.disk_denominator_ne_zero
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.actual_resolvent_spectral_expansion
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.differential_domain_spectral_iff
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.actual_operator_spectral_expansion
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.graph_classical_tests_iff
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.spectral_coefficient_inner
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.differential_domain_inner_iff
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.actual_operator_inner_expansion
#print axioms Manuscript15.PeriodicGraphFinalBridge20261202.actual_resolvent_inner_expansion
