import Manuscript15.PeriodicWeightedMultiplication20261202
import Manuscript15.PeriodicAllWeakTests20261202

/-! Identify the form graph with the actual weak flux equation,
in the Fourier-test sense. Classical C-infinity test equivalence is
a separate analytic identification. -/
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicWeightedFluxGraph20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedPivot20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedVariational20261202
open Manuscript15.PeriodicWeightedMultiplication20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicAllWeakTests20261202
variable {T : ℝ} [Fact (0 < T)]

def flux (b : Background T) (u : EnergySpace b) :=
  Kfield b (physicalDerivative T (toSeq b u))
def potential (b : Background T) (u : EnergySpace b) :=
  Vfield b (inclusion T (toSeq b u))
def source (b : Background T) (f : PivotSpace b) :=
  Kfield b (toL2 b f)

theorem form_pairing (b : Background T) (u g : EnergySpace b) :
    form b (toSeq b u) (toSeq b g) =
      ⟪flux b u,physicalDerivative T (toSeq b g)⟫_ℂ+
      ⟪potential b u,inclusion T (toSeq b g)⟫_ℂ := by
  unfold form flux potential Kfield Vfield
  exact (congrArg₂ (· + ·)
    (multiply_inner_left (k b) (physicalDerivative T (toSeq b u)) (physicalDerivative T (toSeq b g)) _ b.hK (k_bound b))
    (multiply_inner_left (v b) (inclusion T (toSeq b u)) (inclusion T (toSeq b g)) _ b.hV (v_bound b))).symm

theorem pivot_pairing (b : Background T) (f : PivotSpace b) (g : EnergySpace b) :
    pivotInner b (toL2 b f) (inclusion T (toSeq b g)) =
      ⟪source b f,inclusion T (toSeq b g)⟫_ℂ := by
  unfold pivotInner source Kfield
  exact (multiply_inner_left (k b) (toL2 b f) (inclusion T (toSeq b g)) _ b.hK (k_bound b)).symm

theorem flux_graph_iff (b : Background T) (x f : PivotSpace b) :
    weightedGraph b x f ↔ ∃ u : EnergySpace b,
      inclusion T (toSeq b u) = toL2 b x ∧
      allTests T (flux b u) (potential b u-source b f) := by
  rw [explicit_variational]
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,?_⟩
    intro g
    have hh := h ((toSeq b).symm g)
    rw [form_pairing,pivot_pairing,LinearEquiv.apply_symm_apply] at hh
    rw [inner_sub_right]
    have hc := congrArg (starRingEnd ℂ) hh
    rw [map_add,inner_conj_symm,inner_conj_symm,inner_conj_symm] at hc
    linear_combination hc
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,?_⟩
    intro g
    rw [form_pairing,pivot_pairing]
    have hh := h (toSeq b g)
    rw [inner_sub_right] at hh
    have hc := congrArg (starRingEnd ℂ) hh
    rw [map_sub,map_neg,inner_conj_symm,inner_conj_symm,inner_conj_symm] at hc
    linear_combination hc

theorem flux_graph_modes (b : Background T) (x f : PivotSpace b) :
    weightedGraph b x f ↔ ∃ u : EnergySpace b,
      inclusion T (toSeq b u) = toL2 b x ∧
      physicalModes T (flux b u) (potential b u-source b f) := by
  rw [flux_graph_iff]
  simp_rw [allTests_iff]

theorem flux_domain (b : Background T) (x f : PivotSpace b) (h : weightedGraph b x f) :
    ∃ u : EnergySpace b, inclusion T (toSeq b u) = toL2 b x ∧
      spectralH1 T (flux b u) := by
  obtain ⟨u,hu,hm⟩ := (flux_graph_modes b x f).1 h
  exact ⟨u,hu,(physicalModes_exists T (flux b u)).1 ⟨_,hm⟩⟩

end Manuscript15.PeriodicWeightedFluxGraph20261202
#print axioms Manuscript15.PeriodicWeightedFluxGraph20261202.form_pairing
#print axioms Manuscript15.PeriodicWeightedFluxGraph20261202.pivot_pairing
#print axioms Manuscript15.PeriodicWeightedFluxGraph20261202.flux_graph_iff
#print axioms Manuscript15.PeriodicWeightedFluxGraph20261202.flux_graph_modes
#print axioms Manuscript15.PeriodicWeightedFluxGraph20261202.flux_domain
