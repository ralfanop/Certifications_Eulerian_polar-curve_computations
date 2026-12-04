import Manuscript15.PeriodicGraphCompactGap20261203
import Manuscript15.PeriodicGraphResolventExistence20261203

noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphBoundedResolvent20261203
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicGraphBasisVectors20261202
open Manuscript15.PeriodicGraphHilbertBasis20261202
open Manuscript15.PeriodicGraphSpectralCoordinates20261202
open Manuscript15.PeriodicGraphSpectralDomain20261202
open Manuscript15.PeriodicGraphSpectralResolvent20261202
open Manuscript15.PeriodicGraphResolventExistence20261203
open Manuscript15.PeriodicGraphCompactGap20261203
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b

theorem coeff_add (b : Background T) (f g : PivotSpace b) (i : EigenIndex b) :
    coeff b (f+g) i = coeff b f i + coeff b g i := by
  unfold coeff
  rw [map_add]
  rfl

theorem coeff_smul (b : Background T) (c : ℂ) (f : PivotSpace b) (i : EigenIndex b) :
    coeff b (c • f) i = c * coeff b f i := by
  unfold coeff
  rw [map_smul]
  rfl

theorem spectralResolvent_norm_le (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) :
    ‖spectralResolvent b z δ hδ hg f‖ ≤ δ⁻¹ * ‖f‖ := by
  let u := spectralResolvent b z δ hδ hg f
  let c : ℂ := (δ⁻¹ : ℝ)
  have hc : ‖c‖ = δ⁻¹ := by
    change ‖((δ⁻¹ : ℝ) : ℂ)‖ = δ⁻¹
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
  have hpoint : ∀ i : EigenIndex b, ‖(graphBasis b).repr u i‖ ≤
      ‖(c • (graphBasis b).repr f) i‖ := by
    intro i
    change ‖coeff b u i‖ ≤ ‖c • coeff b f i‖
    rw [spectralResolvent_coeff b z δ hδ hg f i,norm_smul,hc]
    simpa [div_eq_mul_inv,mul_comm] using quotient_norm_bound b z δ hδ hg f i
  have h := lp.norm_mono (p := (2:ℝ≥0∞)) (by norm_num) hpoint
  calc
    ‖spectralResolvent b z δ hδ hg f‖ = ‖(graphBasis b).repr u‖ :=
      ((graphBasis b).repr.norm_map u).symm
    _ ≤ ‖c • (graphBasis b).repr f‖ := h
    _ = δ⁻¹ * ‖f‖ := by rw [norm_smul,hc,(graphBasis b).repr.norm_map]

def resolventLinear (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖) :
    PivotSpace b →ₗ[ℂ] PivotSpace b where
  toFun := spectralResolvent b z δ hδ hg
  map_add' f g := by
    apply (graphBasis b).repr.injective
    ext i
    change coeff b (spectralResolvent b z δ hδ hg (f+g)) i =
      coeff b (spectralResolvent b z δ hδ hg f + spectralResolvent b z δ hδ hg g) i
    rw [coeff_add, spectralResolvent_coeff, spectralResolvent_coeff, spectralResolvent_coeff,
      coeff_add, add_div]
  map_smul' c f := by
    apply (graphBasis b).repr.injective
    ext i
    change coeff b (spectralResolvent b z δ hδ hg (c • f)) i =
      coeff b (c • spectralResolvent b z δ hδ hg f) i
    rw [coeff_smul, spectralResolvent_coeff, spectralResolvent_coeff, coeff_smul, mul_div_assoc]

def boundedResolvent (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖) :
    PivotSpace b →L[ℂ] PivotSpace b :=
  (resolventLinear b z δ hδ hg).mkContinuous δ⁻¹
    (spectralResolvent_norm_le b z δ hδ hg)

theorem boundedResolvent_opNorm (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖) :
    ‖boundedResolvent b z δ hδ hg‖ ≤ δ⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le)
  exact spectralResolvent_norm_le b z δ hδ hg

def fullResolvent (b : Background T) (z : ℂ) (hz : z ∉ graphSpectrum b) :
    PivotSpace b →L[ℂ] PivotSpace b :=
  boundedResolvent b z (Metric.infDist z (graphSpectrum b))
    (spectrum_distance_pos b z hz) (spectrum_distance_le b z)

theorem fullResolvent_norm (b : Background T) (z : ℂ) (hz : z ∉ graphSpectrum b) :
    ‖fullResolvent b z hz‖ ≤ 1 / Metric.infDist z (graphSpectrum b) := by
  simpa only [fullResolvent,one_div] using
    boundedResolvent_opNorm b z _ (spectrum_distance_pos b z hz) (spectrum_distance_le b z)

theorem fullResolvent_graph (b : Background T) (z : ℂ) (hz : z ∉ graphSpectrum b)
    (f : PivotSpace b) :
    weightedGraph b (fullResolvent b z hz f) (f+z • fullResolvent b z hz f) :=
  spectralResolvent_graph b z _ (spectrum_distance_pos b z hz) (spectrum_distance_le b z) f

theorem fullResolvent_domain (b : Background T) (z : ℂ) (hz : z ∉ graphSpectrum b)
    (f : PivotSpace b) : spectralDomain b (fullResolvent b z hz f) :=
  (spectral_domain_iff b _).1 ⟨_,fullResolvent_graph b z hz f⟩

theorem fullResolvent_recovers (b : Background T) (z : ℂ) (hz : z ∉ graphSpectrum b)
    (u g : PivotSpace b) (h : weightedGraph b u g) :
    fullResolvent b z hz (g-z • u) = u := by
  have h' : weightedGraph b u ((g-z • u)+z • u) := by simpa only [sub_add_cancel] using h
  apply shifted_resolvent_unique b z _ u (g-z • u)
    (fullResolvent_graph b z hz _) h'
  intro i hi
  exact hz ⟨i,hi⟩

/-- Both inverse laws on the actual operator graph, with no solvability
assumption on the forcing term. -/
theorem fullResolvent_bilateral (b : Background T) (z : ℂ) (hz : z ∉ graphSpectrum b)
    (u f : PivotSpace b) :
    weightedGraph b u (f+z • u) ↔ fullResolvent b z hz f = u := by
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using fullResolvent_recovers b z hz u (f+z • u) h
  · intro h
    simpa only [h] using fullResolvent_graph b z hz f

/-- The indexed eigenvalue set is exactly the obstruction to a bounded
two-sided inverse on the operator graph. -/
theorem graphSpectrum_iff_no_bounded_inverse (b : Background T) (z : ℂ) :
    z ∈ graphSpectrum b ↔ ¬ ∃ R : PivotSpace b →L[ℂ] PivotSpace b,
      ∀ u f : PivotSpace b, weightedGraph b u (f+z • u) ↔ R f = u := by
  constructor
  · rintro ⟨i,rfl⟩ ⟨R,hR⟩
    have h := (hR (graphBasis b i) 0).1 (by
      rw [zero_add]
      exact graphBasis_eigen b i)
    rw [map_zero,graphBasis_apply] at h
    exact basisVector_nonzero b i h.symm
  · intro h
    by_contra hn
    exact h ⟨fullResolvent b z hn,fullResolvent_bilateral b z hn⟩

theorem fullResolvent_expansion (b : Background T) (z : ℂ) (hz : z ∉ graphSpectrum b)
    (f : PivotSpace b) :
    HasSum (fun i : EigenIndex b => (coeff b f i/(eigenvalue b i-z)) • graphBasis b i)
      (fullResolvent b z hz f) :=
  shifted_resolvent_expansion b z _ f (fullResolvent_graph b z hz f)
    (fun i hi => hz ⟨i,hi⟩)

end Manuscript15.PeriodicGraphBoundedResolvent20261203
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.coeff_add
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.coeff_smul
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.spectralResolvent_norm_le
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.boundedResolvent_opNorm
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.fullResolvent_norm
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.fullResolvent_graph
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.fullResolvent_domain
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.fullResolvent_recovers
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.fullResolvent_bilateral
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.graphSpectrum_iff_no_bounded_inverse
#print axioms Manuscript15.PeriodicGraphBoundedResolvent20261203.fullResolvent_expansion
