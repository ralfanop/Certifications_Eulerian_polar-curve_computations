import Manuscript15.PeriodicGraphSpectralResolvent20261202
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphResolventExistence20261203
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicGraphBasisVectors20261202
open Manuscript15.PeriodicGraphHilbertBasis20261202
open Manuscript15.PeriodicGraphSpectralCoordinates20261202
open Manuscript15.PeriodicGraphSpectralDomain20261202
open Manuscript15.PeriodicGraphSpectralExpansion20261202
open Manuscript15.PeriodicGraphSpectralResolvent20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b

/-- A positive uniform separation is sufficient, and no existence of a shifted
graph solution is assumed. -/
theorem uniform_gap_ne_zero (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (i : EigenIndex b) : eigenvalue b i ≠ z := by
  intro h
  have hi := hg i
  rw [h, sub_self, norm_zero] at hi
  exact (not_le_of_gt hδ) hi

theorem quotient_norm_bound (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) (i : EigenIndex b) :
    ‖coeff b f i / (eigenvalue b i-z)‖ ≤ ‖coeff b f i‖ / δ := by
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hg i)

theorem quotient_memℓp (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) :
    Memℓp (fun i : EigenIndex b => coeff b f i / (eigenvalue b i-z)) 2 := by
  have hs := (memℓp_gen_iff (f := fun i : EigenIndex b => (graphBasis b).repr f i)
    (by norm_num : 0 < (2:ℝ≥0∞).toReal)).1 (lp.memℓp ((graphBasis b).repr f))
  have hs' : Summable (fun i : EigenIndex b => ‖coeff b f i‖ ^ (2:ℕ)) := by
    simpa only [coeff, ENNReal.toReal_ofNat, Real.rpow_two] using hs
  have hmajor : Summable (fun i : EigenIndex b => (‖coeff b f i‖ / δ)^2) := by
    have he : (fun i : EigenIndex b => (‖coeff b f i‖ / δ)^2) =
        (fun i : EigenIndex b => ‖coeff b f i‖^2 * (δ^2)⁻¹) := by
      funext i
      rw [div_pow, div_eq_mul_inv]
    rw [he]
    exact hs'.mul_right ((δ^2)⁻¹)
  have hsum : Summable (fun i : EigenIndex b =>
      ‖coeff b f i / (eigenvalue b i-z)‖ ^ (2:ℕ)) := by
    apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ hmajor
    intro i
    have h := quotient_norm_bound b z δ hδ hg f i
    have hnon := norm_nonneg (coeff b f i / (eigenvalue b i-z))
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg hnon (le_trans hnon h))]
  apply (memℓp_gen_iff (f := fun i : EigenIndex b => coeff b f i / (eigenvalue b i-z))
    (by norm_num : 0 < (2:ℝ≥0∞).toReal)).2
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum

def spectralResolvent (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) : PivotSpace b :=
  (graphBasis b).repr.symm
    (⟨_, quotient_memℓp b z δ hδ hg f⟩ : lp (fun _ : EigenIndex b => ℂ) 2)

theorem spectralResolvent_coeff (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) (i : EigenIndex b) :
    coeff b (spectralResolvent b z δ hδ hg f) i =
      coeff b f i / (eigenvalue b i-z) := by
  unfold coeff spectralResolvent
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem spectralResolvent_graph (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) :
    weightedGraph b (spectralResolvent b z δ hδ hg f)
      (f + z • spectralResolvent b z δ hδ hg f) := by
  let u := spectralResolvent b z δ hδ hg f
  change weightedGraph b u (f + z • u)
  apply (graph_coordinates_iff b u (f + z • u)).2
  intro i
  have hc : coeff b u i = coeff b f i / (eigenvalue b i-z) :=
    spectralResolvent_coeff b z δ hδ hg f i
  have hn : eigenvalue b i-z ≠ 0 :=
    sub_ne_zero.mpr (uniform_gap_ne_zero b z δ hδ hg i)
  have hmul : coeff b f i = (eigenvalue b i-z) * coeff b u i := by
    rw [hc, mul_comm, div_mul_cancel₀ _ hn]
  have he : coeff b (f+z • u) i = coeff b f i + z * coeff b u i := by
    unfold coeff
    rw [map_add, map_smul]
    rfl
  rw [he]
  linear_combination hmul

theorem shifted_graph_existsUnique (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) : ∃! u : PivotSpace b, weightedGraph b u (f+z • u) := by
  refine ⟨spectralResolvent b z δ hδ hg f, spectralResolvent_graph b z δ hδ hg f, ?_⟩
  intro v hv
  exact shifted_resolvent_unique b z v _ f hv
    (spectralResolvent_graph b z δ hδ hg f) (uniform_gap_ne_zero b z δ hδ hg)

theorem spectralResolvent_domain (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) : spectralDomain b (spectralResolvent b z δ hδ hg f) :=
  (spectral_domain_iff b _).1 ⟨_, spectralResolvent_graph b z δ hδ hg f⟩

theorem spectralResolvent_expansion (b : Background T) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖)
    (f : PivotSpace b) :
    HasSum (fun i : EigenIndex b => (coeff b f i/(eigenvalue b i-z)) • graphBasis b i)
      (spectralResolvent b z δ hδ hg f) :=
  shifted_resolvent_expansion b z _ f (spectralResolvent_graph b z δ hδ hg f)
    (uniform_gap_ne_zero b z δ hδ hg)

end Manuscript15.PeriodicGraphResolventExistence20261203
#print axioms Manuscript15.PeriodicGraphResolventExistence20261203.uniform_gap_ne_zero
#print axioms Manuscript15.PeriodicGraphResolventExistence20261203.quotient_norm_bound
#print axioms Manuscript15.PeriodicGraphResolventExistence20261203.quotient_memℓp
#print axioms Manuscript15.PeriodicGraphResolventExistence20261203.spectralResolvent_coeff
#print axioms Manuscript15.PeriodicGraphResolventExistence20261203.spectralResolvent_graph
#print axioms Manuscript15.PeriodicGraphResolventExistence20261203.shifted_graph_existsUnique
#print axioms Manuscript15.PeriodicGraphResolventExistence20261203.spectralResolvent_domain
#print axioms Manuscript15.PeriodicGraphResolventExistence20261203.spectralResolvent_expansion
