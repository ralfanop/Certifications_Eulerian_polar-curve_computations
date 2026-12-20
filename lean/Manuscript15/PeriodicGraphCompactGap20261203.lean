import Manuscript15.PeriodicGraphSpectralResolvent20261202
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 8000000
namespace Manuscript15.PeriodicGraphCompactGap20261203
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicGraphEigenspace20261202
open Manuscript15.PeriodicGraphBasisVectors20261202
open Manuscript15.PeriodicGraphHilbertBasis20261202
open Manuscript15.PeriodicGraphSpectralCoordinates20261202
open Manuscript15.PeriodicGraphSpectralDomain20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b

def graphSpectrum (b : Background T) : Set ℂ := Set.range (eigenvalue b)

theorem graphSpectrum_iff_eigenspace (b : Background T) (z : ℂ) :
    z ∈ graphSpectrum b ↔ graphEigenspace b z ≠ ⊥ := by
  constructor
  · rintro ⟨i,rfl⟩ h
    have hm : basisVector b i ∈ graphEigenspace b (eigenvalue b i) :=
      basisVector_eigen b i
    rw [h,Submodule.mem_bot] at hm
    exact basisVector_nonzero b i hm
  · intro h
    by_contra hn
    obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hg : weightedGraph b u (z • u) := hu
    have hcoeff : ∀ i : EigenIndex b, coeff b u i = 0 := by
      intro i
      have he := (graph_coordinates_iff b u (z • u)).1 hg i
      have hc : coeff b (z • u) i = z * coeff b u i := by
        unfold coeff
        rw [map_smul]
        rfl
      rw [hc] at he
      have hm : (eigenvalue b i-z)*coeff b u i = 0 := by
        rw [sub_mul,← he,sub_self]
      exact (mul_eq_zero.mp hm).resolve_left
        (sub_ne_zero.mpr (fun hi => hn ⟨i,hi⟩))
    apply hne
    apply (graphBasis b).repr.injective
    ext i
    change coeff b u i = ((graphBasis b).repr 0) i
    rw [hcoeff,map_zero]
    rfl

#print axioms Manuscript15.PeriodicGraphCompactGap20261203.graphSpectrum_iff_eigenspace

theorem reciprocal_mem_spectrum (b : Background T) (i : EigenIndex b) :
    (eigenvalue b i)⁻¹ ∈ spectrum ℂ (weightedInverse b) := by
  have hn := eigenvalue_ne_zero b i
  apply ((weighted_inverse_compact b).hasEigenvalue_iff_mem_spectrum (inv_ne_zero hn)).1
  rw [hasEigenvalue_iff,← graph_eigenspace_reciprocal b _ hn]
  exact (graphSpectrum_iff_eigenspace b _).1 ⟨i,rfl⟩

#print axioms Manuscript15.PeriodicGraphCompactGap20261203.reciprocal_mem_spectrum

theorem reciprocal_notMem_spectrum (b : Background T) (z : ℂ)
    (hz : z ≠ 0) (h : z ∉ graphSpectrum b) :
    z⁻¹ ∉ spectrum ℂ (weightedInverse b) := by
  intro hm
  have he := ((weighted_inverse_compact b).hasEigenvalue_iff_mem_spectrum (inv_ne_zero hz)).2 hm
  rw [hasEigenvalue_iff,← graph_eigenspace_reciprocal b z hz] at he
  exact h ((graphSpectrum_iff_eigenspace b z).2 he)

#print axioms Manuscript15.PeriodicGraphCompactGap20261203.reciprocal_notMem_spectrum

theorem reciprocal_norm_le (b : Background T) (i : EigenIndex b) :
    ‖(eigenvalue b i)⁻¹‖ ≤ ‖weightedInverse b‖ := by
  have h := (weightedInverse b).le_opNorm (graphBasis b i)
  rw [inverse_on_basis,norm_smul,graphBasis_apply,basisVector_norm,mul_one,mul_one] at h
  exact h

#print axioms Manuscript15.PeriodicGraphCompactGap20261203.reciprocal_norm_le

private theorem scalar_gap_zero (a C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (h : a⁻¹ ≤ C) : 1/(C+1) ≤ a := by
  have hm : 1 ≤ C*a := (div_le_iff₀ ha).1 (by simpa only [one_div] using h)
  apply (div_le_iff₀ (show 0 < C+1 by linarith)).2
  linarith only [hm, ha, show (C+1)*a = C*a+a by ring]

private theorem inverse_gap_of_closed {S : Set ℂ} (hS : IsClosed S)
    {z : ℂ} (hz : z ≠ 0) (h : z⁻¹ ∉ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, w⁻¹ ∈ S → δ ≤ ‖w-z‖ := by
  have hnh : Sᶜ ∈ nhds z⁻¹ := hS.isOpen_compl.mem_nhds h
  have hc : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_inv₀ hz
  have hp : (fun w : ℂ => w⁻¹) ⁻¹' Sᶜ ∈ nhds z := hc hnh
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨δ,hδ,?_⟩
  intro w hw
  apply le_of_not_gt
  intro hlt
  have hm : w ∈ Metric.ball z δ := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hlt
  exact (hball hm) hw

set_option maxHeartbeats 1000000 in
/-- Compactness excludes all nonzero spectral points of the inverse other than
eigenvalues. Closedness of its bounded-operator spectrum then gives a
neighborhood of each reciprocal regular parameter. -/
theorem compact_uniform_gap (b : Background T) (z : ℂ)
    (hz : z ∉ graphSpectrum b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : EigenIndex b, δ ≤ ‖eigenvalue b i-z‖ := by
  by_cases h0 : z=0
  · subst z
    refine ⟨1/(‖weightedInverse b‖+1), div_pos zero_lt_one
      (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one), ?_⟩
    intro i
    rw [sub_zero]
    have hn : 0 < ‖eigenvalue b i‖ := norm_pos_iff.mpr (eigenvalue_ne_zero b i)
    have h : ‖eigenvalue b i‖⁻¹ ≤ ‖weightedInverse b‖ := by
      rw [← norm_inv]
      exact reciprocal_norm_le b i
    exact scalar_gap_zero _ _ hn (norm_nonneg _) h
  · obtain ⟨δ,hδ,hsep⟩ := inverse_gap_of_closed
      (spectrum.isClosed (𝕜 := ℂ) (weightedInverse b)) h0
      (reciprocal_notMem_spectrum b z h0 hz)
    exact ⟨δ,hδ,fun i => hsep (eigenvalue b i) (reciprocal_mem_spectrum b i)⟩

#print axioms Manuscript15.PeriodicGraphCompactGap20261203.compact_uniform_gap

theorem graphSpectrum_nonempty (b : Background T) : (graphSpectrum b).Nonempty := by
  letI := eigenIndex_infinite b
  obtain ⟨i⟩ := (inferInstance : Nonempty (EigenIndex b))
  exact ⟨eigenvalue b i,⟨i,rfl⟩⟩

#print axioms Manuscript15.PeriodicGraphCompactGap20261203.graphSpectrum_nonempty

theorem spectrum_distance_pos (b : Background T) (z : ℂ)
    (hz : z ∉ graphSpectrum b) : 0 < Metric.infDist z (graphSpectrum b) := by
  obtain ⟨δ,hδ,hgap⟩ := compact_uniform_gap b z hz
  apply hδ.trans_le
  apply (Metric.le_infDist (graphSpectrum_nonempty b)).2
  rintro _ ⟨i,rfl⟩
  rw [dist_comm,dist_eq_norm]
  exact hgap i

#print axioms Manuscript15.PeriodicGraphCompactGap20261203.spectrum_distance_pos

theorem spectrum_distance_le (b : Background T) (z : ℂ) (i : EigenIndex b) :
    Metric.infDist z (graphSpectrum b) ≤ ‖eigenvalue b i-z‖ := by
  have h := Metric.infDist_le_dist_of_mem (x := z) (show eigenvalue b i ∈ graphSpectrum b from ⟨i,rfl⟩)
  simpa only [dist_comm z (eigenvalue b i),dist_eq_norm] using h

#print axioms Manuscript15.PeriodicGraphCompactGap20261203.spectrum_distance_le

end Manuscript15.PeriodicGraphCompactGap20261203
