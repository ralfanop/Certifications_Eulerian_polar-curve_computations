import M15_V590M_UnweightedResolvent
import M15_V590M_WeightedEmbedding

noncomputable section
set_option maxHeartbeats 900000
open Set Complex Filter Topology MeasureTheory
open scoped ENNReal
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm M15.ClosedForm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B p ε : ℝ}
variable {d : CentralData k n c a b B (Metric.ball (p:ℂ) ε)}
variable (e : d.GrowthRegion)

theorem compactSupport_interval {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    ∃ T : ℝ, 0 ≤ T ∧ Function.support f ⊆ Ioo (-T) T := by
  obtain ⟨u,hu⟩ := hf.bddAbove
  obtain ⟨l,hl⟩ := hf.bddBelow
  let T := |l|+|u|+1
  refine ⟨T,by dsimp [T]; positivity,?_⟩
  intro x hx
  have hxs : x ∈ tsupport f := subset_closure hx
  have h1 := hu hxs
  have h2 := hl hxs
  exact ⟨by dsimp [T]; linarith [neg_abs_le l,abs_nonneg u],by dsimp [T]; linarith [le_abs_self u,abs_nonneg l]⟩

namespace GrowthRegion

def compressedPhysical {z : ℂ} (hz : z.im ≠ 0) :
    WeightedL2 e.exponent →L[ℂ] WeightedL2 (-e.exponent) :=
  (physicalOutput e.exponent_pos.le).comp ((d.physicalResolvent hz).comp (physicalInput e.exponent_pos.le))

theorem agree_compact_source (hc : c.im=0) (hy0 : 0 ≤ d.y) (hyT : d.y < bridgeUpper k n)
    {q : ℂ} (hq : q ∈ e.U) (hqi : q ∈ ComplexWave.upperHalf) (hqr : 0 ≤ q.re) (hz : (q^2).im ≠ 0) (hn : d.W q ≠ 0)
    (f : WeightedL2 e.exponent) {g : ℝ → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g)
    (hfg : (fun x => f x)=ᵐ[weightMeasure e.exponent] g) :
    e.weightedResolvent q f = e.compressedPhysical hz f := by
  have hqD := e.subD hq
  obtain ⟨T,hT,hsupp⟩ := compactSupport_interval hgs
  obtain ⟨A,hA,hdec⟩ := right_left_decay d hy0 hyT hqD hqi hqr
  have hs : 0 < q.im := hqi
  obtain ⟨hu,hdu⟩ := d.response_memLp hqD hg hT hs hA hsupp hdec hn
  have hgLp : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgs
  obtain ⟨u,huAE,huEq⟩ := d.response_closed_graph hqD hn hg hgLp hu hdu
  have hinput : physicalInput e.exponent_pos.le f = hgLp.toLp g := by
    apply Lp.ext
    filter_upwards [physicalInput_ae e.exponent_pos.le f,(ae_weightMeasure e.exponent).mp hfg,hgLp.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hphys : d.physicalResolvent hz (physicalInput e.exponent_pos.le f) = u.val := by
    rw [hinput,← huEq,d.actualResolvent_left hc hz]
  apply Lp.ext
  have heq : (fun x => e.compressedPhysical hz f x) =ᵐ[weightMeasure (-e.exponent)] d.response q (-T) T g := by
    change (fun x => physicalOutput e.exponent_pos.le (d.physicalResolvent hz (physicalInput e.exponent_pos.le f)) x) =ᵐ[_] _
    rw [hphys]
    exact (physicalOutput_ae _ u.val).trans ((ae_weightMeasure _).mpr huAE)
  filter_upwards [e.weightedResolvent_ae hq f,heq] with x hx hy
  rw [hx,hy,d.response_full_integral hqD hg hT hsupp]
  apply integral_congr_ae
  filter_upwards [(ae_weightMeasure e.exponent).mp hfg] with y hy
  rw [hy]

theorem agree_full_Hilbert (hc : c.im=0) (hy0 : 0 ≤ d.y) (hyT : d.y < bridgeUpper k n)
    {q : ℂ} (hq : q ∈ e.U) (hqi : q ∈ ComplexWave.upperHalf) (hqr : 0 ≤ q.re) (hz : (q^2).im ≠ 0) (hn : d.W q ≠ 0) :
    e.weightedResolvent q = e.compressedPhysical hz := by
  let S := {f : WeightedL2 e.exponent | ∃ g : ℝ → ℂ, Continuous g ∧ HasCompactSupport g ∧
    (fun x => f x)=ᵐ[weightMeasure e.exponent] g}
  have hS : Dense S := dense_compact_representatives _
  have hclosed : IsClosed {f : WeightedL2 e.exponent | e.weightedResolvent q f = e.compressedPhysical hz f} :=
    isClosed_eq (e.weightedResolvent q).continuous (e.compressedPhysical hz).continuous
  have hsub : S ⊆ {f : WeightedL2 e.exponent | e.weightedResolvent q f = e.compressedPhysical hz f} := by
    rintro f ⟨g,hg,hgs,hfg⟩
    exact e.agree_compact_source hc hy0 hyT hq hqi hqr hz hn f hg hgs hfg
  have h := closure_minimal hsub hclosed
  rw [hS.closure_eq] at h
  apply ContinuousLinearMap.ext
  intro f
  exact h (mem_univ f)

end GrowthRegion
end M15.Normalized.ComplexGeometry.CentralData
