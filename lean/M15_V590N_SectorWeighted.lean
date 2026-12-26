import M15_V590N_SectorGluing

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
open M15.CentralODE M15.SpatialContinuation

namespace CentralData
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

def growthL (M : ℝ) : ℝ := 1+d.generator.C*(1+4*‖c‖)+M^2

theorem growthL_pos (M : ℝ) : 1 ≤ d.growthL M := by
  unfold growthL
  nlinarith [mul_nonneg d.generator.C_pos.le (show 0 ≤ 1+4*‖c‖ by positivity),sq_nonneg M]

theorem growth_fixed {q : ℂ} (hq : q ∈ D) {M : ℝ} (hM : ‖q‖ < M) :
    ∃ e : d.GrowthRegion, q ∈ e.U ∧ e.L = d.growthL M := by
  have hs : AnalyticOnNhd ℂ (fun p => d.stateProper p 0) D :=
    d.right_spectral (globalStrip_real d.Bpos (d.generator.U 0))
  have hc := (hs q hq).continuousAt
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp d.band.openD q hq
  obtain ⟨δ,hδ,hcl⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let r := min (min ε δ) ((M-‖q‖)/2)
  have hr : 0 < r := lt_min (lt_min hε hδ) (by linarith)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  let L := d.growthL M
  let A := ‖d.stateProper q 0‖+1
  refine ⟨⟨ball q r,isOpen_ball,(ball_subset_ball hrε).trans hball,L,d.growthL_pos M,A,by dsimp [A]; positivity,?_⟩,
    mem_ball_self hr,rfl⟩
  intro p hp x
  have hpD := hball (ball_subset_ball hrε hp)
  have hdist : ‖p-q‖ < r := by simpa [mem_ball,dist_eq_norm] using hp
  have hnorm : ‖p‖ ≤ M := by
    linarith [norm_sub_norm_le p q,hdist,min_le_right (min ε δ) ((M-‖q‖)/2)]
  have hstart : ‖d.stateProper p 0‖ ≤ A := by
    have hh := hcl (show dist p q < δ from (mem_ball.mp hp).trans_le hrδ)
    rw [dist_eq_norm] at hh
    dsimp [A]
    linarith [norm_sub_norm_le (d.stateProper p 0) (d.stateProper q 0)]
  have hb (t : ℝ) : ‖d.coeff p t‖ ≤ L := by
    unfold coeff
    calc
      _ ≤ ‖Parametric.physicalPotential d.generator.scatteringProfile 1 c t‖+‖p^2‖ := norm_sub_le _ _
      _ ≤ d.generator.C*(1+4*‖c‖)+M^2 := by
        rw [norm_pow]
        exact add_le_add (d.potential_bound_complex t) (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      _ ≤ L := by dsimp [L,growthL]; linarith
  have hh (t : ℝ) : ‖d.rightProper p t‖ ≤ A*Real.exp (L*|t|) :=
    (norm_fst_le (d.stateProper p t)).trans ((d.stateProper_growth hpD (d.growthL_pos M) hb t).trans
      (mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le))
  exact ⟨hh x,by rw [d.leftProper_reflect,← abs_neg x]; exact hh (-x)⟩

end CentralData

namespace ShiftGeometry
variable {k : ℝ} {n : ℕ} {B y : ℝ} (g : ShiftGeometry k n B y) (c : ℂ)

def spectralRegion (M : ℝ) : Set ℂ := rotatedHalf k n y ∩ ball 0 M

theorem spectralRegion_open (M : ℝ) : IsOpen (spectralRegion (k:=k) (n:=n) (y:=y) M) :=
  (rotatedHalf_open k n y).inter isOpen_ball

def exponent (M : ℝ) : ℝ := 2+(scaledGenerator k g.hk.le n).C*(1+4*‖c‖)+M^2

theorem exponent_pos (M : ℝ) : 0 < g.exponent c M := by
  unfold exponent
  nlinarith [mul_nonneg (scaledGenerator k g.hk.le n).C_pos.le
    (show 0 ≤ 1+4*‖c‖ by positivity),sq_nonneg M]

theorem exponent_eq {p : ℂ} (d : ShiftChart k n c B y p) {M : ℝ}
    (e : d.data.GrowthRegion) (he : e.L=d.data.growthL M) : e.exponent = g.exponent c M := by
  unfold CentralData.GrowthRegion.exponent
  rw [he]
  unfold CentralData.growthL exponent CentralData.generator
  ring

def localGrowth (M : ℝ) (q : ℂ) (hq : q ∈ spectralRegion (k:=k) (n:=n) (y:=y) M) :
    (g.chart c q hq.1).data.GrowthRegion :=
  Classical.choose ((g.chart c q hq.1).data.growth_fixed
    (mem_ball_self (g.chart c q hq.1).rpos) (by simpa [mem_ball,dist_eq_norm] using hq.2))

theorem localGrowth_spec (M : ℝ) (q : ℂ) (hq : q ∈ spectralRegion (k:=k) (n:=n) (y:=y) M) :
    q ∈ (g.localGrowth c M q hq).U ∧ (g.localGrowth c M q hq).L=(g.chart c q hq.1).data.growthL M :=
  Classical.choose_spec ((g.chart c q hq.1).data.growth_fixed
    (mem_ball_self (g.chart c q hq.1).rpos) (by simpa [mem_ball,dist_eq_norm] using hq.2))

-- Transport along the exact equality of weight exponents rather than
-- replacing the weighted Lebesgue spaces by abstract Banach spaces.
def localOperator {p : ℂ} (M : ℝ) (d : ShiftChart k n c B y p) (e : d.data.GrowthRegion)
    (he : e.L=d.data.growthL M) (q : ℂ) :
    WeightedL2 (g.exponent c M) →L[ℂ] WeightedL2 (-g.exponent c M) :=
  (g.exponent_eq c d e he ▸ e.weightedResolvent q)

def weighted (M : ℝ) (q : ℂ) : WeightedL2 (g.exponent c M) →L[ℂ] WeightedL2 (-g.exponent c M) := by
  classical
  exact if h : q ∈ spectralRegion (k:=k) (n:=n) (y:=y) M then
    g.localOperator c M (g.chart c q h.1) (g.localGrowth c M q h) (g.localGrowth_spec c M q h).2 q
  else 0

theorem localOperator_ae {p : ℂ} (M : ℝ) (d : ShiftChart k n c B y p) (e : d.data.GrowthRegion)
    (he : e.L=d.data.growthL M) {q : ℂ} (hq : q ∈ e.U) (hqr : q ∈ rotatedHalf k n y)
    (f : WeightedL2 (g.exponent c M)) :
    (fun x => g.localOperator c M d e he q f x) =ᵐ[weightMeasure (-g.exponent c M)]
      fun x => ∫ z, g.green c x z q * f z := by
  have h : e.exponent = g.exponent c M := g.exponent_eq c d e he
  have hGreen : ∀ x z : ℝ, d.data.green x z q = g.green c x z q :=
    fun x z => (g.green_chart c d hqr (e.subD hq) x z).symm
  have hh : ∀ s : ℝ, ∀ H : e.exponent=s, ∀ f : WeightedL2 s,
      (fun x => (H ▸ e.weightedResolvent q : WeightedL2 s →L[ℂ] WeightedL2 (-s)) f x) =ᵐ[weightMeasure (-s)]
        fun x => ∫ z, g.green c x z q*f z := by
    intro s H
    subst s
    intro f
    exact (e.weightedResolvent_ae hq f).trans (ae_of_all _ fun x => by simp only [hGreen])
  exact hh _ h f

theorem weighted_ae (M : ℝ) {q : ℂ} (hq : q ∈ spectralRegion (k:=k) (n:=n) (y:=y) M)
    (f : WeightedL2 (g.exponent c M)) :
    (fun x => g.weighted c M q f x) =ᵐ[weightMeasure (-g.exponent c M)]
      fun x => ∫ z, g.green c x z q*f z := by
  rw [weighted,dif_pos hq]
  exact g.localOperator_ae c M _ _ _ (g.localGrowth_spec c M q hq).1 hq.1 f

theorem weighted_chart {p : ℂ} (M : ℝ) (d : ShiftChart k n c B y p) (e : d.data.GrowthRegion)
    (he : e.L=d.data.growthL M) {q : ℂ} (hq : q ∈ e.U)
    (hqr : q ∈ spectralRegion (k:=k) (n:=n) (y:=y) M) :
    g.weighted c M q = g.localOperator c M d e he q := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (g.weighted_ae c M hqr f).trans (g.localOperator_ae c M d e he hq hqr.1 f).symm

theorem weighted_meromorphic (M : ℝ) :
    MeromorphicOn (g.weighted c M) (spectralRegion (k:=k) (n:=n) (y:=y) M) := by
  intro q hq
  let d := g.chart c q hq.1
  let e := g.localGrowth c M q hq
  have hs := g.localGrowth_spec c M q hq
  have hh : MeromorphicAt (g.localOperator c M d e hs.2) q := by
    have he := g.exponent_eq c d e hs.2
    have haux : ∀ s : ℝ, ∀ H : e.exponent=s,
        MeromorphicAt (fun w => (H ▸ e.weightedResolvent w : WeightedL2 s →L[ℂ] WeightedL2 (-s))) q := by
      intro s H
      subst s
      exact e.weightedResolvent_meromorphic q hs.1
    exact haux _ he
  apply hh.congr
  filter_upwards [nhdsWithin_le_nhds ((spectralRegion_open (k:=k) (n:=n) (y:=y) M).mem_nhds hq),
    nhdsWithin_le_nhds (e.openU.mem_nhds hs.1)] with w hw hwe
  exact (g.weighted_chart c M d e hs.2 hwe hw).symm

end ShiftGeometry
end M15.Normalized.ComplexGeometry
