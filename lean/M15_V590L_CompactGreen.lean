import M15_V590L_CompactAnalytic
import M15_V590L_KernelOperator

noncomputable section
set_option maxHeartbeats 900000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.CentralODE
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

theorem compact_proper_bound {T : ℝ} (hT : 0 ≤ T) {q : ℂ} (hq : q ∈ D) :
    ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ball q (3*r) ⊆ D ∧
      ∀ p ∈ ball q (3*r), ∀ x ∈ Icc (-T) T,
        ‖d.rightProper p x‖ ≤ A ∧ ‖d.leftProper p x‖ ≤ A := by
  let s : Set ℂ := {d.seed, (d.generator.U (-T):ℂ), (d.generator.U T:ℂ)}
  let K := convexHull ℝ s
  have hfin : s.Finite := (finite_singleton _).insert _ |>.insert _
  have hK : IsCompact K := hfin.isCompact_convexHull
  have hcv := convex_convexHull ℝ s
  have hsub : K ⊆ globalStrip B := convexHull_min (by
    intro z hz
    simp only [s,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact d.seed_global
    · exact globalStrip_real d.Bpos _
    · exact globalStrip_real d.Bpos _) (globalStrip_convex B)
  have hseed : d.seed ∈ K := subset_convexHull ℝ s (by simp [s])
  have hU (x : ℝ) (hx : x ∈ Icc (-T) T) : (d.generator.U x:ℂ) ∈ K := by
    have h₁ : (d.generator.U (-T):ℂ) ∈ K := subset_convexHull ℝ s (by simp [s])
    have h₂ : (d.generator.U T:ℂ) ∈ K := subset_convexHull ℝ s (by simp [s])
    apply hcv.segment_subset h₁ h₂
    have he := image_segment ℝ Complex.ofRealCLM.toLinearMap.toAffineMap (d.generator.U (-T)) (d.generator.U T)
    change ((fun x : ℝ => (x:ℂ)) '' segment ℝ (d.generator.U (-T)) (d.generator.U T)) =
      segment ℝ (d.generator.U (-T):ℂ) (d.generator.U T:ℂ) at he
    rw [← he,segment_eq_Icc (d.generator.U_strictMono.monotone (by linarith))]
    exact ⟨d.generator.U x,⟨d.generator.U_strictMono.monotone hx.1,d.generator.U_strictMono.monotone hx.2⟩,rfl⟩
  obtain ⟨ε,hε,hεs⟩ := Metric.isOpen_iff.mp d.band.openD q hq
  let r := ε/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hL : closedBall q (3*r) ⊆ D := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hεs
  obtain ⟨M,V,N,hM,hV,hN,_,hbound⟩ := d.system.compact_iter_bounds hK (isCompact_closedBall q (3*r))
    hcv hseed hsub hL
  let A := ∑' m : ℕ, V*N^m/(m.factorial:ℝ)
  have hsum : Summable (fun m : ℕ => V*N^m/(m.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial N).mul_left V
  have hA : 0 ≤ A := tsum_nonneg (fun _ => by positivity)
  have hright (p : ℂ) (hp : p ∈ ball q (3*r)) (x : ℝ) (hx : x ∈ Icc (-T) T) :
      ‖d.right p (d.generator.U x)‖ ≤ A := by
    have hp' := ball_subset_closedBall hp
    have hz := hU x hx
    have hs := d.system.solution_summable (hL hp') (hsub hz)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun m => hbound m p hp' _ hz) hsum)
  refine ⟨r,A,hr,hA,ball_subset_closedBall.trans hL,?_⟩
  intro p hp x hx
  constructor
  · exact ((norm_prod_le_iff.mp (hright p hp x hx)).1)
  · rw [d.leftProper_reflect]
    have hx' : -x ∈ Icc (-T) T := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    exact (norm_prod_le_iff.mp (hright p hp (-x) hx')).1

abbrev CompactInterval (T : ℝ) := Icc (-T) T

def compactNumerator (T : ℝ) (q : ℂ) : C(CompactInterval T × CompactInterval T,ℂ) := by
  classical
  exact if hq : q ∈ D then
    ⟨fun p => d.numerator p.1.val p.2.val q, by
      have hl := (d.leftProper_solves hq).1.continuous
      have hr := (d.rightProper_solves hq).1.continuous
      have h₁ := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : CompactInterval T × CompactInterval T → CompactInterval T))
      have h₂ := continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : CompactInterval T × CompactInterval T → CompactInterval T))
      exact ((hl.comp (h₁.min h₂)).mul (hr.comp (h₁.max h₂))).neg⟩
    else 0

theorem compactNumerator_apply {T : ℝ} {q : ℂ} (hq : q ∈ D) (p : CompactInterval T × CompactInterval T) :
    d.compactNumerator T q p = d.numerator p.1.val p.2.val q := by
  simp [compactNumerator,hq]

theorem compactNumerator_analytic {T : ℝ} (hT : 0 ≤ T) :
    AnalyticOnNhd ℂ (d.compactNumerator T) D := by
  intro q hq
  obtain ⟨r,A,hr,hA,hsub,hb⟩ := d.compact_proper_bound hT hq
  apply compactMap_analytic hr (show 0 ≤ A*A by positivity)
  · intro p z hz
    have h := d.numerator_analytic p.1.val p.2.val z (hsub hz)
    apply h.congr
    filter_upwards [d.band.openD.mem_nhds (hsub hz)] with w hw
    rw [d.compactNumerator_apply hw]
  · intro z hz p
    rw [d.compactNumerator_apply (hsub hz),numerator,norm_neg,norm_mul]
    have hmin : min p.1.val p.2.val ∈ Icc (-T) T :=
      ⟨le_min p.1.property.1 p.2.property.1,(min_le_left _ _).trans p.1.property.2⟩
    have hmax : max p.1.val p.2.val ∈ Icc (-T) T :=
      ⟨p.1.property.1.trans (le_max_left _ _),max_le p.1.property.2 p.2.property.2⟩
    exact mul_le_mul (hb z hz _ hmin).2 (hb z hz _ hmax).1 (norm_nonneg _) hA

def compactGreen (T : ℝ) (q : ℂ) : C(CompactInterval T × CompactInterval T,ℂ) :=
  (d.W q)⁻¹ • d.compactNumerator T q

theorem compactGreen_apply {T : ℝ} {q : ℂ} (hq : q ∈ D) (p : CompactInterval T × CompactInterval T) :
    d.compactGreen T q p = d.green p.1.val p.2.val q := by
  simp [compactGreen,green,d.compactNumerator_apply hq,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem compactGreen_meromorphic {T : ℝ} (hT : 0 ≤ T) :
    MeromorphicOn (d.compactGreen T) D :=
  d.W_analytic.meromorphicOn.inv.smul (d.compactNumerator_analytic hT).meromorphicOn

def intervalMeasure (T : ℝ) : Measure (CompactInterval T) :=
  Measure.comap Subtype.val volume

instance intervalMeasure_finite (T : ℝ) : IsFiniteMeasure (intervalMeasure T) where
  measure_univ_lt_top := by
    rw [intervalMeasure,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Set.image_univ,Subtype.range_coe,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

def cutoffResolvent (T : ℝ) (q : ℂ) : C(CompactInterval T,ℂ) →L[ℂ] C(CompactInterval T,ℂ) :=
  (d.W q)⁻¹ • kernelOperatorCLM (intervalMeasure T) (d.compactNumerator T q)

theorem cutoffResolvent_analytic_numerator {T : ℝ} (hT : 0 ≤ T) :
    AnalyticOnNhd ℂ (fun q => kernelOperatorCLM (intervalMeasure T) (d.compactNumerator T q)) D :=
  kernelOperator_analytic (intervalMeasure T) (d.compactNumerator T) (d.compactNumerator_analytic hT)


theorem cutoffResolvent_meromorphic {T : ℝ} (hT : 0 ≤ T) :
    MeromorphicOn (d.cutoffResolvent T) D :=
  d.W_analytic.meromorphicOn.inv.smul (d.cutoffResolvent_analytic_numerator hT).meromorphicOn

theorem cutoffResolvent_apply {T : ℝ} {q : ℂ} (hq : q ∈ D)
    (f : C(CompactInterval T,ℂ)) (x : CompactInterval T) :
    d.cutoffResolvent T q f x = ∫ y, d.green x.val y.val q*f y ∂intervalMeasure T := by
  simp only [cutoffResolvent,ContinuousLinearMap.smul_apply,ContinuousMap.smul_apply,kernelOperatorCLM_apply,
    smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [d.compactNumerator_apply hq]
  unfold green
  ring

end M15.Normalized.ComplexGeometry.CentralData
