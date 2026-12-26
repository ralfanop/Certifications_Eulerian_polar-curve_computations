import M15_V590K_ComplexDistance
import M15_V590K_BandProjection
import M15_V590K_TailTranslation
import M15_V590K_HolomorphicSeries

/-! A single complex spatial band, on the exact positive Eulerian end,
supports the whole holomorphic Volterra solution rather than a collection
of unrelated solutions on individual horizontal lines. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.HolomorphicVolterra M15.GeneralContour

structure BandData (k : ℝ) (n : ℕ) (c q : ℂ) (a b : ℝ) where
  hk : 0 < k
  hn : 0 < n
  hq : q ≠ 0
  R : ℝ
  Rpos : 0 < R
  B : ℝ
  Bpos : 0 < B
  alo : -B < a
  bhi : b < B
  C : ℝ
  Cnonneg : 0 ≤ C
  reg : ∀ z ∈ stripEnd R B, z ∈ regular k n ∧ z ∈ outer k n
  mass : ∀ z ∈ stripEnd R B, ‖P k n c z*Jplus k n z‖ ≤ C/z.re^6
  proj : ∀ x ≥ R, ∀ y ∈ Icc a b, 0 ≤ (q*Jplus k n (shifted y x)).im
  small : (∫ t in Ioi (0:ℝ), decayMajor R (C/‖q‖) t) < 1

theorem bandData_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {q : ℂ} {a b : ℝ} (hab : a < b)
    (hq : ∀ y ∈ Icc a b, 0 < (q*phase k n y).im) :
    Nonempty (BandData k n c q a b) := by
  let B := max |a| |b|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : -B < a := by
    have h := le_max_left |a| |b|
    dsimp [B]; linarith [neg_abs_le a]
  have hb : b < B := by
    have h := le_max_right |a| |b|
    dsimp [B]; linarith [le_abs_self b]
  have hq0 : q ≠ 0 := by
    intro he; have h := hq a ⟨le_rfl,hab.le⟩; simp [he] at h
  obtain ⟨R,C,hR,hC,hm⟩ := strip_weighted_tail hk hn B c
  obtain ⟨S,hS,hproj⟩ := uniform_projected_band hk hn hB.le ha.le hb.le hab.le hq
  obtain ⟨T,hT,hsmall⟩ := decayMajor_small (C:=C/‖q‖) (by positivity)
  let A := max (max R S) T
  have hAR : R ≤ A := (le_max_left R S).trans (le_max_left _ _)
  have hAS : S ≤ A := (le_max_right R S).trans (le_max_left _ _)
  refine ⟨⟨hk,hn,hq0,A,hR.trans_le hAR,B,hB,ha,hb,C,hC,?_,?_,?_,?_⟩⟩
  · intro z hz
    have hh := hm z (hAR.trans hz.1) hz.2
    exact ⟨hh.1,hh.2.1⟩
  · intro z hz
    exact (hm z (hAR.trans hz.1) hz.2).2.2
  · intro x hx y hy
    exact hproj x (hAS.trans hx) y hy
  · exact hsmall A (le_max_right _ _)

namespace BandData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {a b : ℝ} (d : BandData k n c q a b)

def domain : Set ℂ := halfStrip d.R a b

theorem domain_wide {z : ℂ} (hz : z ∈ d.domain) : z ∈ halfStrip d.R (-d.B) d.B :=
  ⟨hz.1,d.alo.trans hz.2.1,hz.2.2.trans d.bhi⟩

theorem domain_regular {z : ℂ} (hz : z ∈ d.domain) : z ∈ regular k n ∧ z ∈ outer k n :=
  d.reg z (halfStrip_subset (d.domain_wide hz))

theorem domain_shift {z : ℂ} (hz : z ∈ d.domain) {t : ℝ} (ht : 0 ≤ t) :
    z+(t:ℂ) ∈ d.domain := halfStrip_shift hz ht

def coord : ℂ → ℂ := complexDistance k d.hk.le n d.R

theorem coord_analytic : AnalyticOnNhd ℂ d.coord d.domain :=
  fun z hz => complexDistance_analytic d.hk.le d.Bpos (fun w hw => (d.reg w hw).2) z (d.domain_wide hz)

theorem coord_exact {x y : ℝ} (hx : d.R < x) (hy : a < y) (hy' : y < b) :
    d.coord (shifted y x) = continuedDistance k d.hk.le n x y :=
  complexDistance_vertical d.hk.le d.Rpos d.Bpos (fun w hw => (d.reg w hw).2) hx
    (abs_lt.mpr ⟨d.alo.trans hy,hy'.trans d.bhi⟩)

theorem coord_increment {z : ℂ} (hz : z ∈ d.domain) {t : ℝ} (ht : 0 ≤ t) :
    d.coord (z+(t:ℂ))-d.coord z = ∫ v in (0:ℝ)..t, Jplus k n (z+(v:ℂ)) :=
  complexDistance_horizontal d.hk.le d.Bpos (fun w hw => (d.reg w hw).2) (d.domain_wide hz) ht

theorem projected {z : ℂ} (hz : z ∈ d.domain) :
    0 ≤ (q*Jplus k n z).im := by
  have he : shifted z.im z.re = z := by
    unfold shifted
    exact Complex.re_add_im z
  rw [← he]
  exact d.proj z.re hz.1.le z.im ⟨hz.2.1.le,hz.2.2.le⟩

theorem projected_increment {z : ℂ} (hz : z ∈ d.domain) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (q*(d.coord (z+(t:ℂ))-d.coord z)).im := by
  rw [d.coord_increment hz ht,← intervalIntegral.integral_const_mul]
  change 0 ≤ Complex.imCLM (∫ v in (0:ℝ)..t, q*Jplus k n (z+(v:ℂ)))
  have hc : ContinuousOn (fun v : ℝ => q*Jplus k n (z+(v:ℂ))) [[(0:ℝ),t]] := by
    apply continuousOn_const.mul
    intro v hv
    rw [uIcc_of_le ht] at hv
    have hj : ContinuousAt (Jplus k n) (z+(v:ℂ)) :=
      (Jplus_analytic k n (d.domain_regular (d.domain_shift hz hv.1)).2).continuousAt
    exact (hj.comp (f:=fun v : ℝ => z+(v:ℂ)) (x:=v)
      (continuous_const.add Complex.continuous_ofReal).continuousAt).continuousWithinAt
  rw [← Complex.imCLM.intervalIntegral_comp_comm hc.intervalIntegrable]
  apply intervalIntegral.integral_nonneg ht
  intro v hv
  exact d.projected (d.domain_shift hz hv.1)

def gap (z : ℂ) (t : ℝ) : ℂ :=
    (I/(2*q))*(1-Complex.exp (2*I*q*(d.coord (z+(t:ℂ))-d.coord z)))

def ker (z : ℂ) (t : ℝ) : ℂ :=
    d.gap z t*(P k n c (z+(t:ℂ))*Jplus k n (z+(t:ℂ)))

theorem gap_bound {z : ℂ} (hz : z ∈ d.domain) {t : ℝ} (ht : 0 ≤ t) :
    ‖d.gap z t‖ ≤ 1/‖q‖ := by
  have h := exp_projected_bound q _ (d.projected_increment hz ht)
  have h1 := norm_sub_le (1:ℂ) (Complex.exp (2*I*q*(d.coord (z+(t:ℂ))-d.coord z)))
  rw [norm_one] at h1
  rw [gap,norm_mul,norm_div,Complex.norm_I,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (1/(2*‖q‖))*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp [norm_ne_zero_iff.mpr d.hq]

theorem ker_bound {z : ℂ} (hz : z ∈ d.domain) {t : ℝ} (ht : 0 < t) :
    ‖d.ker z t‖ ≤ decayMajor d.R (d.C/‖q‖) t := by
  have hzt := d.domain_shift hz ht.le
  have h := d.mass (z+(t:ℂ)) (halfStrip_subset (d.domain_wide hzt))
  rw [Complex.add_re,Complex.ofReal_re] at h
  rw [ker,norm_mul]
  calc
    _ ≤ (1/‖q‖)*(d.C/(z.re+t)^6) := mul_le_mul (d.gap_bound hz ht.le) h (norm_nonneg _) (by positivity)
    _ ≤ (1/‖q‖)*(d.C/(d.R+t)^6) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hR : 0 < d.R+t := add_pos d.Rpos ht
      exact div_le_div_of_nonneg_left d.Cnonneg (pow_pos hR _)
        (pow_le_pow_left₀ hR.le (add_le_add_right hz.1.le t) 6)
    _ = _ := by unfold decayMajor; ring

theorem coord_shift_analytic {z : ℂ} (hz : z ∈ d.domain) {t : ℝ} (ht : 0 ≤ t) :
    AnalyticAt ℂ (fun w => d.coord (w+(t:ℂ))) z := by
  have hs : AnalyticAt ℂ (fun w : ℂ => w+(t:ℂ)) z := analyticAt_id.add analyticAt_const
  exact (d.coord_analytic _ (d.domain_shift hz ht)).comp (f:=fun w => w+(t:ℂ)) (x:=z) hs

theorem ker_analytic {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℂ (fun z => d.ker z t) d.domain := by
  intro z hz
  have hs : AnalyticAt ℂ (fun w : ℂ => w+(t:ℂ)) z := analyticAt_id.add analyticAt_const
  have hzt := d.domain_regular (d.domain_shift hz ht.le)
  have hp := (P_analytic k n c hzt.1).comp (f:=fun w : ℂ => w+(t:ℂ)) (x:=z) hs
  have hj := (Jplus_analytic k n hzt.2).comp (f:=fun w : ℂ => w+(t:ℂ)) (x:=z) hs
  have hgap := (analyticAt_const (v:=I/(2*q))).mul
    ((analyticAt_const (v:=(1:ℂ))).sub (((analyticAt_const (v:=2*I*q)).mul
      ((d.coord_shift_analytic hz ht.le).sub (d.coord_analytic z hz))).cexp))
  exact hgap.mul (hp.mul hj)

theorem ker_meas {z : ℂ} (hz : z ∈ d.domain) :
    AEStronglyMeasurable (d.ker z) μtail := by
  have hc : Continuous (fun t : ℝ => z+(t:ℂ)) := continuous_const.add Complex.continuous_ofReal
  have hmaps : MapsTo (fun t : ℝ => z+(t:ℂ)) (Ioi (0:ℝ)) d.domain :=
    fun t ht => d.domain_shift hz ht.le
  have hF := d.coord_analytic.continuousOn.comp hc.continuousOn hmaps
  have hP : ContinuousOn (P k n c) d.domain := fun w hw => (P_analytic k n c (d.domain_regular hw).1).continuousAt.continuousWithinAt
  have hJ : ContinuousOn (Jplus k n) d.domain := fun w hw => (Jplus_analytic k n (d.domain_regular hw).2).continuousAt.continuousWithinAt
  have hg : ContinuousOn (d.gap z) (Ioi (0:ℝ)) :=
    continuousOn_const.mul (continuousOn_const.sub
      ((continuousOn_const.mul (hF.sub continuousOn_const)).cexp))
  exact (hg.mul ((hP.comp hc.continuousOn hmaps).mul (hJ.comp hc.continuousOn hmaps))).aestronglyMeasurable measurableSet_Ioi

def tailKernel : TailKernel where
  domain := d.domain
  domain_open := halfStrip_open _ _ _
  stable := fun _ hz _ ht => d.domain_shift hz ht
  ker := d.ker
  major := decayMajor d.R (d.C/‖q‖)
  major_integrable := decayMajor_integrable d.Rpos
  major_nonneg := fun _ _ => div_nonneg (div_nonneg d.Cnonneg (norm_nonneg _)) (pow_nonneg (by linarith [d.Rpos] : 0 ≤ d.R+_) _)
  ker_bound := fun _ ht _ hz => d.ker_bound hz ht
  ker_analytic := fun _ ht => d.ker_analytic ht
  ker_meas := fun _ hz => d.ker_meas hz
  small := d.small

def normalized : ℂ → ℂ := d.tailKernel.solution
def wave (z : ℂ) : ℂ := Complex.exp (I*q*d.coord z)*d.normalized z

theorem normalized_analytic : AnalyticOnNhd ℂ d.normalized d.domain :=
  d.tailKernel.solution_analytic

theorem wave_analytic : AnalyticOnNhd ℂ d.wave d.domain :=
  fun z hz => ((analyticAt_const (v:=I*q)).mul (d.coord_analytic z hz)).cexp.mul (d.normalized_analytic z hz)

theorem normalized_equation {z : ℂ} (hz : z ∈ d.domain) :
    d.normalized z = 1+∫ t in Ioi (0:ℝ), d.ker z t*d.normalized (z+(t:ℂ)) :=
  d.tailKernel.solution_equation hz

theorem normalized_bound {z : ℂ} (hz : z ∈ d.domain) :
    ‖d.normalized z‖ ≤ ∑' m : ℕ, d.tailKernel.mass^m := d.tailKernel.solution_bound hz

end BandData
end M15.Normalized.ComplexGeometry
