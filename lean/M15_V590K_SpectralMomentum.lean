import M15_V590K_RealAxisBridge

/-! The momentum Cauchy datum is also analytic in the spectral parameter.
The formula below comes from the exact differentiated Volterra equation,
not from numerical differentiation of the wave. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.HolomorphicVolterra M15.GeneralContour

namespace UniformBand
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b : ℝ} {D : Set ℂ}
variable (d : UniformBand k n c a b D)

def bound : ℝ := ∑' j : ℕ, d.spectralFamily.mass^j

theorem bound_nonneg : 0 ≤ d.bound := tsum_nonneg (fun j => pow_nonneg d.spectralFamily.mass_nonneg j)

theorem normalized_bound {q z : ℂ} (hq : q ∈ D) (hz : z ∈ d.spatial) :
    ‖(d.family q).solution z‖ ≤ d.bound := by
  have h := (d.family q).solution_summable (d.spectralFamily.family_mem hq hz)
  exact (norm_tsum_le_tsum_norm h).trans (Summable.tsum_le_tsum
    (fun j => (d.spectralFamily.iter_uniform j z hz).2 q hq) h d.spectralFamily.mass_summable)

def modIntegrand (z q : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (2*I*q*(d.coord (z+(t:ℂ))-d.coord z))*
    (P k n c (z+(t:ℂ))*Jplus k n (z+(t:ℂ)))*(d.family q).solution (z+(t:ℂ))

theorem modIntegrand_bound {z q : ℂ} (hz : z ∈ d.spatial) (hq : q ∈ D)
    {t : ℝ} (ht : 0 < t) : ‖d.modIntegrand z q t‖ ≤ decayMajor d.R d.C t*d.bound := by
  let e := d.band q hq
  have hz' : z ∈ e.domain := hz
  have hzt := e.domain_shift hz' ht.le
  have h := d.mass (z+(t:ℂ)) (halfStrip_subset (e.domain_wide hzt))
  rw [Complex.add_re,Complex.ofReal_re] at h
  have hR : 0 < d.R+t := add_pos d.Rpos ht
  have hmass : ‖P k n c (z+(t:ℂ))*Jplus k n (z+(t:ℂ))‖ ≤ decayMajor d.R d.C t :=
    h.trans (div_le_div_of_nonneg_left d.Cnonneg (pow_pos hR _) (pow_le_pow_left₀ hR.le (add_le_add_right hz.1.le t) 6))
  rw [modIntegrand,norm_mul,norm_mul]
  apply mul_le_mul _ (d.normalized_bound hq hzt) (norm_nonneg _) (by
    exact div_nonneg d.Cnonneg (pow_nonneg hR.le _))
  calc
    _ ≤ 1*‖P k n c (z+(t:ℂ))*Jplus k n (z+(t:ℂ))‖ :=
      mul_le_mul_of_nonneg_right (exp_projected_bound q _ (e.projected_increment hz' ht.le)) (norm_nonneg _)
    _ ≤ _ := by simpa using hmass

theorem modIntegrand_meas {z q : ℂ} (hz : z ∈ d.spatial) (hq : q ∈ D) :
    AEStronglyMeasurable (d.modIntegrand z q) μtail := by
  let e := d.band q hq
  have hz' : z ∈ e.domain := hz
  have hc : Continuous (fun t : ℝ => z+(t:ℂ)) := continuous_const.add Complex.continuous_ofReal
  have hm : MapsTo (fun t : ℝ => z+(t:ℂ)) (Ioi (0:ℝ)) e.domain :=
    fun t ht => e.domain_shift hz' ht.le
  have hF := e.coord_analytic.continuousOn.comp hc.continuousOn hm
  have hP : ContinuousOn (P k n c) e.domain := fun w hw => (P_analytic k n c (e.domain_regular hw).1).continuousAt.continuousWithinAt
  have hJ : ContinuousOn (Jplus k n) e.domain := fun w hw => (Jplus_analytic k n (e.domain_regular hw).2).continuousAt.continuousWithinAt
  have hE : ContinuousOn (fun t : ℝ => Complex.exp (2*I*q*(e.coord (z+(t:ℂ))-e.coord z))) (Ioi (0:ℝ)) :=
    (continuousOn_const.mul (hF.sub continuousOn_const)).cexp
  unfold modIntegrand
  rw [d.family_eq hq]
  exact ((hE.mul ((hP.comp hc.continuousOn hm).mul (hJ.comp hc.continuousOn hm))).mul
    (e.normalized_analytic.continuousOn.comp hc.continuousOn hm)).aestronglyMeasurable measurableSet_Ioi

def modTail (z q : ℂ) : ℂ := ∫ t, d.modIntegrand z q t ∂μtail

theorem modTail_analytic {z : ℂ} (hz : z ∈ d.spatial) :
    AnalyticOnNhd ℂ (d.modTail z) D := by
  unfold modTail
  apply integral_holomorphic d.openD (b:=fun t => decayMajor d.R d.C t*d.bound)
  · exact fun q hq => d.modIntegrand_meas hz hq
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    intro q hq
    have hE : AnalyticAt ℂ (fun w : ℂ => 2*I*w*(d.coord (z+(t:ℂ))-d.coord z)) q :=
      (analyticAt_const.mul analyticAt_id).mul analyticAt_const
    exact ((hE.cexp.mul analyticAt_const).mul
      (d.spectralFamily.solution_analytic (d.spectralFamily.shift_mem hq hz ht.le) q hq)).differentiableAt.differentiableWithinAt
  · exact (decayMajor_integrable d.Rpos).mul_const _
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact fun q hq => d.modIntegrand_bound hz hq ht

def momentum (z q : ℂ) : ℂ :=
  Complex.exp (I*q*d.coord z)*(I*q*(d.family q).solution z-d.modTail z q)

theorem momentum_analytic {z : ℂ} (hz : z ∈ d.spatial) :
    AnalyticOnNhd ℂ (d.momentum z) D := by
  intro q hq
  have h : AnalyticAt ℂ (fun w : ℂ => I*w*d.coord z) q :=
    (analyticAt_const.mul analyticAt_id).mul analyticAt_const
  have hI : AnalyticAt ℂ (fun w : ℂ => I*w) q := analyticAt_const.mul analyticAt_id
  exact h.cexp.mul ((hI.mul (d.spectralFamily.solution_analytic hz q hq)).sub (d.modTail_analytic hz q hq))

theorem momentum_exact {z q : ℂ} (hz : z ∈ d.spatial) (hq : q ∈ D) :
    d.momentum z q = (d.band q hq).momentum z := by
  let e := d.band q hq
  let x := z.re
  let y := z.im
  have hzEq : shifted y x = z := Complex.re_add_im z
  have hx : d.R < x := hz.1
  have hy : a < y := hz.2.1
  have hy' : y < b := hz.2.2
  let r := (d.R+x)/2
  have hr : d.R < r := by dsimp [r]; linarith
  have hxr : r < x := by dsimp [r]; linarith
  let f := e.bandRay y hy hy' r hr
  rw [← hzEq, e.momentum_ray_agrees y hy hy' f hx hxr, momentum, RayData.spatialMomentum]
  rw [d.family_eq hq]
  change Complex.exp (I*q*e.coord (shifted y x))*
    (I*q*e.normalized (shifted y x)-d.modTail (shifted y x) q) = _
  rw [e.coord_exact hx hy hy',f.coordinate_exact hxr.le,
    e.normalized_ray_agrees y hy hy' f hx hxr.le]
  congr 2
  rw [modTail, f.modTail_integral, ← translate_tail_integral _ x]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hxt : x ≤ x+t := by linarith
  unfold modIntegrand
  rw [d.family_eq hq,← shifted_add]
  change Complex.exp (2*I*q*(e.coord (shifted y (x+t))-e.coord (shifted y x)))*
    (P k n c (shifted y (x+t))*Jplus k n (shifted y (x+t)))*e.normalized (shifted y (x+t)) = _
  dsimp only
  rw [e.coord_exact (hx.trans_le hxt) hy hy',e.coord_exact hx hy hy',
    f.coordinate_exact (hxr.le.trans hxt),f.coordinate_exact hxr.le,
    e.normalized_ray_agrees y hy hy' f (hx.trans_le hxt) (hxr.le.trans hxt),
    f.source_value (hxr.trans_le hxt)]
  ring

end UniformBand
end M15.Normalized.ComplexGeometry
