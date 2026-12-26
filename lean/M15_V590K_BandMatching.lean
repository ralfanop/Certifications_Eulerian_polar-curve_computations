import M15_V590K_EulerianBand
import M15_V590J_CutoffIndependence

/-! The holomorphic band solution is the very same outgoing solution on
every horizontal end, including the undeformed physical end. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
namespace M15.Normalized.ComplexGeometry
open M15.HolomorphicVolterra M15.GeneralContour

theorem shifted_add (y x t : ℝ) : shifted y (x+t) = shifted y x+(t:ℂ) := by
  unfold shifted
  push_cast
  ring

namespace BandData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {a b : ℝ} (d : BandData k n c q a b)

theorem shifted_domain {x y : ℝ} (hx : d.R < x) (hy : a < y) (hy' : y < b) :
    shifted y x ∈ d.domain := by
  exact ⟨by simpa [shifted_re] using hx,by simpa [shifted_im] using hy,by simpa [shifted_im] using hy'⟩

def bandRay (y : ℝ) (hy : a < y) (hy' : y < b) (r : ℝ) (hr : d.R < r) :
    RayData k n c y q where
  hk := d.hk
  hn := d.hn
  R := r
  Rpos := d.Rpos.trans hr
  C := d.C
  Cnonneg := d.Cnonneg
  nonzero := d.hq
  reg := fun z hz => d.reg z ⟨hr.le.trans hz.1,
    hz.2.trans (abs_lt.mpr ⟨d.alo.trans hy,hy'.trans d.bhi⟩).le⟩
  mass := fun x hx => by
    have h := d.mass (shifted y x) ⟨by simpa [shifted_re] using hr.le.trans hx,
      by simpa [shifted_im] using (abs_lt.mpr ⟨d.alo.trans hy,hy'.trans d.bhi⟩).le⟩
    simpa [shifted_re] using h
  proj := fun x hx => d.proj x (hr.le.trans hx) y ⟨hy.le,hy'.le⟩

theorem normalized_clamp (y : ℝ) (hy : a < y) (hy' : y < b) (r : ℝ) (hr : d.R < r) :
    (fun x => d.normalized (shifted y (max r x))) = (d.bandRay y hy hy' r hr).normalizedJost := by
  let e := d.bandRay y hy hy' r hr
  let f := fun x => d.normalized (shifted y (max r x))
  have hm : Continuous f := d.normalized_analytic.continuousOn.comp_continuous
    ((shifted_cont y).comp (continuous_const.max continuous_id))
    (fun x => d.shifted_domain (hr.trans_le (le_max_left _ _)) hy hy')
  apply e.normalizedJost_unique f hm.stronglyMeasurable (∑' m : ℕ, d.tailKernel.mass^m)
    (fun x => d.normalized_bound (d.shifted_domain (hr.trans_le (le_max_left _ _)) hy hy'))
  intro x
  let s := max r x
  have hs : d.R < s := hr.trans_le (le_max_left _ _)
  have hrs : r ≤ s := le_max_left _ _
  rw [e.weighted_integral]
  change d.normalized (shifted y s) = 1+∫ t in Ioi s,
    (I/(2*q))*(1-Complex.exp (2*I*q*(e.coordinate t-e.coordinate s)))*
      (P k n c (shifted y t)*Jplus k n (shifted y t))*f t
  rw [d.normalized_equation (d.shifted_domain hs hy hy')]
  congr 1
  rw [← translate_tail_integral _ s]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hst : s ≤ s+t := by linarith
  have hrt : r ≤ s+t := hrs.trans hst
  dsimp only [f]
  rw [max_eq_right hrt]
  unfold ker gap
  rw [← shifted_add,d.coord_exact hs hy hy',d.coord_exact (hs.trans_le hst) hy hy',
    e.coordinate_exact hrt,e.coordinate_exact hrs]

theorem normalized_ray_agrees (y : ℝ) (hy : a < y) (hy' : y < b)
    (e : RayData k n c y q) {x : ℝ} (hx : d.R < x) (he : e.R ≤ x) :
    d.normalized (shifted y x) = e.normalizedJost x := by
  let r := (d.R+x)/2
  have hr : d.R < r := by dsimp [r]; linarith
  have hrx : r ≤ x := by dsimp [r]; linarith
  let e' := d.bandRay y hy hy' r hr
  have H := congrFun (d.normalized_clamp y hy hy' r hr) x
  rw [max_eq_right hrx] at H
  exact H.trans (e'.normalized_tail_agree e hrx he)

theorem wave_ray_agrees (y : ℝ) (hy : a < y) (hy' : y < b)
    (e : RayData k n c y q) {x : ℝ} (hx : d.R < x) (he : e.R ≤ x) :
    d.wave (shifted y x) = e.jost x := by
  rw [wave,RayData.jost,d.normalized_ray_agrees y hy hy' e hx he,
    d.coord_exact hx hy hy',e.coordinate_exact he]

theorem wave_physical_agrees {w : UpperWave} (d : BandData k n c w.q a b)
    (ha : a < 0) (hb : 0 < b) {x : ℝ} (hx : d.R < x) :
    d.wave (x:ℂ) = rightJost w (scaledGenerator k d.hk.le n).scatteringProfile 1 c
      ((scaledGenerator k d.hk.le n).distance x) := by
  let r := (d.R+x)/2
  have hr : d.R < r := by dsimp [r]; linarith
  have hxr : r ≤ x := by dsimp [r]; linarith
  let e := d.bandRay 0 ha hb r hr
  have h := d.wave_ray_agrees 0 ha hb e hx hxr
  rw [RayData.shifted_zero] at h
  exact h.trans (e.jost_real_matching x hxr)

end BandData
end M15.Normalized.ComplexGeometry
