import M15_V590K_BandMatching
import M15_V590J_LeftRay

/-! The analytic continuation matches both Cauchy data, and solves the
full differential system on the common complex spatial domain. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
namespace M15.Normalized.ComplexGeometry
open M15.HolomorphicVolterra M15.GeneralContour

theorem shifted_deriv (y x : ℝ) : HasDerivAt (shifted y) (1:ℂ) x := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x:=x))
  exact h.add_const _

theorem deriv_on_shift {f : ℂ → ℂ} {v : ℂ} {x y : ℝ}
    (h : HasDerivAt f v (shifted y x)) : HasDerivAt (fun t => f (shifted y t)) v x := by
  simpa [Function.comp_def] using h.comp x (shifted_deriv y x)

namespace BandData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {a b : ℝ} (d : BandData k n c q a b)

def momentum (z : ℂ) : ℂ := deriv d.wave z / Jplus k n z

theorem jac_ne {z : ℂ} (hz : z ∈ d.domain) : Jplus k n z ≠ 0 :=
  Jplus_ne k n (d.domain_regular hz).2 (d.domain_regular hz).1

theorem momentum_analytic : AnalyticOnNhd ℂ d.momentum d.domain :=
  fun z hz => (d.wave_analytic z hz).deriv.div
    (Jplus_analytic k n (d.domain_regular hz).2) (d.jac_ne hz)

theorem momentum_ray_agrees (y : ℝ) (hy : a < y) (hy' : y < b)
    (e : RayData k n c y q) {x : ℝ} (hx : d.R < x) (he : e.R < x) :
    d.momentum (shifted y x) = e.spatialMomentum x := by
  have hz := d.shifted_domain hx hy hy'
  have hd := deriv_on_shift ((d.wave_analytic _ hz).differentiableAt.hasDerivAt)
  have h := hd.unique ((e.jost_deriv he).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx,Ioi_mem_nhds he] with t ht ht'
    exact d.wave_ray_agrees y hy hy' e ht ht'.le))
  unfold momentum
  rw [h]
  field_simp [d.jac_ne hz]

theorem wave_deriv {z : ℂ} (hz : z ∈ d.domain) :
    HasDerivAt d.wave (Jplus k n z*d.momentum z) z := by
  convert (d.wave_analytic z hz).differentiableAt.hasDerivAt using 1
  unfold momentum
  field_simp [d.jac_ne hz]

theorem momentum_deriv {z : ℂ} (hz : z ∈ d.domain) :
    HasDerivAt d.momentum (Jplus k n z*(P k n c z-q^2)*d.wave z) z := by
  let x := z.re
  let y := z.im
  have hEq : shifted y x = z := Complex.re_add_im z
  have hx : d.R < x := hz.1
  have hy : a < y := hz.2.1
  have hy' : y < b := hz.2.2
  let r := (d.R+x)/2
  have hr : d.R < r := by dsimp [r]; linarith
  have hxr : r < x := by dsimp [r]; linarith
  let e := d.bandRay y hy hy' r hr
  have hA : HasDerivAt d.momentum (deriv d.momentum (shifted y x)) (shifted y x) :=
    (d.momentum_analytic _ (d.shifted_domain hx hy hy')).differentiableAt.hasDerivAt
  have hd := deriv_on_shift hA
  have he : HasDerivAt e.spatialMomentum _ x := e.momentum_deriv hxr
  have H := hd.unique (he.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx,Ioi_mem_nhds hxr] with t ht ht'
    exact d.momentum_ray_agrees y hy hy' e ht ht'))
  rw [← d.wave_ray_agrees y hy hy' e hx hxr.le,hEq] at H
  rw [← H]
  exact (d.momentum_analytic z hz).differentiableAt.hasDerivAt

theorem momentum_physical_agrees {w : UpperWave} (d : BandData k n c w.q a b)
    (ha : a < 0) (hb : 0 < b) {x : ℝ} (hx : d.R < x) :
    d.momentum (x:ℂ) = deriv (rightJost w (scaledGenerator k d.hk.le n).scatteringProfile 1 c)
      ((scaledGenerator k d.hk.le n).distance x) := by
  let r := (d.R+x)/2
  have hr : d.R < r := by dsimp [r]; linarith
  have hxr : r < x := by dsimp [r]; linarith
  let e := d.bandRay 0 ha hb r hr
  have h := d.momentum_ray_agrees 0 ha hb e hx hxr
  rw [RayData.shifted_zero] at h
  exact h.trans (e.momentum_real_matching x hxr)

def leftDomain : Set ℂ := {z | -z ∈ d.domain}
def leftWave (z : ℂ) : ℂ := d.wave (-z)
def leftMomentum (z : ℂ) : ℂ := -d.momentum (-z)

theorem leftWave_analytic : AnalyticOnNhd ℂ d.leftWave d.leftDomain :=
  fun z hz => (d.wave_analytic _ hz).comp (f:=fun z : ℂ => -z) (x:=z) analyticAt_id.neg

theorem leftMomentum_analytic : AnalyticOnNhd ℂ d.leftMomentum d.leftDomain :=
  fun z hz => ((d.momentum_analytic _ hz).comp (f:=fun z : ℂ => -z) (x:=z) analyticAt_id.neg).neg

theorem leftWave_deriv {z : ℂ} (hz : z ∈ d.leftDomain) :
    HasDerivAt d.leftWave (Jminus k n z*d.leftMomentum z) z := by
  have h := (d.wave_deriv hz).comp z (hasDerivAt_neg z)
  convert h using 1
  simp [leftMomentum,Jminus,Jplus_odd]

theorem leftMomentum_deriv {z : ℂ} (hz : z ∈ d.leftDomain) :
    HasDerivAt d.leftMomentum (Jminus k n z*(P k n c z-q^2)*d.leftWave z) z := by
  have h := ((d.momentum_deriv hz).comp z (hasDerivAt_neg z)).neg
  convert h using 1
  simp [leftWave,Jminus,Jplus_odd,P_even]

theorem leftWave_ray_agrees (y : ℝ) (hy : a < y) (hy' : y < b)
    (e : RayData k n c y q) {x : ℝ} (hx : x < -d.R) (he : x ≤ -e.R) :
    d.leftWave (shifted (-y) x) = e.leftWave x := by
  rw [leftWave,RayData.reflected_shift,neg_neg,RayData.leftWave]
  exact d.wave_ray_agrees y hy hy' e (by linarith) (by linarith)

theorem leftMomentum_ray_agrees (y : ℝ) (hy : a < y) (hy' : y < b)
    (e : RayData k n c y q) {x : ℝ} (hx : x < -d.R) (he : x < -e.R) :
    d.leftMomentum (shifted (-y) x) = e.leftMomentum x := by
  rw [leftMomentum,RayData.reflected_shift,neg_neg,RayData.leftMomentum]
  exact congrArg Neg.neg (d.momentum_ray_agrees y hy hy' e (by linarith) (by linarith))

end BandData
end M15.Normalized.ComplexGeometry
