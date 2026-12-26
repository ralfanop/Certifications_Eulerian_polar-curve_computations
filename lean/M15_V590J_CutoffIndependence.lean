import M15_V590J_RealMatching

/-! Independence of the artificial clamping point on the same distorted
end, so the construction defines a unique outgoing tail germ. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.RayData
open M15.GeneralContour
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} {q : ℂ}
variable (d e : RayData k n c y q)

theorem coordinate_agree {x : ℝ} (hd : d.R ≤ x) (he : e.R ≤ x) :
    d.coordinate x = e.coordinate x := by
  rw [d.coordinate_exact hd,e.coordinate_exact he]

theorem normalized_clamp_agree (h : d.R ≤ e.R) :
    (fun x => d.normalizedJost (max e.R x)) = e.normalizedJost := by
  apply e.normalizedJost_unique (fun x => d.normalizedJost (max e.R x))
    (d.normalizedJost_meas.comp_measurable (continuous_const.max continuous_id).measurable)
    (∑' m : ℕ, ((d.C/‖q‖)*d.measure.real univ)^m/(m.factorial:ℝ))
    (fun x => d.normalizedJost_bounded _)
  intro x
  let a := max e.R x
  have ha : e.R ≤ a := le_max_left _ _
  rw [d.normalizedJost_physical_integral (h.trans ha),e.weighted_integral]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : e.R ≤ t := ha.trans ht.le
  dsimp only
  rw [max_eq_right ht',d.coordinate_agree e (h.trans ht') ht',
    d.coordinate_agree e (h.trans ha) ha]

theorem normalized_tail_agree {x : ℝ} (hd : d.R ≤ x) (he : e.R ≤ x) :
    d.normalizedJost x = e.normalizedJost x := by
  rcases le_total d.R e.R with h|h
  · have H := congrFun (d.normalized_clamp_agree e h) x
    simpa [max_eq_right he] using H
  · have H := congrFun (e.normalized_clamp_agree d h) x
    simpa [max_eq_right hd] using H.symm

theorem wave_tail_agree {x : ℝ} (hd : d.R ≤ x) (he : e.R ≤ x) :
    d.jost x = e.jost x := by
  rw [jost,jost,d.coordinate_agree e hd he,d.normalized_tail_agree e hd he]

theorem momentum_tail_agree {x : ℝ} (hd : d.R < x) (he : e.R < x) :
    d.spatialMomentum x = e.spatialMomentum x := by
  have h := (d.jost_deriv hd).unique ((e.jost_deriv he).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hd,Ioi_mem_nhds he] with t ht ht'
    exact d.wave_tail_agree e ht.le ht'.le))
  have hJ := Jplus_ne k n (d.ray_outer hd.le) (d.reg (shifted y x) (by simp [stripEnd,shifted_re,shifted_im,hd.le])).1
  exact mul_left_cancel₀ hJ h

end M15.Normalized.ComplexGeometry.RayData
