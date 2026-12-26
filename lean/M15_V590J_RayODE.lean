import M15_V590J_RayJost
import M15_V574E_Tails

/-! The constructed contour series solves the exact first-order
Schrödinger system in the Eulerian generator variable. -/
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval ENNReal
namespace M15.Normalized.ComplexGeometry.RayData
open M15.GeneralContour
open M15.Jost522.Fredholm (rightTail rightTail_sub_interval rightTail_cont)
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} {q : ℂ}
variable (d : RayData k n c y q)

theorem rightTail_deriv_at (g : ℝ → ℂ) (hg : Integrable g) {x : ℝ} (hc : ContinuousAt g x) :
    HasDerivAt (rightTail g) (-g x) x := by
  have he : rightTail g = fun x => rightTail g 0 - (∫ y in (0:ℝ)..x, g y) := by
    funext t
    rw [rightTail_sub_interval g hg 0 t]
    abel
  rw [he]
  simpa only [zero_sub] using (hasDerivAt_const x (rightTail g 0)).sub
    (intervalIntegral.integral_hasDerivAt_right hg.intervalIntegrable hg.aestronglyMeasurable.stronglyMeasurableAtFilter hc)

def source : ℝ → ℂ := (Ioi d.R).indicator (fun x => d.weight x*d.normalizedJost x)

theorem source_integrable : Integrable d.source := by
  unfold source
  rw [integrable_indicator_iff measurableSet_Ioi]
  let B := ∑' m : ℕ, ((d.C/‖q‖)*d.measure.real univ)^m/(m.factorial:ℝ)
  apply (d.density_integrable.const_mul (d.C*B)).mono'
  · exact (d.weight_cont.stronglyMeasurable.mul d.normalizedJost_meas).aestronglyMeasurable
  · filter_upwards [] with x
    rw [norm_mul]
    have hB : 0 ≤ B := (norm_nonneg (d.normalizedJost x)).trans (d.normalizedJost_bounded x)
    calc
      _ ≤ (d.C/(max d.R x)^6)*B := mul_le_mul (d.weight_bound x) (d.normalizedJost_bounded x)
        (norm_nonneg _) (div_nonneg d.Cnonneg (by positivity))
      _ = (d.C*B)*d.density x := by unfold density; ring

def sourcePhase (x : ℝ) : ℂ := Complex.exp (2*I*q*d.coordinate x)
def inversePhase (x : ℝ) : ℂ := Complex.exp (-(2*I*q*d.coordinate x))
def modSource (x : ℝ) : ℂ := d.sourcePhase x*d.source x

theorem sourcePhase_cont : Continuous d.sourcePhase := (continuous_const.mul d.coordinate_cont).cexp

theorem inversePhase_cont : Continuous d.inversePhase := ((continuous_const.mul d.coordinate_cont).neg).cexp

theorem phase_inverse (x : ℝ) : d.inversePhase x*d.sourcePhase x = 1 := by
  unfold inversePhase sourcePhase
  rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

theorem sourcePhase_bound (x : ℝ) : ‖d.sourcePhase x‖ ≤ ‖d.sourcePhase d.R‖ := by
  have he : d.coordinate x = d.coordinate d.R ∨ d.R ≤ x := by
    by_cases h : d.R ≤ x
    · exact Or.inr h
    · left
      unfold coordinate rayDistance
      rw [max_eq_left (le_of_not_ge h),max_self]
  rcases he with he|he
  · simp [sourcePhase,he]
  · have hh := exp_projected_bound q (d.coordinate x-d.coordinate d.R) (d.coordinate_order _ _ he)
    have heq : d.sourcePhase x = d.sourcePhase d.R * Complex.exp (2*I*q*(d.coordinate x-d.coordinate d.R)) := by
      unfold sourcePhase
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [heq,norm_mul]
    simpa using mul_le_mul_of_nonneg_left hh (norm_nonneg (d.sourcePhase d.R))

theorem modSource_integrable : Integrable d.modSource :=
  d.source_integrable.bdd_mul d.sourcePhase_cont.aestronglyMeasurable ⟨_,d.sourcePhase_bound⟩

def modTail (x : ℝ) : ℂ := d.inversePhase x * rightTail d.modSource x

theorem modTail_integral (x : ℝ) :
    d.modTail x = ∫ t in Ioi x, Complex.exp (2*I*q*(d.coordinate t-d.coordinate x))*d.source t := by
  unfold modTail rightTail
  rw [← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [inversePhase,modSource,sourcePhase]
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem modTail_cont : Continuous d.modTail :=
  d.inversePhase_cont.mul (rightTail_cont _ d.modSource_integrable)

theorem normalizedJost_tails {x : ℝ} (hx : d.R ≤ x) :
    d.normalizedJost x = 1+(I/(2*q))*(rightTail d.source x-d.modTail x) := by
  rw [d.normalizedJost_physical_integral hx,d.modTail_integral,rightTail]
  have hi : IntegrableOn (fun t => Complex.exp (2*I*q*(d.coordinate t-d.coordinate x))*d.source t) (Ioi x) := by
    have hh := (d.modSource_integrable.const_mul (d.inversePhase x)).integrableOn (s:=Ioi x)
    apply hh.congr
    filter_upwards [] with t
    unfold modSource inversePhase sourcePhase
    rw [← mul_assoc,← Complex.exp_add]
    congr 2
    ring
  rw [← integral_sub d.source_integrable.integrableOn hi,← MeasureTheory.integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := hx.trans (le_of_lt ht)
  simp only [source,indicator_of_mem (show t ∈ Ioi d.R from hx.trans_lt ht),d.weight_exact ht']
  ring

theorem normalizedJost_contAt {x : ℝ} (hx : d.R < x) : ContinuousAt d.normalizedJost x := by
  have hc : Continuous (fun x => 1+(I/(2*q))*(rightTail d.source x-d.modTail x)) :=
    continuous_const.add (continuous_const.mul ((rightTail_cont _ d.source_integrable).sub d.modTail_cont))
  apply hc.continuousAt.congr
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact (d.normalizedJost_tails ht.le).symm

theorem source_contAt {x : ℝ} (hx : d.R < x) : ContinuousAt d.source x := by
  apply (d.weight_cont.continuousAt.mul (d.normalizedJost_contAt hx)).congr
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [source,indicator_of_mem ht]

theorem source_value {x : ℝ} (hx : d.R < x) :
    d.source x = P k n c (shifted y x)*Jplus k n (shifted y x)*d.normalizedJost x := by
  rw [source,indicator_of_mem (show x ∈ Ioi d.R from hx),d.weight_exact hx.le]

theorem inversePhase_deriv {x : ℝ} (hx : d.R < x) :
    HasDerivAt d.inversePhase (-(2*I*q)*Jplus k n (shifted y x)*d.inversePhase x) x := by
  convert ((d.coordinate_deriv hx).const_mul (-(2*I*q))).cexp using 1
  · funext t; unfold inversePhase; ring_nf
  · unfold inversePhase; rw [← neg_mul]; ring

theorem modTail_deriv {x : ℝ} (hx : d.R < x) :
    HasDerivAt d.modTail (-(2*I*q)*Jplus k n (shifted y x)*d.modTail x-d.source x) x := by
  have hmc : ContinuousAt d.modSource x := d.sourcePhase_cont.continuousAt.mul (d.source_contAt hx)
  have h := (d.inversePhase_deriv hx).mul (rightTail_deriv_at _ d.modSource_integrable hmc)
  convert h using 1
  unfold modTail modSource
  have hh := d.phase_inverse x
  linear_combination d.source x * hh

theorem normalizedJost_deriv {x : ℝ} (hx : d.R < x) :
    HasDerivAt d.normalizedJost (-Jplus k n (shifted y x)*d.modTail x) x := by
  have h := (hasDerivAt_const x (1:ℂ)).add (((rightTail_deriv_at _ d.source_integrable (d.source_contAt hx)).sub
    (d.modTail_deriv hx)).const_mul (I/(2*q)))
  apply (h.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact d.normalizedJost_tails ht.le)).congr_deriv
  field_simp [d.nonzero]
  ring_nf
  rw [Complex.I_sq]
  ring

def spatialMomentum (x : ℝ) : ℂ :=
  Complex.exp (I*q*d.coordinate x)*(I*q*d.normalizedJost x-d.modTail x)

theorem wavePhase_deriv {x : ℝ} (hx : d.R < x) :
    HasDerivAt (fun x => Complex.exp (I*q*d.coordinate x))
      (I*q*Jplus k n (shifted y x)*Complex.exp (I*q*d.coordinate x)) x := by
  convert ((d.coordinate_deriv hx).const_mul (I*q)).cexp using 1
  ring

theorem jost_deriv {x : ℝ} (hx : d.R < x) :
    HasDerivAt d.jost (Jplus k n (shifted y x)*d.spatialMomentum x) x := by
  convert (d.wavePhase_deriv hx).mul (d.normalizedJost_deriv hx) using 1
  unfold spatialMomentum
  ring

theorem momentum_deriv {x : ℝ} (hx : d.R < x) :
    HasDerivAt d.spatialMomentum (Jplus k n (shifted y x)*(P k n c (shifted y x)-q^2)*d.jost x) x := by
  convert (d.wavePhase_deriv hx).mul (((d.normalizedJost_deriv hx).const_mul (I*q)).sub (d.modTail_deriv hx)) using 1
  rw [d.source_value hx]
  unfold jost
  ring_nf
  rw [Complex.I_sq]
  ring

end M15.Normalized.ComplexGeometry.RayData
