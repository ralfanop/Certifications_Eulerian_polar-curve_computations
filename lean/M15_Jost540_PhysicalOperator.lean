import M15_Jost540_PhysicalUnitary

/-! The physical kernel, its unitary transport, and its nuclear presentation
on the original L²((v+W)dx) space. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric
open M15.Fredholm

variable (q : ℝ) (hq : 0 < q)
local notation "P" => frequencyProfile q hq
local notation "ν" => Eulerian.potential.measure
local notation "μ" => Profile.measure (frequencyProfile q hq)
local notation "H" => Ltwo μ
local notation "H₀" => Ltwo ν
local notation "U" => frequencyUnitary q hq
local notation "a" => (Real.sqrt q : ℂ)

theorem freeGreenQ_cont : Continuous (fun xy : ℝ × ℝ => freeGreenQ q xy.1 xy.2) := by
  unfold freeGreenQ
  exact (freeGreen_cont.comp ((continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul continuous_snd))).div_const _

include hq in
theorem freeGreenQ_abs (x y : ℝ) : ‖freeGreenQ q x y‖ = 1/(2*q) := by
  rw [freeGreenQ,norm_div,freeGreen_abs,Complex.norm_real,Real.norm_of_nonneg hq.le]
  ring

def physicalBoundedKernel (σ : ℝ) (z : ℂ) : BoundedKernel where
  k x y := freeGreenQ q x y * Eulerian.couplingWeight σ z y
  measurable_k := (freeGreenQ_cont q).stronglyMeasurable.mul
    ((Eulerian.couplingWeight_cont σ z).stronglyMeasurable.comp_measurable measurable_snd)
  bound := (1/(2*q))*(1+‖(σ:ℂ)*z‖)
  bound_nonneg := by positivity
  norm_le x y := by
    rw [norm_mul,freeGreenQ_abs q hq]
    exact mul_le_mul_of_nonneg_left (Eulerian.couplingWeight_norm σ z y) (by positivity)

def physicalOperator (σ : ℝ) (z : ℂ) : H₀ →L[ℂ] H₀ :=
  (physicalBoundedKernel q hq σ z).op ν

theorem physicalOperator_ae (σ : ℝ) (z : ℂ) (f : H₀) :
    (fun x => physicalOperator q hq σ z f x) =ᵐ[ν] fun x =>
      ∫ y, freeGreenQ q x y*Eulerian.couplingWeight σ z y*f y ∂ν :=
  ((physicalBoundedKernel q hq σ z).toL2 ν).operator_ae f

theorem frequencyLift_kernel (σ : ℝ) (z : ℂ) (f : H₀) (s : ℝ) :
    (∫ w, freeGreen s w*couplingWeight P σ z w*U f w ∂μ) =
      a*(∫ y, freeGreenQ q (s/q) y*Eulerian.couplingWeight σ z y*f y ∂ν) := by
  calc
    _ = ∫ w, freeGreen s w*couplingWeight P σ z w*(a*f (w/q)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [frequencyUnitary_ae q hq f] with w hw
      rw [hw]
    _ = a*(∫ w, freeGreen s w*couplingWeight P σ z w*f (w/q) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by ring
    _ = a*(∫ y, freeGreen s (q*y)*Eulerian.couplingWeight σ z y*f y
         ∂(ENNReal.ofReal q⁻¹ • ν)) := by
      congr 1
      rw [← (frequencyDilation_preserving q hq).integral_comp'
        (fun y => freeGreen s (q*y)*Eulerian.couplingWeight σ z y*f y)]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        dsimp only
        rw [frequencyDilation_apply]
        have hw : q*(w/q) = w := by rw [mul_comm q,div_mul_cancel₀ _ hq.ne']
        rw [← frequencyWeight_at q hq σ z (w/q),hw]
    _ = _ := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le),
        Complex.real_smul,← integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        dsimp only
        unfold freeGreenQ
        rw [mul_comm q (s/q),div_mul_cancel₀ _ hq.ne']
        push_cast
        ring

theorem frequencyUnitary_intertwines (σ : ℝ) (z : ℂ) (f : H₀) :
    frequencyOperator q hq σ z (U f) = U (physicalOperator q hq σ z f) := by
  apply Lp.ext
  have hh := (frequencyDilation_preserving q hq).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure (physicalOperator_ae q hq σ z f) (ENNReal.ofReal q⁻¹))
  filter_upwards [concrete_pencil_kernel P σ z (U f),frequencyUnitary_ae q hq (physicalOperator q hq σ z f),hh]
    with s h1 h2 h3
  change frequencyOperator q hq σ z (U f) s = U (physicalOperator q hq σ z f) s
  change frequencyOperator q hq σ z (U f) s = _ at h1
  rw [h1,h2,frequencyLift_kernel]
  rw [frequencyDilation_apply] at h3
  rw [h3]


end M15.Jost522.Fredholm.Parametric
