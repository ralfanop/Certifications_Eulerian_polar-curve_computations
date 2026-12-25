import M15_V574D_PhysicalUnitary
import M15_Jost540_PhysicalOperator

/-! The physical kernel, its unitary transport, and its nuclear presentation
on the original L²((v+W)dx) space. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric.General
open M15.Fredholm

variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq
local notation "ν" => base.measure
local notation "μ" => Profile.measure (dilatedProfile base q hq)
local notation "H" => Ltwo μ
local notation "H₀" => Ltwo ν
local notation "U" => generalFrequencyUnitary base q hq
local notation "a" => (Real.sqrt q : ℂ)

def generalPhysicalBoundedKernel (σ : ℝ) (z : ℂ) : BoundedKernel where
  k x y := freeGreenQ q x y * couplingWeight base σ z y
  measurable_k := (freeGreenQ_cont q).stronglyMeasurable.mul
    ((couplingWeight_cont base σ z).stronglyMeasurable.comp_measurable measurable_snd)
  bound := (1/(2*q))*(1+‖(σ:ℂ)*z‖)
  bound_nonneg := by positivity
  norm_le x y := by
    rw [norm_mul,freeGreenQ_abs q hq]
    exact mul_le_mul_of_nonneg_left (couplingWeight_norm base σ z y) (by positivity)

def generalPhysicalOperator (σ : ℝ) (z : ℂ) : H₀ →L[ℂ] H₀ :=
  (generalPhysicalBoundedKernel base q hq σ z).op ν

theorem generalPhysicalOperator_ae (σ : ℝ) (z : ℂ) (f : H₀) :
    (fun x => generalPhysicalOperator base q hq σ z f x) =ᵐ[ν] fun x =>
      ∫ y, freeGreenQ q x y*couplingWeight base σ z y*f y ∂ν :=
  ((generalPhysicalBoundedKernel base q hq σ z).toL2 ν).operator_ae f

theorem generalFrequencyLift_kernel (σ : ℝ) (z : ℂ) (f : H₀) (s : ℝ) :
    (∫ w, freeGreen s w*couplingWeight P σ z w*U f w ∂μ) =
      a*(∫ y, freeGreenQ q (s/q) y*couplingWeight base σ z y*f y ∂ν) := by
  calc
    _ = ∫ w, freeGreen s w*couplingWeight P σ z w*(a*f (w/q)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [generalFrequencyUnitary_ae base q hq f] with w hw
      rw [hw]
    _ = a*(∫ w, freeGreen s w*couplingWeight P σ z w*f (w/q) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by ring
    _ = a*(∫ y, freeGreen s (q*y)*couplingWeight base σ z y*f y
         ∂(ENNReal.ofReal q⁻¹ • ν)) := by
      congr 1
      rw [← (general_frequencyDilation_preserving base q hq).integral_comp'
        (fun y => freeGreen s (q*y)*couplingWeight base σ z y*f y)]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        dsimp only
        rw [frequencyDilation_apply]
        have hw : q*(w/q) = w := by rw [mul_comm q,div_mul_cancel₀ _ hq.ne']
        rw [← general_frequencyWeight_at base q hq σ z (w/q),hw]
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

theorem generalFrequencyUnitary_intertwines (σ : ℝ) (z : ℂ) (f : H₀) :
    generalFrequencyOperator base q hq σ z (U f) = U (generalPhysicalOperator base q hq σ z f) := by
  apply Lp.ext
  have hh := (general_frequencyDilation_preserving base q hq).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure (generalPhysicalOperator_ae base q hq σ z f) (ENNReal.ofReal q⁻¹))
  filter_upwards [concrete_pencil_kernel P σ z (U f),generalFrequencyUnitary_ae base q hq (generalPhysicalOperator base q hq σ z f),hh]
    with s h1 h2 h3
  change generalFrequencyOperator base q hq σ z (U f) s = U (generalPhysicalOperator base q hq σ z f) s
  change generalFrequencyOperator base q hq σ z (U f) s = _ at h1
  rw [h1,h2,generalFrequencyLift_kernel]
  rw [frequencyDilation_apply] at h3
  rw [h3]


end M15.Jost522.Fredholm.Parametric.General
