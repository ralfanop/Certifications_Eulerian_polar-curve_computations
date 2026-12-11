import UniformLanczos.M12EntireContourPrimitive
import UniformLanczos.M12RemovablePoleQuotient

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
namespace UniformLanczos.M12NormalizedSimplePole

open UniformLanczos.M12EntireContourPrimitive UniformLanczos.M12RemovablePoleQuotient
/-- Use the supplied normalized winding and the removable quotient
to evaluate the actual simple-pole exponential/entire contour. -/
def poleIntegral (f : ℂ → ℂ) (γ : ℝ → ℂ) (w : ℂ) (p : ℕ) : ℂ :=
  contourNorm * ∫ v in (0:ℝ)..1, (f (γ v)/(γ v-w)^p)*deriv γ v

theorem normalized_simple_pole (f : ℂ → ℂ) (γ : ℝ → ℂ) (w : ℂ)
    (hf : Differentiable ℂ f) (hγ : ContDiff ℝ 1 γ) (hclose : γ 0 = γ 1)
    (havoid : ∀ v ∈ Icc (0:ℝ) 1, γ v ≠ w)
    (hi : IntervalIntegrable (fun v => (γ v-w)⁻¹*deriv γ v) volume 0 1)
    (hw : contourNorm*(∫ v in (0:ℝ)..1, (γ v-w)⁻¹*deriv γ v)=1) :
    poleIntegral f γ w 1 = f w := by
  let g := dslope f w
  have hg : Differentiable ℂ g := entire_divided_slope f hf w
  have hzero := entire_contour_primitive g γ hg hγ hclose
  have hgi : IntervalIntegrable (fun v => g (γ v)*deriv γ v) volume 0 1 :=
    (((hg.continuous.comp hγ.continuous).continuousOn).mul
      hγ.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have he : (∫ v in (0:ℝ)..1, (f (γ v)/(γ v-w)^1)*deriv γ v) =
      ∫ v in (0:ℝ)..1, g (γ v)*deriv γ v + f w*((γ v-w)⁻¹*deriv γ v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v ∈ Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hv
    dsimp only [g]
    rw [pow_one,simple_pole_split f w (γ v) (havoid v hv')]
    ring
  unfold poleIntegral
  rw [he,intervalIntegral.integral_add hgi (hi.const_mul _),
    intervalIntegral.integral_const_mul,hzero,zero_add]
  calc
    _ = f w*(contourNorm*(∫ v in (0:ℝ)..1, (γ v-w)⁻¹*deriv γ v)) := by ring
    _ = _ := by rw [hw,mul_one]

end UniformLanczos.M12NormalizedSimplePole
#print axioms UniformLanczos.M12NormalizedSimplePole.normalized_simple_pole
