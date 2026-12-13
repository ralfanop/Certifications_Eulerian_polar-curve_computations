import Mathlib.Analysis.Complex.RemovableSingularity
import UniformLanczos.ActualFourierCauchy20261205

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
namespace UniformLanczos.M12RemovablePoleQuotient

/-- Identify the removable quotient in the literal Cauchy
integrand with Mathlib's divided slope. -/
theorem entire_divided_slope (f : ℂ → ℂ) (hf : Differentiable ℂ f) (w : ℂ) :
    Differentiable ℂ (dslope f w) := by
  have h := (Complex.differentiableOn_dslope (f := f) (s := Set.univ)
    (c := w) Filter.univ_mem).mpr hf.differentiableOn
  simpa only [differentiableOn_univ] using h

theorem simple_pole_split (f : ℂ → ℂ) (w z : ℂ) (hz : z ≠ w) :
    f z / (z-w) = dslope f w z + f w*(z-w)⁻¹ := by
  rw [dslope_of_ne f hz]
  simp only [slope,smul_eq_mul,vsub_eq_sub,div_eq_mul_inv]
  ring

end UniformLanczos.M12RemovablePoleQuotient
#print axioms UniformLanczos.M12RemovablePoleQuotient.entire_divided_slope
#print axioms UniformLanczos.M12RemovablePoleQuotient.simple_pole_split
