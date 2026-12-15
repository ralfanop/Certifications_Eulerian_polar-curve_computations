import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import UniformLanczos.KreinExactContract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Finset
namespace UniformLanczos.M12GaussianLogCubic

def logJet (y : ℝ) : ℝ := y-y^2/2+y^3/3

/-- The library logarithm remainder at order three, in the exact
normalization needed for the even Gaussian cumulants. -/
theorem log_cubic_remainder (y : ℝ) (hy : |y|≤1/2) :
    |Real.log (1+y)-logJet y|≤2*|y|^4 := by
  have hlt : |(-y)|<1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 3
  have he : (∑ i ∈ range 3, (-y)^(i+1)/((i:ℝ)+1)) + Real.log (1-(-y)) =
      Real.log (1+y)-logJet y := by
    norm_num [Finset.sum_range_succ,logJet] <;> ring
  change |(∑ i ∈ range 3, (-y)^(i+1)/((i:ℝ)+1)) + Real.log (1-(-y))|≤_ at h
  rw [he,abs_neg] at h
  refine h.trans ?_
  apply (div_le_iff₀ (by linarith : 0<1-|y|)).2
  change |y|^4 ≤ (2*|y|^4)*(1-|y|)
  have hp : 0≤|y|^4 := by positivity
  calc
    |y|^4 = |y|^4 * 1 := by ring
    _ ≤ |y|^4 * (2*(1-|y|)) := mul_le_mul_of_nonneg_left (by linarith) hp
    _ = _ := by ring

/-- A uniform Lipschitz constant for the particular cubic polynomial
on the domain where the logarithm remainder is used. -/
theorem log_jet_lipschitz (u v : ℝ) (hu : |u|≤1/2) (hv : |v|≤1/2) :
    |logJet u-logJet v|≤2*|u-v| := by
  have he : logJet u-logJet v=(u-v)*(1-(u+v)/2+(u^2+u*v+v^2)/3) := by
    unfold logJet; ring
  rw [he,abs_mul]
  have hsum : |u+v|≤1 := (abs_add_le _ _).trans (by linarith)
  have hu2 : |u|^2≤1/4 := by nlinarith [abs_nonneg u,mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (by norm_num : (0:ℝ)≤1/2) (abs_nonneg u))]
  have hv2 : |v|^2≤1/4 := by nlinarith [abs_nonneg v,mul_nonneg (sub_nonneg.mpr hv) (add_nonneg (by norm_num : (0:ℝ)≤1/2) (abs_nonneg v))]
  have huv : |u*v|≤1/4 := by
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hq : |u^2+u*v+v^2|≤3/4 := by
    calc
      _ ≤ |u^2+u*v|+|v^2| := abs_add_le _ _
      _ ≤ |u^2|+|u*v|+|v^2| := add_le_add_right (abs_add_le _ _) _
      _ ≤ _ := by rw [abs_pow,abs_pow]; linarith
  have hb : |1-(u+v)/2+(u^2+u*v+v^2)/3|≤2 := by
    calc
      _ ≤ |1-(u+v)/2|+|(u^2+u*v+v^2)/3| := abs_add_le _ _
      _ ≤ |(1:ℝ)|+|(u+v)/2|+|(u^2+u*v+v^2)/3| :=
        add_le_add_right (abs_sub _ _) _
      _ ≤ _ := by rw [abs_div,abs_div]; norm_num; linarith
  calc
    _ ≤ |u-v| * 2 := mul_le_mul_of_nonneg_left hb (abs_nonneg (u-v))
    _ = _ := mul_comm _ _

end UniformLanczos.M12GaussianLogCubic
#print axioms UniformLanczos.M12GaussianLogCubic.log_cubic_remainder
#print axioms UniformLanczos.M12GaussianLogCubic.log_jet_lipschitz
