import UniformLanczos.ActualContourResolvent20261202
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open UniformLanczos.ActualWeightedHilbert20261130
namespace UniformLanczos.ExteriorScalarSeries20261202

theorem scalar_ratio (z : ℂ) (hz : 1/2 < ‖z‖) (x : supportInterval) :
    ‖((x:ℝ):ℂ)/z‖<1 := by
  have hp : 0<‖z‖ := by linarith
  rw [norm_div,Complex.norm_real]
  exact (div_lt_one hp).2 ((coordinate_bound x).trans_lt hz)

theorem scalar_resolvent_series (z : ℂ) (hz : 1/2 < ‖z‖) (x : supportInterval) :
    HasSum (fun n : ℕ => z⁻¹*(((x:ℝ):ℂ)/z)^n) (z-((x:ℝ):ℂ))⁻¹ := by
  have h := (hasSum_geometric_of_norm_lt_one (scalar_ratio z hz x)).mul_left z⁻¹
  have hzn : z≠0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
  have hzx : z-((x:ℝ):ℂ)≠0 :=
    UniformLanczos.ActualContourResolvent20261202.separated_ne z (‖z‖-1/2)
      (sub_pos.mpr hz) (UniformLanczos.ActualContourResolvent20261202.separation_exterior_disk z) x
  have he : z⁻¹*(1-((x:ℝ):ℂ)/z)⁻¹=(z-((x:ℝ):ℂ))⁻¹ := by
    have ht : 1-((x:ℝ):ℂ)/z≠0 := by
      intro h0
      apply hzx
      have h1 := sub_eq_zero.mp h0
      have h2 := (eq_div_iff hzn).mp h1
      linear_combination h2
    field_simp
  rw [← he]
  exact h

end UniformLanczos.ExteriorScalarSeries20261202
#print axioms UniformLanczos.ExteriorScalarSeries20261202.scalar_ratio
#print axioms UniformLanczos.ExteriorScalarSeries20261202.scalar_resolvent_series
