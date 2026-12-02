import UniformLanczos.ExteriorScalarSeries20261202

noncomputable section
open Finset
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContourResolvent20261202
namespace UniformLanczos.ExteriorFiniteRemainder20261202

theorem finite_geometric_remainder (u : ℂ) (N : ℕ) :
    (1-u)*(∑ n ∈ range N,u^n)=1-u^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem exterior_scalar_remainder (z x : ℂ) (N : ℕ) (hz : z≠0) (hx : z-x≠0) :
    (z-x)⁻¹ - ∑ n ∈ range N,z⁻¹*(x/z)^n = (z-x)⁻¹*(x/z)^N := by
  rw [← Finset.mul_sum]
  have h := finite_geometric_remainder (x/z) N
  apply (mul_left_cancel₀ hx)
  field_simp [hz,hx] at h ⊢
  linear_combination -h

theorem uniform_scalar_remainder (z : ℂ) (hz : 1/2 < ‖z‖) (N : ℕ)
    (x : supportInterval) :
    ‖(z-((x:ℝ):ℂ))⁻¹ - ∑ n ∈ range N,z⁻¹*(((x:ℝ):ℂ)/z)^n‖ ≤
      (‖z‖-1/2)⁻¹*((1/2:ℝ)/‖z‖)^N := by
  have hp : 0<‖z‖ := by linarith
  have hzn : z≠0 := norm_pos_iff.mp hp
  have hs := separation_exterior_disk z
  have hzx := separated_ne z (‖z‖-1/2) (sub_pos.mpr hz) hs x
  rw [exterior_scalar_remainder z _ N hzn hzx,norm_mul,norm_inv,norm_pow,norm_div,Complex.norm_real]
  have h1 := (inv_le_inv₀ ((sub_pos.mpr hz).trans_le (hs x)) (sub_pos.mpr hz)).mpr (hs x)
  have h2 := div_le_div_of_nonneg_right (coordinate_bound x) hp.le
  exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 N) (pow_nonneg (div_nonneg (norm_nonneg _) hp.le) _) (inv_nonneg.mpr (sub_pos.mpr hz).le)

end UniformLanczos.ExteriorFiniteRemainder20261202
#print axioms UniformLanczos.ExteriorFiniteRemainder20261202.finite_geometric_remainder
#print axioms UniformLanczos.ExteriorFiniteRemainder20261202.exterior_scalar_remainder
#print axioms UniformLanczos.ExteriorFiniteRemainder20261202.uniform_scalar_remainder
