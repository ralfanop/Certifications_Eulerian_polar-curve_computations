import M15_V607M_LogLayerUniqueness

/-! Separating radial sectors requires more than inverse-log
asymptotic uniqueness: a nonzero radial exponential is invisible at
every inverse-log order. The distinction is made explicitly. -/
noncomputable section
set_option maxHeartbeats 500000
open Filter Topology Complex Polynomial
namespace M15.Threshold

theorem radial_exponential_log_flat {a : ℝ} (ha : 0<a) (N : ℕ) :
    Tendsto (fun ell : ℝ => ell^N*‖(Real.exp (-a*ell):ℂ)‖) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N:ℝ) a ha
  convert h using 1
  ext ell
  rw [Real.rpow_natCast,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem logLayers_add_radial_exponential {f : ℝ→ℂ} {P : ℕ→ℂ[X]}
    (h : HasLogLayers f P) {a : ℝ} (ha : 0<a) :
    HasLogLayers (fun ell => f ell+(Real.exp (-a*ell):ℂ)) P := by
  intro N
  have H := (h N).add (radial_exponential_log_flat ha N)
  simp only [add_zero] at H
  refine squeeze_zero' ?_ ?_ H
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
    positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg he _)
  rw [show f ell+(Real.exp (-a*ell):ℂ)-logLayerSum P N ell=
    (f ell-logLayerSum P N ell)+(Real.exp (-a*ell):ℂ) by ring]
  exact norm_add_le _ _

theorem radial_exponential_nonzero (a ell : ℝ) :
    (Real.exp (-a*ell):ℂ)≠0 := by exact_mod_cast (Real.exp_pos _).ne'

end M15.Threshold
