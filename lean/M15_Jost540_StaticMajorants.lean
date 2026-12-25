import M15_Jost540_StaticTraceBound

/-! Explicit analytic exponential majorants, using the proved trace
bound rather than a postulated coefficient estimate. -/
noncomputable section
namespace M15.Jost522.Fredholm.Eulerian

theorem staticCoeff_eight (n : ℕ) :
    ‖staticCoeff n‖ ≤ 8^(n+1)/((n+1).factorial:ℝ) := by
  exact (staticCoeff_norm_bound n).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ staticTraceMass_nonneg staticTraceMass_le_eight _) (by positivity))

theorem staticYBound_exp (ξ : ℂ) : staticYBound ξ = Real.exp (‖ξ‖*staticTraceMass) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rfl

theorem staticY_exp_eight (ξ : ℂ) (x : ℝ) : ‖staticY ξ x‖ ≤ Real.exp (8*‖ξ‖) := by
  apply (staticY_bound ξ x).trans
  rw [staticYBound_exp,Real.exp_le_exp,mul_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left staticTraceMass_le_eight (norm_nonneg _)

theorem staticMinorDet_exp_eight (ξ : ℂ) : ‖staticMinorDet ξ‖ ≤ Real.exp (8*‖ξ‖) := by
  have he : Filter.Tendsto (fun x => ‖staticY ξ x‖) Filter.atTop (nhds ‖staticMinorDet ξ‖) :=
    (continuous_norm.continuousAt.tendsto.comp (staticY_limit ξ))
  exact le_of_tendsto he (Filter.Eventually.of_forall (staticY_exp_eight ξ))

end M15.Jost522.Fredholm.Eulerian
