import M15_Jost540_StaticLimit

/-! The static Volterra limit as a single outgoing linear functional,
with an integrable dominating function and no finite-mass assumption. -/
noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace M15.Jost522.Fredholm.Eulerian
local notation "ω" => staticMassMeasure

def staticYBound (ξ : ℂ) : ℝ := ∑' n : ℕ, (‖ξ‖*staticTraceMass)^n/(n.factorial:ℝ)

theorem staticYBound_nonneg (ξ : ℂ) : 0 ≤ staticYBound ξ := by
  apply tsum_nonneg
  intro n
  exact div_nonneg (pow_nonneg (mul_nonneg (norm_nonneg _) staticTraceMass_nonneg) _) (by positivity)

theorem staticY_bound (ξ : ℂ) (x : ℝ) : ‖staticY ξ x‖ ≤ staticYBound ξ := by
  unfold staticY staticYBound
  exact (norm_tsum_le_tsum_norm (staticY_summable ξ x)).trans
    (Summable.tsum_le_tsum (fun n => staticY_term_bound ξ n x) (staticY_summable ξ x)
      (Real.summable_pow_div_factorial _))

theorem staticY_meas (ξ : ℂ) : StronglyMeasurable (staticY ξ) := by
  apply stronglyMeasurable_of_tendsto
    (f := fun n : ℕ => fun x => ∑ j ∈ Finset.range n, (-ξ)^j*(staticIter j x:ℂ)) atTop
  · intro n
    exact Finset.stronglyMeasurable_sum _ fun j _ => stronglyMeasurable_const.mul
      (Complex.continuous_ofReal.comp_stronglyMeasurable (staticIter_meas j))
  · rw [tendsto_pi_nhds]
    intro x
    exact (staticY_summable ξ x).of_norm.hasSum.tendsto_sum_nat

theorem staticY_response_integrable (ξ : ℂ) :
    Integrable (fun y => (staticJ y:ℂ)*staticY ξ y) ω :=
  (staticDiagonal_integrable.mul_const (staticYBound ξ)).mono'
    ((Complex.continuous_ofReal.comp_stronglyMeasurable staticJ_meas.stronglyMeasurable).mul
      (staticY_meas ξ)).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (staticJ_nonneg y)]
      exact mul_le_mul_of_nonneg_left (staticY_bound ξ y) (staticJ_nonneg y))

theorem static_response_limit (ξ : ℂ) :
    Tendsto (fun x => ∫ y, (staticGap x y:ℂ)*staticY ξ y ∂ω) atTop
      (𝓝 (∫ y, (staticJ y:ℂ)*staticY ξ y ∂ω)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y => staticJ y*staticYBound ξ)
  · exact Eventually.of_forall fun x =>
      ((Complex.continuous_ofReal.comp_stronglyMeasurable
        ((staticGap_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable)).mul
          (staticY_meas ξ)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => ae_of_all _ fun y => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (staticGap_nonneg x y)]
      exact mul_le_mul (staticGap_le x y) (staticY_bound ξ y) (norm_nonneg _) (staticJ_nonneg _)
  · exact staticDiagonal_integrable.mul_const _
  · exact ae_of_all _ fun y => (Complex.continuous_ofReal.continuousAt.tendsto.comp (staticGap_limit y)).mul_const _

theorem staticMinorDet_response (ξ : ℂ) :
    staticMinorDet ξ = 1-ξ*(∫ y, (staticJ y:ℂ)*staticY ξ y ∂ω) := by
  have h : Tendsto (staticY ξ) atTop (𝓝 (1-ξ*(∫ y, (staticJ y:ℂ)*staticY ξ y ∂ω))) := by
    have hd : Tendsto (fun x : ℝ => 1-ξ*(∫ y, (staticGap x y:ℂ)*staticY ξ y ∂ω)) atTop
        (𝓝 (1-ξ*(∫ y, (staticJ y:ℂ)*staticY ξ y ∂ω))) :=
      tendsto_const_nhds.sub ((static_response_limit ξ).const_mul ξ)
    exact hd.congr' (Eventually.of_forall fun x => (staticY_equation ξ x).symm)
  exact tendsto_nhds_unique (staticY_limit ξ) h

end M15.Jost522.Fredholm.Eulerian
