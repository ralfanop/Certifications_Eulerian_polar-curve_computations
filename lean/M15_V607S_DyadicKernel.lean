import M15_V607S_DyadicOperator
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem all_regular_sheets_actual_kernel_dyadic (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (m : ℕ) :
    ∀ j : ℤ, g.W c (deck j ζ)≠0 → ∀ f : WeightedL2 (g.coreWeight c R),
      let w := deck j ζ
      ((fun x => g.projectiveOp c R w f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
        fun x => ∫ y, g.green c x y w*f y) ∧
      ‖g.projectiveOp c R w f-g.dyadicOp c R w m f‖≤(1/2:ℝ)^m*‖f‖ := by
  intro j hw f
  dsimp only
  have he' : ‖energy (deck j ζ)‖≤R/4 := by simpa only [energy,deck_exp] using he
  have hm : energy (deck j ζ) ∈ Metric.ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  refine ⟨g.projectiveOp_ae c R hm hw f,?_⟩
  rw [← ContinuousLinearMap.sub_apply]
  exact (ContinuousLinearMap.le_opNorm (g.projectiveOp c R (deck j ζ)-g.dyadicOp c R (deck j ζ) m) f).trans
    (mul_le_mul_of_nonneg_right (g.dyadic_operator_accuracy c R hR _ he' hw m) (norm_nonneg f))

end M15.Normalized.ComplexGeometry.LogGeometry
