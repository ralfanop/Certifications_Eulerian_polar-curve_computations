import M15_V574E_VolterraChains

/-! Complex-frequency upper-half-plane continuation. The normalized kernel
uses i/2; the physical factor 1/q is in the multiplier. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave

variable (k : UpperWave)

variable (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ)
variable (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)

def volterraSolution (x : ℝ) : ℂ := ∑' n, (volterraIter k) ν U n x
include hU hC

theorem volterraIter_norm_summable (x : ℝ) :
    Summable (fun n => ‖(volterraIter k) ν U n x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (volterraIter_bound k) ν U hU C hC n x)
    (Real.summable_pow_div_factorial (C*ν.real univ))

theorem solution_integral_tsum (g : ℝ → ℂ) (hg : StronglyMeasurable g) (K : ℝ)
    (hK : ∀ y, ‖g y‖ ≤ K) :
    ∫ y, g y * (volterraSolution k) ν U y ∂ν =
      ∑' n, ∫ y, g y*(volterraIter k) ν U n y ∂ν := by
  have hK0 : 0 ≤ K := (norm_nonneg (g 0)).trans (hK 0)
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  let a := fun n : ℕ => (C*ν.real univ)^n/(n.factorial : ℝ)
  have ha0 (n) : 0 ≤ a n := by unfold a; positivity
  have hb (n : ℕ) (y : ℝ) : ‖g y * (volterraIter k) ν U n y‖ ≤ K*a n := by
    rw [norm_mul]
    exact mul_le_mul (hK y) ((volterraIter_bound k) ν U hU C hC n y) (norm_nonneg _) hK0
  have hi (n : ℕ) : Integrable (fun y => g y * (volterraIter k) ν U n y) ν :=
    (integrable_const (K*a n)).mono' (hg.mul ((volterraIter_meas k) ν U hU C hC n)).aestronglyMeasurable
      (ae_of_all _ (hb n))
  have hs : Summable (fun n => ∫ y, ‖g y * (volterraIter k) ν U n y‖ ∂ν) := by
    have hh := ((Real.summable_pow_div_factorial (C*ν.real univ)).mul_left K).mul_right (ν.real univ)
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ hh
    intro n
    calc
      _ ≤ ∫ _y, K*a n ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_const _) (ae_of_all _ (hb n))
      _ = K*a n*ν.real univ := by rw [integral_const,smul_eq_mul,mul_comm]
  rw [(integral_tsum_of_summable_integral_norm hi hs)]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold volterraSolution
  exact (tsum_mul_left).symm

theorem volterraSolution_equation (x : ℝ) :
    (volterraSolution k) ν U x =
      1 + ∫ y, (gapKernel k) x y*U y*(volterraSolution k) ν U y ∂ν := by
  have hg : StronglyMeasurable (fun y => (gapKernel k) x y*U y) :=
    (((gapKernel_cont k).comp (continuous_const.prodMk continuous_id)).mul hU).stronglyMeasurable
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  have hb (y : ℝ) : ‖(gapKernel k) x y*U y‖ ≤ C := by
    rw [norm_mul]
    calc
      _ ≤ 1*C := mul_le_mul ((gapKernel_norm k) _ _) (hC _) (norm_nonneg _) zero_le_one
      _ = C := one_mul _
  rw [(solution_integral_tsum k) ν U hU C hC _ hg C hb]
  unfold volterraSolution
  rw [((volterraIter_norm_summable k) ν U hU C hC x).of_norm.tsum_eq_zero_add]
  simp only [volterraIter]

end M15.Jost522.Fredholm.ComplexWave
