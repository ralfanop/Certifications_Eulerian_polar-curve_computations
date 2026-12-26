import M15_V590N_ThresholdLimit

noncomputable section
set_option maxHeartbeats 850000
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave

def thresholdNumerator (base : Profile) (σ : ℝ) (c : ℂ) (x y : ℝ) (q : ClosedWave) : ℂ :=
  -(rightData (-min x y) base σ c (-min x y) q *
    rightData (max x y) base σ c (max x y) q)

theorem thresholdNumerator_cont (base : Profile) (σ : ℝ) (c : ℂ) (x y : ℝ) :
    Continuous (thresholdNumerator base σ c x y) :=
  ((rightData_cont _ base σ c _).mul (rightData_cont _ base σ c _)).neg

theorem thresholdNumerator_matches (base : Profile) (σ : ℝ) (c : ℂ) (x y : ℝ) (w : UpperWave) :
    thresholdNumerator base σ c x y ⟨w.q,w.im_nonneg⟩ =
      -(leftJost w base σ c (min x y)*rightJost w base σ c (max x y)) := by
  unfold thresholdNumerator
  rw [rightData_agrees _ _ _ _ le_rfl,rightData_agrees _ _ _ _ le_rfl]
  rfl

def thresholdGreen (base : Profile) (σ : ℝ) (c : ℂ) (x y : ℝ) (q : ClosedWave) : ℂ :=
    thresholdNumerator base σ c x y q / thresholdW base σ c q

theorem thresholdGreen_continuousAt (base : Profile) (σ : ℝ) (c : ℂ) (x y : ℝ)
    (h : thresholdW base σ c zeroWave ≠ 0) :
    ContinuousAt (thresholdGreen base σ c x y) zeroWave :=
  (thresholdNumerator_cont base σ c x y).continuousAt.div
    (thresholdW_cont base σ c).continuousAt h

theorem thresholdGreen_matches (base : Profile) (σ : ℝ) (c : ℂ) (x y : ℝ) (w : UpperWave) :
    thresholdGreen base σ c x y ⟨w.q,w.im_nonneg⟩ =
      -(leftJost w base σ c (min x y)*rightJost w base σ c (max x y))/(2*I*w.q*determinant w base σ c) := by
  unfold thresholdGreen
  rw [thresholdNumerator_matches,thresholdW_matches]

theorem thresholdGreen_limit (base : Profile) (σ : ℝ) (c : ℂ) (x y : ℝ)
    (hW : thresholdW base σ c zeroWave ≠ 0) (q : ℕ → UpperWave)
    (h : Tendsto (fun j => (⟨(q j).q,(q j).im_nonneg⟩:ClosedWave)) atTop (𝓝 zeroWave)) :
    Tendsto (fun j => -(leftJost (q j) base σ c (min x y)*rightJost (q j) base σ c (max x y))/
        (2*I*(q j).q*determinant (q j) base σ c)) atTop (𝓝 (thresholdGreen base σ c x y zeroWave)) := by
  apply ((thresholdGreen_continuousAt base σ c x y hW).tendsto.comp h).congr'
  exact Eventually.of_forall fun j => thresholdGreen_matches base σ c x y (q j)

theorem thresholdW_zero_iff_center (base : Profile) (σ : ℝ) (c : ℂ) :
    thresholdW base σ c zeroWave = 0 ↔
      rightData 0 base σ c 0 zeroWave = 0 ∨ momentumData 0 base σ c 0 zeroWave = 0 := by
  unfold thresholdW
  rw [mul_eq_zero,mul_eq_zero]
  simp

end M15.Threshold
