import M15_Jost522_VolterraUnique

/-! Uniform boundedness, uniqueness amongst bounded strongly measurable
solutions, and the normalized outgoing right boundary condition. -/
noncomputable section
open MeasureTheory Set Filter Topology BigOperators
namespace M15.Jost522.Fredholm

variable (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ)
variable (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
include hU hC

theorem volterraSolution_bound (x : ℝ) :
    ‖volterraSolution ν U x‖ ≤ ∑' n : ℕ, (C*ν.real univ)^n/(n.factorial : ℝ) := by
  unfold volterraSolution
  exact (norm_tsum_le_tsum_norm (volterraIter_norm_summable ν U hU C hC x)).trans
    (Summable.tsum_le_tsum (fun n => volterraIter_bound ν U hU C hC n x)
      (volterraIter_norm_summable ν U hU C hC x)
      (Real.summable_pow_div_factorial _))

theorem volterraSolution_meas : StronglyMeasurable (volterraSolution ν U) := by
  apply stronglyMeasurable_of_tendsto (f := fun n : ℕ => fun x => ∑ j ∈ Finset.range n, volterraIter ν U j x) atTop
  · intro n
    exact Finset.stronglyMeasurable_sum _ fun j _ => volterraIter_meas ν U hU C hC j
  · rw [tendsto_pi_nhds]
    intro x
    exact (volterraIter_norm_summable ν U hU C hC x).of_norm.hasSum.tendsto_sum_nat

theorem solution_unique (g : ℝ → ℂ) (hg : StronglyMeasurable g)
    (K : ℝ) (hK : ∀ y, ‖g y‖ ≤ K)
    (he : ∀ x, g x = 1 + ∫ y, gapKernel x y*U y*g y ∂ν) :
    g = volterraSolution ν U := by
  let d := fun x => g x - volterraSolution ν U x
  let B := ∑' n : ℕ, (C*ν.real univ)^n/(n.factorial : ℝ)
  have hd : StronglyMeasurable d := hg.sub (volterraSolution_meas ν U hU C hC)
  have hb (x : ℝ) : ‖d x‖ ≤ K+B :=
    (norm_sub_le _ _).trans (add_le_add (hK x) (volterraSolution_bound ν U hU C hC x))
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  have hi (p : ℝ → ℂ) (hp : StronglyMeasurable p) (L : ℝ) (hL : ∀ y, ‖p y‖ ≤ L)
      (x : ℝ) : Integrable (fun y => gapKernel x y*U y*p y) ν := by
    apply (integrable_const (C*L)).mono'
    · exact (((gapKernel_cont.comp (continuous_const.prodMk continuous_id)).mul hU).stronglyMeasurable.mul hp).aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        rw [norm_mul,norm_mul]
        calc
          _ ≤ (1*C)*L := mul_le_mul (mul_le_mul (gapKernel_norm _ _) (hC y) (norm_nonneg _) zero_le_one)
            (hL y) (norm_nonneg _) (by positivity)
          _ = C*L := by ring
  have hde (x : ℝ) : d x = ∫ y, gapKernel x y*U y*d y ∂ν := by
    unfold d
    rw [he x,volterraSolution_equation ν U hU C hC x]
    rw [show (fun y => gapKernel x y*U y*(g y-volterraSolution ν U y)) =
      (fun y => gapKernel x y*U y*g y - gapKernel x y*U y*volterraSolution ν U y)
        from funext fun y => by rw [mul_sub]]
    rw [integral_sub (hi g hg K hK x) (hi _ (volterraSolution_meas ν U hU C hC) B
      (volterraSolution_bound ν U hU C hC) x)]
    ring
  have hz := homogeneous_zero ν U d hU hd C (K+B) hC hb hde
  funext x
  exact sub_eq_zero.mp (congrFun hz x)

omit hU hC in
theorem measure_tail_zero : Tendsto (fun x : ℝ => ν.real (Ioi x)) atTop (𝓝 0) := by
  have he : (⋂ x : ℝ, Ioi x) = ∅ := by
    ext y
    simp only [mem_iInter,mem_Ioi,mem_empty_iff_false,iff_false]
    exact fun h => (lt_irrefl y) (h y)
  have ht := tendsto_measure_iInter_atTop (μ := ν) (s := fun x : ℝ => Ioi x)
    (fun _ => measurableSet_Ioi.nullMeasurableSet) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0,(measure_lt_top ν _).ne⟩
  rw [he,measure_empty] at ht
  exact (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp ht

theorem volterraSolution_normalized : Tendsto (volterraSolution ν U) atTop (𝓝 1) := by
  let B := ∑' n : ℕ, (C*ν.real univ)^n/(n.factorial : ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun x : ℝ => (C*B)*ν.real (Ioi x)) (fun _ => norm_nonneg _) ?_ ?_
  · intro x
    have he : (∫ y, gapKernel x y*U y*volterraSolution ν U y ∂ν) =
        ∫ y in Ioi x, gapKernel x y*U y*volterraSolution ν U y ∂ν := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ Ioi x
      · rw [indicator_of_mem hy]
      · rw [indicator_of_not_mem hy,gapKernel_below (le_of_not_gt hy),zero_mul,zero_mul]
    rw [volterraSolution_equation ν U hU C hC x,add_sub_cancel_left,he]
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro y _
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (1*C)*B := mul_le_mul (mul_le_mul (gapKernel_norm _ _) (hC y) (norm_nonneg _) zero_le_one)
        (volterraSolution_bound ν U hU C hC y) (norm_nonneg _) (by positivity)
      _ = C*B := by ring
  · simpa only [mul_zero] using (measure_tail_zero ν).const_mul (C*B)

end M15.Jost522.Fredholm
