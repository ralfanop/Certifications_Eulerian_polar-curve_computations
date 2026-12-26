import M15_V574E_Tails

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave
variable (k : UpperWave)
def tailFactor (positive : Bool) (x s : ℝ) : ℂ :=
  if side positive x ∧ s ∈ Ioo 0 |x| then
    Complex.exp ((Complex.I*k.q)*((|x|-s : ℝ):ℂ))
  else 0

theorem tailFactor_meas (positive : Bool) :
    StronglyMeasurable (fun q : ℝ × ℝ => (tailFactor k) positive q.1 q.2) := by
  have hset : MeasurableSet {q : ℝ × ℝ | side positive q.1 ∧ q.2 ∈ Ioo 0 |q.1|} :=
    (side_measurable positive).preimage measurable_fst |>.inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (continuous_abs.measurable.comp measurable_fst)))
  refine Measurable.stronglyMeasurable ?_
  exact Measurable.ite hset (by fun_prop) measurable_const

theorem tailFactor_norm_le (positive : Bool) (x s : ℝ) :
    ‖(tailFactor k) positive x s‖ ≤ (Ioo 0 |x|).indicator (fun _ => (1:ℝ)) s := by
  by_cases hx : side positive x <;> by_cases hs : s ∈ Ioo 0 |x|
  · simp only [tailFactor,hx,hs,and_self,if_true,indicator_of_mem hs]
    change ‖expPhase (Complex.I*k.q) (|x|-s)‖ ≤ 1
    rw [phase_norm_formula,← Real.exp_zero,Real.exp_le_exp]
    nlinarith [mul_nonneg k.im_nonneg (sub_nonneg.mpr hs.2.le)]
  all_goals simp [tailFactor,hx,hs]

theorem tailFactor_sq_le (positive : Bool) (x s : ℝ) :
    ‖(tailFactor k) positive x s‖^2 ≤ (Ioo 0 |x|).indicator (fun _ => (1:ℝ)) s := by
  have h := (tailFactor_norm_le k) positive x s
  by_cases hs : s ∈ Ioo 0 |x|
  · rw [indicator_of_mem hs] at h ⊢
    nlinarith [norm_nonneg ((tailFactor k) positive x s)]
  · rw [indicator_of_not_mem hs] at h ⊢
    have he := le_antisymm h (norm_nonneg _)
    rw [he]; norm_num

theorem tailFactor_integrable_sq (positive : Bool) (x : ℝ) :
    Integrable (fun s => ‖(tailFactor k) positive x s‖^2) volume := by
  have hi : Integrable ((Ioo 0 |x|).indicator (fun _ => (1:ℝ))) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioo]))
  apply hi.mono' ?_ (ae_of_all _ fun s => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact tailFactor_sq_le k positive x s)
  exact ((((tailFactor_meas k) positive).comp_measurable (measurable_const.prodMk measurable_id)).norm.pow 2).aestronglyMeasurable

theorem tailFactor_row_mass_le (positive : Bool) (x : ℝ) :
    (∫ s, ‖(tailFactor k) positive x s‖^2) ≤ |x| := by
  have hi : Integrable ((Ioo 0 |x|).indicator (fun _ => (1:ℝ))) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioo]))
  calc
    _ ≤ ∫ s, (Ioo 0 |x|).indicator (fun _ => (1:ℝ)) s :=
      integral_mono ((tailFactor_integrable_sq k) positive x) hi ((tailFactor_sq_le k) positive x)
    _ = _ := by rw [integral_indicator measurableSet_Ioo,integral_const]; simp [Real.volume_Ioo, ENNReal.toReal_ofReal (abs_nonneg x)]

theorem tailFactor_mass_integrable (positive : Bool) (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν) :
    Integrable (fun x => ∫ s, ‖(tailFactor k) positive x s‖^2) ν := by
  refine hm.mono' (((tailFactor_meas k) positive).norm.pow 2).integral_prod_right'.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (tailFactor_row_mass_le k) positive x

def tailKernel (positive : Bool) (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν) :
    L2Kernel ν (volume : Measure ℝ) :=
  L2Kernel.ofSquareIntegral ((tailFactor k) positive) ((tailFactor_meas k) positive)
    ((tailFactor_integrable_sq k) positive) ((tailFactor_mass_integrable k) positive ν hm)

def conjTailKernel (positive : Bool) (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν) :
    L2Kernel ν (volume : Measure ℝ) :=
  L2Kernel.ofSquareIntegral (fun x s => conj ((tailFactor k) positive x s))
    (Complex.continuous_conj.comp_stronglyMeasurable ((tailFactor_meas k) positive))
    (by simpa only [Complex.norm_conj] using (tailFactor_integrable_sq k) positive)
    (by simpa only [Complex.norm_conj] using (tailFactor_mass_integrable k) positive ν hm)

theorem tail_kernel_hs (positive : Bool) (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν)
    {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo (volume : Measure ℝ))) :
    Summable (fun j => ‖((tailKernel k) positive ν hm).operator (b j)‖^2) ∧
    Summable (fun j => ‖((conjTailKernel k) positive ν hm).operator (b j)‖^2) :=
  ⟨((tailKernel k) positive ν hm).operator_hs b b.orthonormal,
    ((conjTailKernel k) positive ν hm).operator_hs b b.orthonormal⟩

end M15.Jost522.Fredholm.ComplexWave
