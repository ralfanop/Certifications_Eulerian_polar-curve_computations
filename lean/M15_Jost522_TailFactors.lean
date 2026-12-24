import M15_Jost522_L2Kernel
import M15_Jost522_WeightedMoment
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The actual oscillatory triangular factors of the outgoing Green kernel.
Their squared L² slice norms are bounded by |x| on the half-lines. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

def side (positive : Bool) (x : ℝ) : Prop :=
  if positive then 0 ≤ x else x < 0

instance (positive : Bool) (x : ℝ) : Decidable (side positive x) := by
  unfold side
  split <;> infer_instance

theorem side_measurable (positive : Bool) : MeasurableSet {x | side positive x} := by
  cases positive
  · exact measurableSet_Iio
  · exact measurableSet_Ici

def tailFactor (positive : Bool) (x s : ℝ) : ℂ :=
  if side positive x ∧ s ∈ Ioo 0 |x| then
    Complex.exp (Complex.I*((|x|-s : ℝ):ℂ))
  else 0

theorem tailFactor_meas (positive : Bool) :
    StronglyMeasurable (fun q : ℝ × ℝ => tailFactor positive q.1 q.2) := by
  have hset : MeasurableSet {q : ℝ × ℝ | side positive q.1 ∧ q.2 ∈ Ioo 0 |q.1|} :=
    (side_measurable positive).preimage measurable_fst |>.inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (continuous_abs.measurable.comp measurable_fst)))
  refine Measurable.stronglyMeasurable ?_
  exact Measurable.ite hset (by fun_prop) measurable_const

theorem tailFactor_sq (positive : Bool) (x s : ℝ) :
    ‖tailFactor positive x s‖^2 =
      if side positive x then (Ioo 0 |x|).indicator (fun _ => (1:ℝ)) s else 0 := by
  by_cases h : side positive x <;> by_cases hs : s ∈ Ioo 0 |x|
  all_goals simp [tailFactor,h,hs,Complex.norm_exp,Complex.mul_re]

theorem tailFactor_integrable_sq (positive : Bool) (x : ℝ) :
    Integrable (fun s => ‖tailFactor positive x s‖^2) volume := by
  simp_rw [tailFactor_sq]
  by_cases h : side positive x
  · simp only [h,if_true]
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioo]))
  · simp [h]

theorem tailFactor_row_mass (positive : Bool) (x : ℝ) :
    (∫ s, ‖tailFactor positive x s‖^2) = if side positive x then |x| else 0 := by
  simp_rw [tailFactor_sq]
  by_cases h : side positive x
  · simp only [h,if_true]
    rw [integral_indicator measurableSet_Ioo, integral_const]
    simp [Real.volume_Ioo, ENNReal.toReal_ofReal (abs_nonneg x)]
  · simp [h]

theorem tailFactor_mass_integrable (positive : Bool) (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν) :
    Integrable (fun x => ∫ s, ‖tailFactor positive x s‖^2) ν := by
  refine hm.mono' ((tailFactor_meas positive).norm.pow 2).integral_prod_right'.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [tailFactor_row_mass]
    by_cases h : side positive x <;> simp [h]

def tailKernel (positive : Bool) (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν) :
    L2Kernel ν (volume : Measure ℝ) :=
  L2Kernel.ofSquareIntegral (tailFactor positive) (tailFactor_meas positive)
    (tailFactor_integrable_sq positive) (tailFactor_mass_integrable positive ν hm)

def conjTailKernel (positive : Bool) (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν) :
    L2Kernel ν (volume : Measure ℝ) :=
  L2Kernel.ofSquareIntegral (fun x s => conj (tailFactor positive x s))
    (Complex.continuous_conj.comp_stronglyMeasurable (tailFactor_meas positive))
    (by simpa only [Complex.norm_conj] using tailFactor_integrable_sq positive)
    (by simpa only [Complex.norm_conj] using tailFactor_mass_integrable positive ν hm)

theorem tail_kernel_hs (positive : Bool) (ν : Measure ℝ)
    (hm : Integrable (fun x : ℝ => |x|) ν)
    {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo (volume : Measure ℝ))) :
    Summable (fun j => ‖(tailKernel positive ν hm).operator (b j)‖^2) ∧
    Summable (fun j => ‖(conjTailKernel positive ν hm).operator (b j)‖^2) :=
  ⟨(tailKernel positive ν hm).operator_hs b b.orthonormal,
    (conjTailKernel positive ν hm).operator_hs b b.orthonormal⟩

end M15.Jost522.Fredholm
