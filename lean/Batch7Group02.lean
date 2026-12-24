import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500


/- Replayed historical module EBPhaseDerivative.lean; source-specific matching recorded separately. -/
noncomputable section
namespace M15.Semantic502Batch7.EBPhaseDerivative
def psi (x : ℝ) := Real.pi-2*Real.arctan x
theorem psi_derivative (x : ℝ) : HasDerivAt psi (-2/(1+x^2)) x := by
  unfold psi
  convert (hasDerivAt_const x Real.pi).sub ((Real.hasDerivAt_arctan x).const_mul 2) using 1
  ring
def phaseTerm (b j e : ℝ) := -Real.arctan (2*b*e/(j^2+b^2-e^2))
theorem phase_derivative_zero (b j : ℝ) (hj : 0 < j) :
    HasDerivAt (phaseTerm b j) (-2*b/(j^2+b^2)) 0 := by
  have h : j^2+b^2 ≠ 0 := by positivity
  have hn := (hasDerivAt_id (0:ℝ)).const_mul (2*b)
  have hd := (hasDerivAt_const (0:ℝ) (j^2+b^2)).sub ((hasDerivAt_id (0:ℝ)).pow 2)
  have hq := hn.div hd (by simpa using h)
  have hh := ((Real.hasDerivAt_arctan _).comp 0 hq).neg
  convert hh using 1
  simp [Function.comp_def]
  field_simp [h] <;> ring
theorem phase_zero_beta (j e : ℝ) : phaseTerm 0 j e=0 := by simp [phaseTerm]
theorem denominator_real (b e j : ℝ) :
    (((j:ℂ)^2+((b:ℂ)+(e:ℂ)*Complex.I)^2)).re=j^2+b^2-e^2 := by
  simp [pow_two,Complex.add_re,Complex.mul_re,Complex.mul_im]
  ring
theorem numerator_imag (b e j : ℝ) :
    (((j:ℂ)^2+((b:ℂ)+(e:ℂ)*Complex.I)^2)).im=2*b*e := by
  simp [pow_two,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring
end M15.Semantic502Batch7.EBPhaseDerivative

#print axioms M15.Semantic502Batch7.EBPhaseDerivative.psi_derivative
#print axioms M15.Semantic502Batch7.EBPhaseDerivative.phase_derivative_zero
#print axioms M15.Semantic502Batch7.EBPhaseDerivative.phase_zero_beta
#print axioms M15.Semantic502Batch7.EBPhaseDerivative.denominator_real
#print axioms M15.Semantic502Batch7.EBPhaseDerivative.numerator_imag

/- Replayed historical module EBPhaseStrip.lean; source-specific matching recorded separately. -/
noncomputable section
namespace M15.Semantic502Batch7.EBPhaseStrip
def psi (x : ℝ) := Real.pi-2*Real.arctan x
theorem psi_pos (x : ℝ) : 0 < psi x := by
  unfold psi
  linarith [Real.arctan_lt_pi_div_two x]
theorem psi_lt (x : ℝ) : psi x < 2*Real.pi := by
  unfold psi
  linarith [Real.neg_pi_div_two_lt_arctan x]
theorem psi_surj (y : ℝ) (h0 : 0 < y) (h1 : y < 2*Real.pi) :
    ∃ x : ℝ, psi x=y := by
  refine ⟨Real.tan ((Real.pi-y)/2),?_⟩
  unfold psi
  rw [Real.arctan_tan (by linarith) (by linarith)]
  ring
theorem phase_uniform_iff (a : ℝ) (ha : 0 ≤ a) :
    (∃ e : ℝ, 0 < e ∧ ∀ x, a*psi x ≤ Real.pi-e) ↔ a < 1/2 := by
  constructor
  · rintro ⟨e,he,h⟩
    by_contra! hn
    have hpi := Real.pi_pos
    let t := min Real.pi (e/(a+1))
    have ht : 0 < t := lt_min hpi (div_pos he (by linarith))
    have ht' : t ≤ Real.pi := min_le_left _ _
    have hb : t ≤ e/(a+1) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < a+1 by linarith)).mp hb
    obtain ⟨x,hx⟩ := psi_surj (2*Real.pi-t) (by linarith) (by linarith)
    have hh := h x
    rw [hx] at hh
    have hpos := mul_nonneg (sub_nonneg.mpr hn) hpi.le
    nlinarith
  · intro h
    refine ⟨Real.pi-2*a*Real.pi, ?_,fun x => ?_⟩
    · nlinarith [mul_pos (sub_pos.mpr h) Real.pi_pos]
    · nlinarith [mul_le_mul_of_nonneg_left (psi_lt x).le ha]
theorem ks_strip (eta : ℝ) :
    (∃ e : ℝ, 0 < e ∧ ∀ x, 4*|eta| * psi x ≤ Real.pi-e) ↔ |eta| < 1/8 := by
  rw [phase_uniform_iff (4*|eta|) (by positivity)]
  constructor <;> intro h <;> linarith
theorem maxwell_strip (eta : ℝ) :
    (∃ e : ℝ, 0 < e ∧ ∀ x, 2*|eta| * psi x ≤ Real.pi-e) ↔ |eta| < 1/4 := by
  rw [phase_uniform_iff (2*|eta|) (by positivity)]
  constructor <;> intro h <;> linarith
theorem endpoint_strict (x : ℝ) : (1/2:ℝ)*psi x < Real.pi := by
  linarith [psi_lt x]
end M15.Semantic502Batch7.EBPhaseStrip

#print axioms M15.Semantic502Batch7.EBPhaseStrip.psi_pos
#print axioms M15.Semantic502Batch7.EBPhaseStrip.psi_lt
#print axioms M15.Semantic502Batch7.EBPhaseStrip.psi_surj
#print axioms M15.Semantic502Batch7.EBPhaseStrip.phase_uniform_iff
#print axioms M15.Semantic502Batch7.EBPhaseStrip.ks_strip
#print axioms M15.Semantic502Batch7.EBPhaseStrip.maxwell_strip
#print axioms M15.Semantic502Batch7.EBPhaseStrip.endpoint_strict
