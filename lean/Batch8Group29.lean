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

/- Historical source: HankelVariational.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Finset
namespace M15.Semantic504Batch8.HankelVariational
variable {ι : Type*} [Fintype ι]
def pairing (K : ι → ι → ℝ) (x y : ι → ℝ) :=
  ∑ i, ∑ j, x i*K i j*y j
theorem quadratic_split (K : ι → ι → ℝ) (x y : ι → ℝ) :
    pairing K (fun i => x i+y i) (fun i => x i+y i)=
    pairing K x x+pairing K x y+pairing K y x+pairing K y y := by
  unfold pairing
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  ring
theorem endpoint_minimizer (K : ι → ι → ℝ) (w p : ι → ℝ) (t : ℝ)
    (hs : ∀ i j, K i j=K j i)
    (hp : ∑ i, p i=1) (hw : ∑ i, w i=1)
    (hKw : ∀ i, ∑ j, K i j*w j=t)
    (hpos : ∀ q, 0 ≤ pairing K q q) :
    pairing K w w ≤ pairing K p p := by
  let q := fun i => p i-w i
  have hq : ∑ i,q i=0 := by simp [q,Finset.sum_sub_distrib,hp,hw]
  have hright : pairing K q w=0 := by
    unfold pairing
    simp only [mul_assoc,← Finset.mul_sum,hKw,← Finset.sum_mul,hq,zero_mul]
  have hleft : pairing K w q=pairing K q w := by
    unfold pairing
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j i]
    ring
  have he : (fun i => w i+q i)=p := by funext i; dsimp [q]; ring
  have h := quadratic_split K w q
  rw [he,hleft,hright] at h
  linarith [hpos q]
theorem scale_bound (a m v : ℝ) (hv : 0 ≤ v) :
    a^2 ≤ a^2+m^2*v := by nlinarith [mul_nonneg (sq_nonneg m) hv]
theorem weight_lower (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    x*(1-x) ≤ x*Real.log (1/x) := by
  rw [one_div,Real.log_inv]
  have h := Real.log_le_sub_one_of_pos hx
  exact mul_le_mul_of_nonneg_left (by linarith) hx.le
theorem weight_upper (x : ℝ) (hx : 0 < x) :
    x*Real.log (1/x) ≤ 1-x := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  have hm := mul_le_mul_of_nonneg_left h hx.le
  have he : x*(1/x-1)=1-x := by field_simp [hx.ne'] <;> ring
  rwa [he] at hm
theorem weight_order (x p : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    x*(1-x)*p^2 ≤ x*Real.log (1/x)*p^2 ∧
    x*Real.log (1/x)*p^2 ≤ (1-x)*p^2 :=
  ⟨mul_le_mul_of_nonneg_right (weight_lower x hx hx1) (sq_nonneg p),
   mul_le_mul_of_nonneg_right (weight_upper x hx) (sq_nonneg p)⟩
end M15.Semantic504Batch8.HankelVariational

#print axioms M15.Semantic504Batch8.HankelVariational.quadratic_split
#print axioms M15.Semantic504Batch8.HankelVariational.endpoint_minimizer
#print axioms M15.Semantic504Batch8.HankelVariational.scale_bound
#print axioms M15.Semantic504Batch8.HankelVariational.weight_lower
#print axioms M15.Semantic504Batch8.HankelVariational.weight_upper
#print axioms M15.Semantic504Batch8.HankelVariational.weight_order
