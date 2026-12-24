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


/- Replayed historical module GravRootsPeriodsContact20261201.lean; source-specific matching recorded separately. -/

/-! M15 §§11.3–11.5: actual real roots on the physical interval,
special Beta factors, and the unique global minimum of the dilation
contact polynomial. Period substitutions, dominated convergence,
and scheme-level identification remain separate. -/

noncomputable section
open Set MeasureTheory
namespace M15.Semantic502Batch7.GravRootsPeriodsContact20261201

def P (x c : ℝ) : ℝ := x^3-x^2+c

theorem polynomial_continuous (c : ℝ) : Continuous (fun x => P x c) := by
  unfold P
  fun_prop

theorem negative_root (c : ℝ) (hc : 0 < c) (hc' : c < 4/27) :
    ∃ x : ℝ, x < 0 ∧ P x c = 0 := by
  have hleft : P (-1) c < 0 := by unfold P; nlinarith
  have hright : 0 < P 0 c := by simpa [P] using hc
  have hmem : (0 : ℝ) ∈ Icc (P (-1) c) (P 0 c) :=
    ⟨hleft.le,hright.le⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc
    (a := (-1:ℝ)) (b := 0) (by norm_num) (polynomial_continuous c).continuousOn hmem
  refine ⟨x,lt_of_le_of_ne hx.2 ?_,he⟩
  intro h
  rw [h] at he
  exact hright.ne' he

theorem middle_root (c : ℝ) (hc : 0 < c) (hc' : c < 4/27) :
    ∃ x : ℝ, 0 < x ∧ x < 2/3 ∧ P x c = 0 := by
  have hleft : 0 < P 0 c := by simpa [P] using hc
  have hright : P (2/3) c < 0 := by unfold P; nlinarith
  have hmem : (0 : ℝ) ∈ Icc (P (2/3) c) (P 0 c) :=
    ⟨hright.le,hleft.le⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc'
    (a := (0:ℝ)) (b := 2/3) (by norm_num) (polynomial_continuous c).continuousOn hmem
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,he⟩
  · intro h
    rw [← h] at he
    exact hleft.ne' he
  · intro h
    rw [h] at he
    exact hright.ne he

theorem exterior_root (c : ℝ) (hc : 0 < c) (hc' : c < 4/27) :
    ∃ x : ℝ, 2/3 < x ∧ x < 1 ∧ P x c = 0 := by
  have hleft : P (2/3) c < 0 := by unfold P; nlinarith
  have hright : 0 < P 1 c := by simpa [P] using hc
  have hmem : (0 : ℝ) ∈ Icc (P (2/3) c) (P 1 c) :=
    ⟨hleft.le,hright.le⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc
    (a := (2/3:ℝ)) (b := 1) (by norm_num) (polynomial_continuous c).continuousOn hmem
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,he⟩
  · intro h
    rw [← h] at he
    exact hleft.ne he
  · intro h
    rw [h] at he
    exact hright.ne' he

theorem three_distinct_physical_roots (c : ℝ) (hc : 0 < c) (hc' : c < 4/27) :
    ∃ x0 xm xp : ℝ, x0 < 0 ∧ 0 < xm ∧ xm < 2/3 ∧ 2/3 < xp ∧ xp < 1 ∧
      P x0 c=0 ∧ P xm c=0 ∧ P xp c=0 := by
  obtain ⟨x0,h0,e0⟩ := negative_root c hc hc'
  obtain ⟨xm,hm,hm',em⟩ := middle_root c hc hc'
  obtain ⟨xp,hp,hp',ep⟩ := exterior_root c hc hc'
  exact ⟨x0,xm,xp,h0,hm,hm',hp,hp',e0,em,ep⟩

theorem modular_minimum (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    1728 ≤ 432/(s*(1-s)) := by
  apply (le_div_iff₀ (mul_pos hs (by linarith))).2
  nlinarith [sq_nonneg (s-1/2)]

theorem modular_minimum_iff (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    432/(s*(1-s))=1728 ↔ s=1/2 := by
  constructor
  · intro h
    have he := (div_eq_iff (mul_ne_zero hs.ne' (by linarith : 1-s ≠ 0))).1 h
    have hsq : (s-1/2)^2=0 := by nlinarith
    have hz : s-1/2=0 := by nlinarith
    exact sub_eq_zero.mp hz
  · rintro rfl
    norm_num

theorem contact_global_minimum (u : ℝ) :
    1/32 ≤ u^6+(1-u)^6 := by
  have he : u^6+(1-u)^6-1/32 =
      ((2*u-1)^2*((2*u-1)^4+15*(2*u-1)^2+15))/32 := by ring
  have hn : 0 ≤ ((2*u-1)^2*((2*u-1)^4+15*(2*u-1)^2+15))/32 := by positivity
  linarith

theorem contact_minimum_unique (u : ℝ) :
    u^6+(1-u)^6=1/32 ↔ u=1/2 := by
  constructor
  · intro h
    have he : u^6+(1-u)^6-1/32 =
        ((2*u-1)^2*((2*u-1)^4+15*(2*u-1)^2+15))/32 := by ring
    have hp : 0 < (2*u-1)^4+15*(2*u-1)^2+15 := by positivity
    have hz : (2*u-1)^2*((2*u-1)^4+15*(2*u-1)^2+15)=0 := by linarith
    have hs := (mul_eq_zero.mp hz).resolve_right hp.ne'
    have ht : 2*u-1=0 := by nlinarith
    linarith
  · rintro rfl
    norm_num

theorem unique_positive_contact_scale (h : ℝ) (hh : 0 < h)
    (he : h^3/32=432) : h=24 := by
  have hprod : (h-24)*(h^2+24*h+576)=0 := by nlinarith
  have hp : 0 < h^2+24*h+576 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hp.ne')

end M15.Semantic502Batch7.GravRootsPeriodsContact20261201

#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.polynomial_continuous
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.negative_root
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.middle_root
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.exterior_root
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.three_distinct_physical_roots
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.modular_minimum
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.modular_minimum_iff
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.contact_global_minimum
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.contact_minimum_unique
#print axioms M15.Semantic502Batch7.GravRootsPeriodsContact20261201.unique_positive_contact_scale
