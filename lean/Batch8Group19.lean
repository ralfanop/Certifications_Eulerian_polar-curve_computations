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

/- Historical source: EWScalarTensorEnd.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter Set
open scoped Topology
namespace M15.Semantic504Batch8.EWScalarTensorEnd

-- Corollary ew-st-threshold: use the scaled limits from ew-end-rsecond
-- and ew-st-D-end to deduce the normalized kinetic asymptotic.
theorem scaled_kinetic_limit (a j : ℝ) (R V D Dp : ℝ → ℝ)
    (hV : Tendsto (fun x => R x^4*V x) atTop (𝓝 (a^2/j^2)))
    (hDp : Tendsto (fun x => R x^4*Dp x) atTop (𝓝 0))
    (hD : Tendsto (fun x => R x^4*(D x)^2) atTop (𝓝 0)) :
    Tendsto (fun x => R x^4*(a^2*(-2*V x-Dp x+(D x)^2/2)))
      atTop (𝓝 (-2*a^4/j^2)) := by
  have hh := (((hV.const_mul (-2)).sub hDp).add (hD.div_const 2)).const_mul (a^2)
  have hfun : (fun x => R x^4*(a^2*(-2*V x-Dp x+(D x)^2/2))) =
      (fun x => a^2*(-2*(R x^4*V x)-R x^4*Dp x+R x^4*(D x)^2/2)) := by
    funext x
    ring
  have hlim : a^2*(-2*(a^2/j^2)-0+0/2) = -2*a^4/j^2 := by ring
  rw [hfun]
  rw [← hlim]
  exact hh

theorem end_negative (a j : ℝ) (ha : 0 < a) (hj : 0 < j) (R K : ℝ → ℝ)
    (h : Tendsto (fun x => R x^4*K x) atTop (𝓝 (-2*a^4/j^2))) :
    ∀ᶠ x in atTop, K x < 0 := by
  have hn : -2*a^4/j^2 < 0 := by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity)
  have he : ∀ᶠ x in atTop, R x^4*K x < 0 := h.eventually (Iio_mem_nhds hn)
  filter_upwards [he] with x hx
  by_contra! hnon
  exact (not_lt_of_ge (mul_nonneg (by positivity) hnon)) hx

theorem positive_half_zero (K : ℝ → ℝ) (hc : Continuous K) (h0 : 0 < K 0)
    (he : ∀ᶠ x in atTop, K x < 0) :
    ∃ x : ℝ, 0 < x ∧ K x=0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let b := max N 0+1
  have hb : 0 < b := by dsimp [b]; linarith [le_max_right N (0:ℝ)]
  have hNb : N ≤ b := by dsimp [b]; linarith [le_max_left N (0:ℝ)]
  have hneg := hN b hNb
  have hin : (0:ℝ) ∈ Icc ((fun x => -K x) 0) ((fun x => -K x) b) := by
    constructor <;> dsimp <;> linarith
  obtain ⟨x,hx,hfx⟩ := (intermediate_value_Icc hb.le hc.neg.continuousOn) hin
  change -K x=0 at hfx
  have hz : K x=0 := by linarith
  refine ⟨x,?_,hz⟩
  have hx0 : 0 ≤ x := hx.1
  by_contra! hh
  have hxe : x=0 := le_antisymm hh hx0
  rw [hxe] at hz
  linarith

theorem negative_half_zero (K : ℝ → ℝ) (hc : Continuous K) (h0 : 0 < K 0)
    (he : ∀ᶠ x in atTop, K x < 0) (hEven : ∀ x, K (-x)=K x) :
    ∃ x : ℝ, x < 0 ∧ K x=0 := by
  obtain ⟨x,hx,hz⟩ := positive_half_zero K hc h0 he
  exact ⟨-x,by linarith,(hEven x).trans hz⟩

end M15.Semantic504Batch8.EWScalarTensorEnd

#print axioms M15.Semantic504Batch8.EWScalarTensorEnd.scaled_kinetic_limit
#print axioms M15.Semantic504Batch8.EWScalarTensorEnd.end_negative
#print axioms M15.Semantic504Batch8.EWScalarTensorEnd.positive_half_zero
#print axioms M15.Semantic504Batch8.EWScalarTensorEnd.negative_half_zero
