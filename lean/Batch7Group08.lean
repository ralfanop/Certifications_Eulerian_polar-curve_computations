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


/- Replayed historical module AxionHelicityThreshold20261201.lean; source-specific matching recorded separately. -/

/-! M15, 1 December 2026, equations (830)-(832).
Exact scalar implications for the test-field helicity frequencies.
The Maxwell mode derivation, geometric maximum and global evolution
are separate analytical obligations. -/

noncomputable section
namespace M15.Semantic502Batch7.AxionHelicityThreshold20261201

def flux (x : ℝ) : ℝ := 27*x^2*(1-x)/4

def omegaSq (n sigma alpha : ℝ) : ℝ := n^2-sigma*n*alpha

theorem potential_derivative (m f phi : ℝ) (hf : f ≠ 0) :
    HasDerivAt (fun x : ℝ => m^2*f^2*(1-Real.cos (x/f)))
      (m^2*f*Real.sin (phi/f)) phi := by
  have h := (hasDerivAt_id phi).div_const f
  have hc := (Real.hasDerivAt_cos (phi/f)).comp phi h
  have h' := ((hasDerivAt_const phi (1:ℝ)).sub hc).const_mul (m^2*f^2)
  convert h' using 1 <;> (try funext x) <;> simp [Function.comp_def] <;>
    field_simp [hf] <;> ring

theorem helicity_positive (n sigma alpha : ℝ)
    (hn : 2 ≤ n) (hs : sigma = 1 ∨ sigma = -1) (ha : |alpha| < 2) :
    0 < omegaSq n sigma alpha := by
  have h := abs_lt.mp ha
  rcases hs with rfl | rfl
  · unfold omegaSq
    have hp := mul_pos (show 0 < n by linarith)
      (show 0 < n-alpha by linarith [h.2])
    nlinarith
  · unfold omegaSq
    have hp := mul_pos (show 0 < n by linarith)
      (show 0 < n+alpha by linarith [h.1])
    nlinarith

theorem lowest_aligned_negative (alpha : ℝ) :
    omegaSq 2 1 alpha < 0 ↔ 2 < alpha := by
  unfold omegaSq
  constructor <;> intro h <;> linarith

theorem lowest_opposite_negative (alpha : ℝ) :
    omegaSq 2 (-1) alpha < 0 ↔ alpha < -2 := by
  unfold omegaSq
  constructor <;> intro h <;> linarith

theorem flux_strict_decrease (x y : ℝ) (hx : 2/3 < x) (hxy : x < y) :
    flux y < flux x := by
  have hy : 2/3 < y := hx.trans hxy
  have hA : 0 < x-2/3 := by linarith
  have hB : 0 < y-2/3 := by linarith
  have hC : 0 < (x-2/3)^2+(x-2/3)*(y-2/3)+(y-2/3)^2+
      (x-2/3)+(y-2/3) := by positivity
  have he : flux x-flux y =
      (27/4)*(y-x)*((x-2/3)^2+(x-2/3)*(y-2/3)+(y-2/3)^2+
        (x-2/3)+(y-2/3)) := by unfold flux; ring
  have hp : 0 < (27/4:ℝ)*(y-x)*((x-2/3)^2+(x-2/3)*(y-2/3)+(y-2/3)^2+
        (x-2/3)+(y-2/3)) := mul_pos (mul_pos (by norm_num) (sub_pos.mpr hxy)) hC
  linarith [he]

theorem threshold_parameter (g : ℝ) (hg : 2 < g^2) :
    flux (1-2/(3*g^2)) = 9/(2*g^2)*(1-2/(3*g^2))^2 := by
  have h : g^2 ≠ 0 := ne_of_gt (by linarith)
  unfold flux
  field_simp [h] <;> ring

theorem flux_instability_threshold (g x : ℝ) (hg : 2 < g^2)
    (hx : 2/3 < x) :
    6*g^2*(1-x) > 4 ↔
      flux x > 9/(2*g^2)*(1-2/(3*g^2))^2 := by
  let t := 1-2/(3*g^2)
  have hpos : 0 < 3*g^2 := by linarith
  have hthird : 2/(3*g^2) < 1/3 := by
    apply (div_lt_iff₀ hpos).2
    nlinarith
  have ht : 2/3 < t := by dsimp [t]; linarith
  have he : flux t = 9/(2*g^2)*(1-2/(3*g^2))^2 :=
    threshold_parameter g hg
  have hcond : 6*g^2*(1-x) > 4 ↔ x < t := by
    dsimp [t]
    constructor
    · intro h
      have h' : 2 < (1-x)*(3*g^2) := by nlinarith
      have hh := (div_lt_iff₀ hpos).2 h'
      linarith
    · intro h
      have hh : 2/(3*g^2) < 1-x := by linarith
      have h' := (div_lt_iff₀ hpos).1 hh
      nlinarith
  rw [hcond, ← he]
  constructor
  · intro h
    exact flux_strict_decrease x t hx h
  · intro h
    by_contra! hnot
    rcases eq_or_lt_of_le hnot with hEq | hlt
    · rw [hEq] at h
      exact (lt_irrefl _) h
    · exact (not_lt_of_ge (flux_strict_decrease t x ht hlt).le) h

theorem subcritical_coupling_bound (g x : ℝ)
    (hg : g^2 ≤ 2) (hx : 2/3 < x) (hx1 : x < 1) :
    |g| * Real.sqrt (6*(1-x)) < 2 := by
  have hn : 0 ≤ 6*(1-x) := by linarith
  have hp : 0 ≤ |g| * Real.sqrt (6*(1-x)) := by positivity
  have hs : (|g| * Real.sqrt (6*(1-x)))^2 = g^2*(6*(1-x)) := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hn]
  have hb : g^2*(6*(1-x)) ≤ 2*(6*(1-x)) :=
    mul_le_mul_of_nonneg_right hg hn
  have hc : (|g| * Real.sqrt (6*(1-x)))^2 < 4 := by
    rw [hs]
    linarith
  by_contra! hbad
  have hprod := mul_nonneg (sub_nonneg.mpr hbad)
    (show 0 ≤ |g| * Real.sqrt (6*(1-x))+2 by linarith)
  nlinarith

end M15.Semantic502Batch7.AxionHelicityThreshold20261201


#print axioms M15.Semantic502Batch7.AxionHelicityThreshold20261201.potential_derivative
#print axioms M15.Semantic502Batch7.AxionHelicityThreshold20261201.helicity_positive
#print axioms M15.Semantic502Batch7.AxionHelicityThreshold20261201.lowest_aligned_negative
#print axioms M15.Semantic502Batch7.AxionHelicityThreshold20261201.lowest_opposite_negative
#print axioms M15.Semantic502Batch7.AxionHelicityThreshold20261201.flux_strict_decrease
#print axioms M15.Semantic502Batch7.AxionHelicityThreshold20261201.threshold_parameter
#print axioms M15.Semantic502Batch7.AxionHelicityThreshold20261201.flux_instability_threshold
#print axioms M15.Semantic502Batch7.AxionHelicityThreshold20261201.subcritical_coupling_bound
