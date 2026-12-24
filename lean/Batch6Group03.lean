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

/- Historical replay, pinned toolchain adaptation: HopfPrimeSectorial.lean -/

noncomputable section
namespace M15.Semantic502Batch6.HopfPrimeSectorial

theorem terminal_hopf_coefficient (k : ℕ) :
    (1 : ℝ) / 2 / (2 * Real.pi) ^ (2 * k) =
      (1 : ℝ) / 2 / (4 * Real.pi ^ 2) ^ k := by
  rw [pow_mul, show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring]

end M15.Semantic502Batch6.HopfPrimeSectorial


/- Historical replay, pinned toolchain adaptation: InternalHyperlinks20261115.lean -/

/-!
M15, Internal-Hyperlinks revision (2026-11-15).
Exact leading-coefficient ratio and all-order Gaussian moment weights.
This does not identify the analytic Lagrange inverse, prime continuation,
or all-order asymptotic remainder.
-/

noncomputable section

namespace M15.Semantic502Batch6.InternalHyperlinks20261115

def terminalCoefficient (M : ℕ) : ℝ :=
  1 / (2 * (4 * Real.pi ^ 2) ^ (M - 1))

theorem terminal_coefficient_ratio (M : ℕ) (hM : 2 ≤ M) :
    terminalCoefficient M / terminalCoefficient (M + 1) = 4 * Real.pi ^ 2 := by
  have h : M + 1 - 1 = (M - 1) + 1 := by omega
  have hp : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  unfold terminalCoefficient
  rw [h, pow_succ]
  field_simp [hp, pow_ne_zero _ hp] <;> ring

/-- The adjacent terminal ratio telescopes over any finite number of steps.
This is an exact identity, not an analytic asymptotic statement. -/
theorem terminal_coefficient_shift (M k : ℕ) (hM : 2 ≤ M) :
    terminalCoefficient M =
      (4 * Real.pi ^ 2) ^ k * terminalCoefficient (M + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpos : terminalCoefficient (M + k + 1) ≠ 0 := by
        unfold terminalCoefficient
        positivity
      have hr := terminal_coefficient_ratio (M + k) (by omega)
      have heq : terminalCoefficient (M + k) =
          (4 * Real.pi ^ 2) * terminalCoefficient (M + k + 1) :=
        (div_eq_iff hpos).mp hr
      calc
        terminalCoefficient M =
            (4 * Real.pi ^ 2) ^ k * terminalCoefficient (M + k) := ih
        _ = (4 * Real.pi ^ 2) ^ (k + 1) *
            terminalCoefficient (M + (k + 1)) := by
              rw [heq, pow_succ]
              push_cast
              ring

/-- The revised local numerator is exactly the previous expression. -/
theorem terminal_numerator_rewrite (M : ℕ) (hM : 1 ≤ M) (u : ℝ) :
    (2 * Real.sin (u / 2)) ^ (2 * M) /
      (2 * (2 * Real.pi + u) ^ (2 * M - 2)) =
      2 * Real.sin (u / 2) ^ (2 * M) /
        (Real.pi + u / 2) ^ (2 * M - 2) := by
  have h : 2 * M = (2 * M - 2) + 2 := by omega
  rw [show 2 * Real.pi + u = 2 * (Real.pi + u / 2) by ring, mul_pow, mul_pow]
  have hpow : (2 : ℝ) ^ (2 * M) =
      (2 : ℝ) ^ (2 * M - 2) * 4 := by
    conv_lhs => rw [h, pow_add]
    norm_num
  rw [hpow]
  by_cases hz : (Real.pi + u / 2) ^ (2 * M - 2) = 0
  · simp [hz]
  · field_simp [hz, pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)] <;> ring

end M15.Semantic502Batch6.InternalHyperlinks20261115




#print axioms M15.Semantic502Batch6.HopfPrimeSectorial.terminal_hopf_coefficient
#print axioms M15.Semantic502Batch6.InternalHyperlinks20261115.terminal_coefficient_ratio
#print axioms M15.Semantic502Batch6.InternalHyperlinks20261115.terminal_coefficient_shift
#print axioms M15.Semantic502Batch6.InternalHyperlinks20261115.terminal_numerator_rewrite
