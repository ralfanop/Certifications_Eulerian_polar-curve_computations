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

/- Historical source: PeriodicMonodromyChebyshev20261201.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 2026-12-01, equation (820). Actual powers of a real two by
two monodromy matrix with determinant one. Chebyshev polynomials are
evaluated by their defining recurrence. The analytic identification of
the zeta determinant with the monodromy trace is a separate obligation. -/

noncomputable section
namespace M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def trace2 (A : Mat) : ℝ := A 0 0 + A 1 1

def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*cheb x (n+1)-cheb x n

theorem trace_two (A : Mat) : Matrix.trace A = trace2 A := by
  simp [Matrix.trace, trace2, Fin.sum_univ_two]

theorem determinant_two (A : Mat) :
    A.det = A 0 0*A 1 1-A 0 1*A 1 0 := by
  exact Matrix.det_fin_two A

theorem cayley_hamilton_entry (A : Mat) (hd : A.det = 1)
    (i j : Fin 2) :
    (A*A) i j = trace2 A*A i j-(if i=j then 1 else 0) := by
  rw [determinant_two] at hd
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace2] <;> nlinarith

theorem power_entry_recurrence (A : Mat) (hd : A.det = 1)
    (n : ℕ) (i j : Fin 2) :
    (A^(n+2)) i j = trace2 A*(A^(n+1)) i j-(A^n) i j := by
  have hp : A^(n+2) = A^n*(A*A) := by rw [pow_add, pow_two]
  have hq : A^(n+1) = A^n*A := by rw [pow_succ]
  calc
    _ = (A^n) i 0*(A*A) 0 j+(A^n) i 1*(A*A) 1 j := by
      rw [hp, Matrix.mul_apply, Fin.sum_univ_two]
    _ = trace2 A*((A^n) i 0*A 0 j+(A^n) i 1*A 1 j)-(A^n) i j := by
      rw [cayley_hamilton_entry A hd 0 j, cayley_hamilton_entry A hd 1 j]
      fin_cases j <;> simp <;> ring
    _ = _ := by rw [hq, Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_power_recurrence (A : Mat) (hd : A.det = 1) (n : ℕ) :
    trace2 (A^(n+2)) = trace2 A*trace2 (A^(n+1))-trace2 (A^n) := by
  change (A^(n+2)) 0 0+(A^(n+2)) 1 1 =
    trace2 A*((A^(n+1)) 0 0+(A^(n+1)) 1 1)-((A^n) 0 0+(A^n) 1 1)
  rw [power_entry_recurrence A hd n 0 0, power_entry_recurrence A hd n 1 1]
  ring

theorem trace_power_chebyshev (A : Mat) (hd : A.det = 1) (N : ℕ) :
    trace2 (A^N) = 2*cheb (trace2 A/2) N := by
  have hpair : ∀ n : ℕ,
      trace2 (A^n) = 2*cheb (trace2 A/2) n ∧
      trace2 (A^(n+1)) = 2*cheb (trace2 A/2) (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num [trace2, cheb, Matrix.one_apply]
      · simp [cheb] <;> ring
    | succ n ih =>
      constructor
      · exact ih.2
      · change trace2 (A^(n+2)) = 2*cheb (trace2 A/2) (n+2)
        rw [trace_power_recurrence A hd n, ih.1, ih.2, cheb]
        ring
  exact (hpair N).1

theorem periodic_trace_factor (A : Mat) (hd : A.det = 1) (N : ℕ) :
    Matrix.trace (A^N)-2 = 2*cheb (Matrix.trace A/2) N-2 := by
  rw [trace_two, trace_two, trace_power_chebyshev A hd N]

end M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201


#print axioms M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201.trace_two
#print axioms M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201.determinant_two
#print axioms M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201.cayley_hamilton_entry
#print axioms M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201.power_entry_recurrence
#print axioms M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201.trace_power_recurrence
#print axioms M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201.trace_power_chebyshev
#print axioms M15.Semantic504Batch8.PeriodicMonodromyChebyshev20261201.periodic_trace_factor
