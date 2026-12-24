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

/- Historical source: PeriodicWronskianFactor20261201.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 855-equation edition, grav-antipodal-factorization,
grav-antipodal-monodromy, grav-eucl-tensor-factor.
Actual derivatives of fundamental solutions and factorized differential
expressions. No assumption of determinant preservation. -/
noncomputable section
namespace M15.Semantic504Batch8.PeriodicWronskianFactor20261201

def wronskian (u v p q : ℝ → ℝ) (t : ℝ) :=
  u t*q t-v t*p t

def fundamental (u v p q : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u t, v t; p t, q t]

theorem fundamental_det (u v p q : ℝ → ℝ) (t : ℝ) :
    (fundamental u v p q t).det = wronskian u v p q t := by
  rw [Matrix.det_fin_two]
  simp [fundamental, wronskian]

theorem first_order_derivative (u v W : ℝ → ℝ) (t acc w : ℝ)
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v acc t)
    (hW : HasDerivAt W w t) :
    HasDerivAt (fun s => v s-W s*u s) (acc-w*u t-W t*v t) t := by
  convert hv.sub (hW.mul hu) using 1 <;> ring

theorem factorized_expression (u v W : ℝ → ℝ) (t acc w R : ℝ)
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v acc t)
    (hW : HasDerivAt W w t) :
    -deriv (fun s => v s-W s*u s) t-W t*(v t-W t*u t)+R*u t =
      -acc+(w+(W t)^2+R)*u t := by
  rw [(first_order_derivative u v W t acc w hu hv hW).deriv]
  ring

theorem logarithmic_derivative (a v : ℝ → ℝ) (t acc : ℝ)
    (ha0 : a t ≠ 0) (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v acc t) :
    HasDerivAt (fun s => v s/a s)
      (acc/a t-(v t/a t)^2) t := by
  convert hv.div ha ha0 using 1 <;> field_simp [ha0] <;> ring

theorem tensor_factorization (a av u uv : ℝ → ℝ) (t aacc uacc m : ℝ)
    (ha0 : a t ≠ 0)
    (ha : HasDerivAt a (av t) t) (hav : HasDerivAt av aacc t)
    (hu : HasDerivAt u (uv t) t) (huv : HasDerivAt uv uacc t) :
    -deriv (fun s => uv s-(av s/a s)*u s) t-
      (av t/a t)*(uv t-(av t/a t)*u t)+m*u t =
      -uacc+(m+aacc/a t)*u t := by
  rw [factorized_expression u uv (fun s => av s/a s) t uacc
    (aacc/a t-(av t/a t)^2) m hu huv
    (logarithmic_derivative a av t aacc ha0 ha hav)]
  ring

end M15.Semantic504Batch8.PeriodicWronskianFactor20261201


#print axioms M15.Semantic504Batch8.PeriodicWronskianFactor20261201.fundamental_det
#print axioms M15.Semantic504Batch8.PeriodicWronskianFactor20261201.first_order_derivative
#print axioms M15.Semantic504Batch8.PeriodicWronskianFactor20261201.factorized_expression
#print axioms M15.Semantic504Batch8.PeriodicWronskianFactor20261201.logarithmic_derivative
#print axioms M15.Semantic504Batch8.PeriodicWronskianFactor20261201.tensor_factorization
