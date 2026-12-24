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

/- Historical source: PeriodicDetReference20261201.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 grav-massive-det, grav-tensor-monodromy-det, grav-antipodal-modaldet.
Construct the constant positive potential reference solutions and their
monodromy, with the actual logarithmic derivative. This is a reference
normalization step; the zeta/Fredholm identity and Forman relative
determinant theorem for variable coefficients remain unproved. -/
noncomputable section
namespace M15.Semantic504Batch8.PeriodicDetReference20261201

def u (w t : ℝ) := Real.cosh (w*t)
def v (w t : ℝ) := Real.sinh (w*t)/w
def p (w t : ℝ) := w*Real.sinh (w*t)
def q (w t : ℝ) := Real.cosh (w*t)

theorem u_deriv (w t : ℝ) : HasDerivAt (u w) (p w t) t := by
  have h := (hasDerivAt_id t).const_mul w
  convert (Real.hasDerivAt_cosh (w*t)).comp t h using 1 <;>
    (try funext x) <;> simp [u,p,Function.comp_def] <;> ring

theorem v_deriv (w t : ℝ) (hw : w ≠ 0) : HasDerivAt (v w) (q w t) t := by
  have h := (hasDerivAt_id t).const_mul w
  have hh := ((Real.hasDerivAt_sinh (w*t)).comp t h).div_const w
  convert hh using 1 <;> (try funext x) <;>
    simp [v,q,Function.comp_def] <;> field_simp [hw] <;> ring

theorem p_deriv (w t : ℝ) : HasDerivAt (p w) (w^2*u w t) t := by
  have h := (hasDerivAt_id t).const_mul w
  have hh := ((Real.hasDerivAt_sinh (w*t)).comp t h).const_mul w
  convert hh using 1 <;> (try funext x) <;> simp [p,u,Function.comp_def] <;> ring

theorem q_deriv (w t : ℝ) (hw : w ≠ 0) :
    HasDerivAt (q w) (w^2*v w t) t := by
  have h := (hasDerivAt_id t).const_mul w
  convert (Real.hasDerivAt_cosh (w*t)).comp t h using 1 <;>
    (try funext x) <;> simp [q,v,Function.comp_def] <;> field_simp [hw] <;> ring

def M (w t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u w t, v w t; p w t, q w t]

theorem initial_identity (w : ℝ) : M w 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M,u,v,p,q,Matrix.one_apply]

theorem trace_identity (w T : ℝ) :
    Matrix.trace (M w T)-2 = 4*(Real.sinh (w*T/2))^2 := by
  have h := Real.cosh_two_mul (w*T/2)
  rw [show 2*(w*T/2)=w*T by ring] at h
  have h' := Real.cosh_sq_sub_sinh_sq (w*T/2)
  simp [Matrix.trace, Fin.sum_univ_two,M,u,q]
  nlinarith

theorem trace_positive (w T : ℝ) (hw : 0 < w) (hT : 0 < T) :
    0 < Matrix.trace (M w T)-2 := by
  rw [trace_identity]
  have hp : 0 < Real.sinh (w*T/2) := Real.sinh_pos_iff.mpr (by positivity)
  positivity

theorem periodic_characteristic (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : A.det=1) :
    ((1:Matrix (Fin 2) (Fin 2) ℝ)-A).det = 2-Matrix.trace A := by
  rw [Matrix.det_fin_two] at hd ⊢
  simp [Matrix.sub_apply,Matrix.one_apply,Matrix.trace,Fin.sum_univ_two]
  nlinarith

def logReference (T w : ℝ) := Real.log (4*(Real.sinh (w*T/2))^2)

end M15.Semantic504Batch8.PeriodicDetReference20261201


#print axioms M15.Semantic504Batch8.PeriodicDetReference20261201.u_deriv
#print axioms M15.Semantic504Batch8.PeriodicDetReference20261201.v_deriv
#print axioms M15.Semantic504Batch8.PeriodicDetReference20261201.p_deriv
#print axioms M15.Semantic504Batch8.PeriodicDetReference20261201.q_deriv
#print axioms M15.Semantic504Batch8.PeriodicDetReference20261201.initial_identity
#print axioms M15.Semantic504Batch8.PeriodicDetReference20261201.trace_identity
#print axioms M15.Semantic504Batch8.PeriodicDetReference20261201.trace_positive
#print axioms M15.Semantic504Batch8.PeriodicDetReference20261201.periodic_characteristic
