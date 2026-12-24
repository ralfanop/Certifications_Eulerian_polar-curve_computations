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

/- Historical source: MatrixVolume.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Matrix
namespace M15.Semantic504Batch8.MatrixVolume
variable {n : Type*} [Fintype n] [DecidableEq n]
def lifted (u : ℂ) (G : Matrix n n ℂ) : Prop :=
  G.det = (Complex.exp u)^Fintype.card n
def reflect (u : ℂ) (G : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.exp (-2*u) • G
theorem reflect_conformal (u : ℂ) (G : Matrix n n ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ reflect u G = c • G :=
  ⟨Complex.exp (-2*u),Complex.exp_ne_zero _,rfl⟩
theorem reflect_det (u : ℂ) (G : Matrix n n ℂ) (h : lifted u G) :
    (reflect u G).det = G.det⁻¹ := by
  unfold lifted at h
  rw [reflect,Matrix.det_smul,h,← mul_pow,← Complex.exp_add,
    show -2*u+u = -u by ring,Complex.exp_neg,inv_pow]
theorem reflect_lift (u : ℂ) (G : Matrix n n ℂ) (h : lifted u G) :
    lifted (-u) (reflect u G) := by
  unfold lifted at *
  rw [reflect_det u G h,h,Complex.exp_neg,inv_pow]
theorem reflect_twice (u : ℂ) (G : Matrix n n ℂ) :
    reflect (-u) (reflect u G) = G := by
  unfold reflect
  rw [smul_smul,← Complex.exp_add,show -2*(-u)+(-2*u)=0 by ring,Complex.exp_zero,one_smul]
theorem reflect_symm (u : ℂ) (G : Matrix n n ℂ) (h : G.transpose=G) :
    (reflect u G).transpose=reflect u G := by
  simp [reflect,h]
theorem nondegenerate (u : ℂ) (G : Matrix n n ℂ) (h : lifted u G) :
    G.det ≠ 0 ∧ (reflect u G).det ≠ 0 := by
  have h0 : G.det ≠ 0 := by
    rw [h]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  exact ⟨h0,by rw [reflect_det u G h]; exact inv_ne_zero h0⟩
def current (v : ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  v • (1 : Matrix n n ℂ) + A
theorem trace_current (v : ℂ) (A : Matrix n n ℂ) (hA : A.trace=0) :
    (current v A).trace = v*(Fintype.card n : ℂ) := by
  simp [current,Matrix.trace_add,hA,smul_eq_mul]
theorem trace_square (v : ℂ) (A : Matrix n n ℂ) (hA : A.trace=0) :
    (current v A * current v A).trace =
      v^2*(Fintype.card n : ℂ)+(A*A).trace := by
  unfold current
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,
    hA,smul_eq_mul]
  ring
def metric (D : ℂ) (J : Matrix n n ℂ) : ℂ :=
  (J*J).trace/2+J.trace^2/(2*(D-2))
theorem current_isometry (D v : ℂ) (A : Matrix n n ℂ) (hA : A.trace=0) :
    metric D (current (-v) A)=metric D (current v A) := by
  simp only [metric,trace_square _ _ hA,trace_current _ _ hA,neg_sq,neg_mul]
theorem volume_shape_preserved (u : ℂ) (G : Matrix n n ℂ) :
    Complex.exp (-(-u)) • reflect u G = Complex.exp (-u) • G := by
  rw [reflect,smul_smul,← Complex.exp_add,show -(-u)+(-2*u) = -u by ring]
end M15.Semantic504Batch8.MatrixVolume

#print axioms M15.Semantic504Batch8.MatrixVolume.reflect_conformal
#print axioms M15.Semantic504Batch8.MatrixVolume.reflect_det
#print axioms M15.Semantic504Batch8.MatrixVolume.reflect_lift
#print axioms M15.Semantic504Batch8.MatrixVolume.reflect_twice
#print axioms M15.Semantic504Batch8.MatrixVolume.reflect_symm
#print axioms M15.Semantic504Batch8.MatrixVolume.nondegenerate
#print axioms M15.Semantic504Batch8.MatrixVolume.trace_current
#print axioms M15.Semantic504Batch8.MatrixVolume.trace_square
#print axioms M15.Semantic504Batch8.MatrixVolume.current_isometry
#print axioms M15.Semantic504Batch8.MatrixVolume.volume_shape_preserved
