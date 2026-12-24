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

/- Historical source: EWScalarTensor.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter Set
open scoped Topology
namespace M15.Semantic504Batch8.EWScalarTensor
def coupling (M I : ℝ) := M^2*Real.exp (-I)
theorem coupling_pos (M I : ℝ) (hM : M ≠ 0) : 0 < coupling M I := by
  unfold coupling
  positivity
theorem coupling_limit (M : ℝ) (I : ℝ → ℝ) (h : Tendsto I atTop (𝓝 0)) :
    Tendsto (fun x => coupling M (I x)) atTop (𝓝 (M^2)) := by
  have hh := (Real.continuous_exp.continuousAt.tendsto.comp h.neg).const_mul (M^2)
  simpa [coupling,Function.comp_def] using hh
theorem coupling_ode (M : ℝ) (I : ℝ → ℝ) (x d : ℝ)
    (h : HasDerivAt I (-d) x) :
    HasDerivAt (fun y => coupling M (I y)) (d*coupling M (I x)) x := by
  have hh := h.neg.exp.const_mul (M^2)
  convert hh using 1 <;> simp [coupling] <;> ring
theorem reconstruction_equations (a F V K r F1 F2 : ℝ) (ha : a ≠ 0)
    (hang : F*(K-V)=r*F1) :
    let kin : ℝ := -a^2*(2*F*V+F2);
    let pot : ℝ := -(F2+2*r*F1)/2;
    (-2*F*V=kin/a^2+F2 ∧
      F*(K-2*V)=kin/(2*a^2)+pot+F2+2*r*F1) := by
  dsimp
  constructor
  · field_simp [ha] <;> ring
  · field_simp [ha]
    nlinarith [congrArg (fun z : ℝ => a^2*z) hang]
theorem reconstruction_unique (a F V K r F1 F2 kin pot : ℝ) (ha : a ≠ 0)
    (hang : F*(K-V)=r*F1)
    (hrad : -2*F*V=kin/a^2+F2)
    (htime : F*(K-2*V)=kin/(2*a^2)+pot+F2+2*r*F1) :
    kin= -a^2*(2*F*V+F2) ∧ pot= -(F2+2*r*F1)/2 := by
  have h := reconstruction_equations a F V K r F1 F2 ha hang
  dsimp at h
  have hk : kin/a^2=(-a^2*(2*F*V+F2))/a^2 := by linarith [h.1]
  have hk' : kin= -a^2*(2*F*V+F2) := by
    field_simp [ha] at hk
    linarith
  constructor
  · exact hk'
  · rw [hk'] at htime
    linarith [h.2]
theorem einstein_kinetic (a F V d dp : ℝ) (hF : F ≠ 0) :
    (-a^2*(2*F*V+(dp+d^2)*F))/F+3/2*(a*d)^2 =
      a^2*(-2*V-dp+d^2/2) := by
  field_simp [hF] <;> ring
theorem throat_threshold (a j : ℝ) (ha : a ≠ 0) :
    a^2*(-2*(1/a^2)- (-(j-1)/(2*a^2))) =
      a^4/2*((j-5)/a^4) := by field_simp [ha] <;> ring
theorem threshold_value (a j : ℝ) (ha : a ≠ 0) :
    a^2*(-2*(1/a^2)- (-(j-1)/(2*a^2)))=(j-5)/2 := by field_simp [ha] <;> ring
theorem critical_quadratic :
    -2*((5:ℝ)-5)/2 - 3*((5-1)*(3*5+104)/96) + ((5-1)/2)^2/2 = -103/8 := by norm_num
theorem critical_negative (x e : ℝ) (hx : x ≠ 0) (he : |e| ≤ x^2) :
    -(103:ℝ)/8*x^2+e < 0 := by
  have h := le_trans (le_abs_self e) he
  nlinarith [sq_pos_of_ne_zero hx]
end M15.Semantic504Batch8.EWScalarTensor

#print axioms M15.Semantic504Batch8.EWScalarTensor.coupling_pos
#print axioms M15.Semantic504Batch8.EWScalarTensor.coupling_limit
#print axioms M15.Semantic504Batch8.EWScalarTensor.coupling_ode
#print axioms M15.Semantic504Batch8.EWScalarTensor.reconstruction_equations
#print axioms M15.Semantic504Batch8.EWScalarTensor.reconstruction_unique
#print axioms M15.Semantic504Batch8.EWScalarTensor.einstein_kinetic
#print axioms M15.Semantic504Batch8.EWScalarTensor.throat_threshold
#print axioms M15.Semantic504Batch8.EWScalarTensor.threshold_value
#print axioms M15.Semantic504Batch8.EWScalarTensor.critical_quadratic
#print axioms M15.Semantic504Batch8.EWScalarTensor.critical_negative
