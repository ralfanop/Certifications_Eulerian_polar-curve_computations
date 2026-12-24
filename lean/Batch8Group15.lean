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

/- Historical source: EWIsraelOrder.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic504Batch8.EWIsraelOrder

-- Theorem ew-israel: the three stress components as linear combinations of
-- the angular and radial curvature test-function integrals.
theorem shell_stress_limits (K V : ℕ → ℝ) (M a f : ℝ)
    (hK : Tendsto K atTop (𝓝 0))
    (hV : Tendsto V atTop (𝓝 (2/a*f))) :
    Tendsto (fun n => M^2*(K n-2*V n)) atTop (𝓝 (-4*M^2/a*f)) ∧
    Tendsto (fun n => -M^2*K n) atTop (𝓝 0) ∧
    Tendsto (fun n => M^2*V n) atTop (𝓝 (2*M^2/a*f)) := by
  constructor
  · convert (hK.sub (hV.const_mul 2)).const_mul (M^2) using 1 <;> ring
  constructor
  · simpa using hK.const_mul (-M^2)
  · convert hV.const_mul (M^2) using 1 <;> ring

theorem israel_mixed_components (a M : ℝ) (ha : a ≠ 0) :
    -M^2*(0-4/a)=4*M^2/a ∧ -M^2*(2/a-4/a)=2*M^2/a := by
  constructor <;> field_simp [ha] <;> ring

-- Equation ew-p-order: positivity of the exact implicit differentiation.
theorem order_derivative_positive (u j gamma gp gpp D H : ℝ)
    (hu : 0 < u) (hj : 0 ≤ j) (hg : 0 < gamma) (hgp : 0 < gp)
    (hD : 0 < D) (hH : 1 < H) (hc : gamma*gpp < gp^2) :
    0 < (H-1)*(2/D)*(2*gp/u+2*gamma/u^2+2*j*(gp^2-gamma*gpp)) := by
  have h1 : 0 < 2*gp/u := by positivity
  have h2 : 0 < 2*gamma/u^2 := by positivity
  have h3 : 0 ≤ 2*j*(gp^2-gamma*gpp) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hc.le)
  exact mul_pos (mul_pos (sub_pos.mpr hH) (by positivity)) (by linarith)

theorem areal_kernel_order (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
    1/(q*Real.sqrt (1+q^2)) < 1/(p*Real.sqrt (1+p^2)) := by
  have hq : 0 < q := hp.trans hpq
  have hps : 0 < Real.sqrt (1+p^2) := by positivity
  have hqs : 0 < Real.sqrt (1+q^2) := by positivity
  have hs : Real.sqrt (1+p^2) ≤ Real.sqrt (1+q^2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_pos (sub_pos.mpr hpq) (show 0 < q+p by positivity)]
  have hd : p*Real.sqrt (1+p^2) < q*Real.sqrt (1+q^2) :=
    (mul_lt_mul_of_pos_right hpq hps).trans_le (mul_le_mul_of_nonneg_left hs hq.le)
  apply (div_lt_div_iff₀ (by positivity : 0 < q*Real.sqrt (1+q^2))
    (by positivity : 0 < p*Real.sqrt (1+p^2))).2
  simpa using hd

end M15.Semantic504Batch8.EWIsraelOrder


#print axioms M15.Semantic504Batch8.EWIsraelOrder.shell_stress_limits
#print axioms M15.Semantic504Batch8.EWIsraelOrder.israel_mixed_components
#print axioms M15.Semantic504Batch8.EWIsraelOrder.order_derivative_positive
#print axioms M15.Semantic504Batch8.EWIsraelOrder.areal_kernel_order
