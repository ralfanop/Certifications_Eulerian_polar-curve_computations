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

/- Historical source: EWScalarTensorTail.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace M15.Semantic504Batch8.EWScalarTensorTail

def tail (D : ℝ → ℝ) (x : ℝ) : ℝ := ∫ w in Ioi x, D w

theorem integrated_curvature_inequality (D F g : ℝ → ℝ) (b L : ℝ)
    (hL : 0 < L) (hDc : Continuous D)
    (hDi : IntegrableOn D (Ioi b))
    (hF : ∀ x ≥ b, 0 < F x)
    (hder : ∀ x ≥ b, HasDerivAt F (g x) x)
    (hlim : Tendsto F atTop (𝓝 L))
    (hle : ∀ x ≥ b, g x/F x ≤ D x) :
    Real.log (F b/L) ≥ -tail D b := by
  let P : ℝ → ℝ := fun x => ∫ w in b..x, D w
  let H : ℝ → ℝ := fun x => Real.log (F x)-P x
  let J : ℝ := ∫ w in Ioi b, D w
  have hP (x : ℝ) : HasDerivAt P (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable b x)
      hDc.stronglyMeasurable.stronglyMeasurableAtFilter hDc.continuousAt
  have hH (x : ℝ) (hx : x ∈ Ici b) :
      HasDerivAt H (g x/F x-D x) x := by
    have hh := ((Real.hasDerivAt_log (hF x hx).ne').comp x (hder x hx)).sub (hP x)
    change HasDerivAt ((fun y : ℝ => Real.log (F y)) - P) (g x/F x-D x) x
    simpa only [Function.comp_def,div_eq_mul_inv,mul_comm] using hh
  have hPlim : Tendsto P atTop (𝓝 J) :=
    intervalIntegral_tendsto_integral_Ioi b hDi tendsto_id
  have hLog : Tendsto (fun x => Real.log (F x)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hlim
  have hHlim : Tendsto H atTop (𝓝 (Real.log L-J)) := hLog.sub hPlim
  have hn (x : ℝ) (hx : x ∈ Ici b) : g x/F x-D x ≤ 0 :=
    sub_nonpos.mpr (hle x hx)
  have he := integral_Ioi_of_hasDerivAt_of_nonpos' hH (fun x hx => hn x (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)))) hHlim
  have hnonpos : (∫ x in Ioi b, g x/F x-D x) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hn x (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)))
  have hb : H b=Real.log (F b) := by simp [H,P]
  rw [he,hb] at hnonpos
  rw [Real.log_div (hF b le_rfl).ne' hL.ne']
  change -J ≤ Real.log (F b)-Real.log L
  linarith

end M15.Semantic504Batch8.EWScalarTensorTail


#print axioms M15.Semantic504Batch8.EWScalarTensorTail.integrated_curvature_inequality
