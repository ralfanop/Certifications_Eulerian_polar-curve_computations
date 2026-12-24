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

/- Historical source: EWCurvatureObstruction.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic504Batch8.EWCurvatureObstruction
theorem angular_inequality (F K V R Rp Fp T : ℝ)
    (hF : 0 < F) (hR : 0 < R) (hp : 0 < Rp) (hT : 0 ≤ T)
    (h : F*(K-V)=T+Rp/R*Fp) :
    Fp/F ≤ R*(K-V)/Rp := by
  apply (div_le_div_iff₀ hF hp).2
  have hh : F*(K-V)*R=T*R+Rp*Fp := by
    calc
      _ = (T+Rp/R*Fp)*R := by rw [h]
      _ = _ := by field_simp [hR.ne'] <;> ring
  nlinarith [mul_nonneg hT hR.le]
theorem log_rate (a : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ => Real.log (R/a)/R) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop
  have ht := h.tendsto_div_nhds_zero
  have he : Tendsto (fun R : ℝ => R/a) atTop atTop := by
    simpa [div_eq_mul_inv,mul_comm] using
      (tendsto_id.const_mul_atTop (inv_pos.mpr ha))
  have hh := (ht.comp he).div_const a
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with R hR
  simp only [Function.comp_apply, id_eq]
  field_simp [ha.ne',hR] <;> ring
theorem incompatible_rates (f g : ℝ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hg : Tendsto g atTop (𝓝 0))
    (hl : ∀ᶠ R in atTop, c ≤ f R)
    (hu : ∀ᶠ R in atTop, f R ≤ C*(g R)^2) : False := by
  have hlim : Tendsto (fun R => C*(g R)^2) atTop (𝓝 0) := by
    simpa using (hg.pow 2).const_mul C
  have hs := hl.and hu
  have hb : ∀ᶠ R in atTop, c ≤ C*(g R)^2 := hs.mono fun R h => h.1.trans h.2
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hb
  linarith
theorem vacuum_obstruction (F : ℝ → ℝ) (a c C : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : ∀ᶠ R in atTop, c/(R^2*(Real.log (R/a))^2) ≤ F R)
    (hu : ∀ᶠ R in atTop, F R ≤ C/R^4) : False := by
  apply incompatible_rates (fun R => F R*(R^2*(Real.log (R/a))^2))
    (fun R => Real.log (R/a)/R) c C hc hC (log_rate a ha)
  · filter_upwards [hl,eventually_gt_atTop a] with R hR hRa
    have hpos : 0 < R := ha.trans hRa
    have hlog : 0 < Real.log (R/a) := Real.log_pos ((lt_div_iff₀ ha).2 (by simpa using hRa))
    exact (div_le_iff₀ (by positivity : 0 < R^2*(Real.log (R/a))^2)).mp hR
  · filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with R hR hRp
    have h := mul_le_mul_of_nonneg_right hR (show 0 ≤ R^2*(Real.log (R/a))^2 by positivity)
    convert h using 1
    field_simp [hRp.ne'] <;> ring
end M15.Semantic504Batch8.EWCurvatureObstruction

#print axioms M15.Semantic504Batch8.EWCurvatureObstruction.angular_inequality
#print axioms M15.Semantic504Batch8.EWCurvatureObstruction.log_rate
#print axioms M15.Semantic504Batch8.EWCurvatureObstruction.incompatible_rates
#print axioms M15.Semantic504Batch8.EWCurvatureObstruction.vacuum_obstruction
