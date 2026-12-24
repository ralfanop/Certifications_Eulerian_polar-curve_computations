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

/- Historical source: JointZetaThermalConvergence20261201.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 855-equation edition, grav-joint-logdet and
grav-antipodal-reldet. Actual absolute convergence of the logarithmic
thermal series, including signed angular multiplicities. No claim of
meromorphic continuation or equality with a zeta determinant. -/
set_option maxHeartbeats 1000000

noncomputable section
namespace M15.Semantic504Batch8.JointZetaThermalConvergence20261201

def thermal (P b d2 d0 : ℝ) (n : ℕ) : ℝ :=
  (d2*(n:ℝ)^2+d0)*Real.log (1-Real.exp (-P*Real.sqrt ((n:ℝ)^2-b)))

theorem gap_bound (b : ℝ) (hb : 0 ≤ b) (hb9 : b < 9)
    (n : ℕ) (hn : 3 ≤ n) :
    (n:ℝ)*Real.sqrt (1-b/9) ≤ Real.sqrt ((n:ℝ)^2-b) := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have h1 : 0 ≤ 1-b/9 := by linarith
  have h2 : 9 ≤ (n:ℝ)^2 := by nlinarith
  have h3 : 0 ≤ b*((n:ℝ)^2-9) := mul_nonneg hb (by linarith)
  have he : (n:ℝ)^2*(1-b/9) ≤ (n:ℝ)^2-b := by nlinarith
  calc
    _ = Real.sqrt ((n:ℝ)^2*(1-b/9)) := by
      rw [Real.sqrt_mul (sq_nonneg (n:ℝ)), Real.sqrt_sq hn0]
    _ ≤ _ := Real.sqrt_le_sqrt he

theorem log_bound (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    |Real.log (1-u)| ≤ u/(1-u) := by
  have h : 0 < 1-u := by linarith
  have hl : Real.log (1-u) ≤ 0 := Real.log_nonpos h.le (by linarith)
  have hi : 0 < (1-u)⁻¹ := inv_pos.mpr h
  have hlog := Real.log_le_sub_one_of_pos hi
  rw [Real.log_inv] at hlog
  rw [abs_of_nonpos hl]
  calc
    _ ≤ (1-u)⁻¹-1 := hlog
    _ = _ := by field_simp [h.ne'] <;> ring

theorem thermal_bound (P b d2 d0 : ℝ) (hP : 0 < P)
    (hb : 0 ≤ b) (hb9 : b < 9) (n : ℕ) (hn : 3 ≤ n) :
    let q := Real.exp (-P*Real.sqrt (1-b/9))
    |thermal P b d2 d0 n| ≤
      ((|d2| + |d0|)/(1-q))*(n:ℝ)^2*q^n := by
  let c := Real.sqrt (1-b/9)
  let q := Real.exp (-P*c)
  change |thermal P b d2 d0 n| ≤
    ((|d2| + |d0|)/(1-q))*(n:ℝ)^2*q^n
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hP hc])
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ)^2 := by nlinarith
  let u := Real.exp (-P*Real.sqrt ((n:ℝ)^2-b))
  have hu : 0 < u := Real.exp_pos _
  have hgap := gap_bound b hb hb9 n hn
  have hle : u ≤ q^n := by
    dsimp [u,q]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hgap hP.le
    dsimp [c] at *
    nlinarith
  have hqn : q^n ≤ q := by
    have hpow : ∀ k : ℕ, q^k ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        calc
          q^k*q ≤ 1*q := mul_le_mul_of_nonneg_right ih hq.le
          _ = q := one_mul _
          _ ≤ 1 := hq1.le
    cases n with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      calc
        q^k*q ≤ 1*q := mul_le_mul_of_nonneg_right (hpow k) hq.le
        _ = q := one_mul _
  have huq := hle.trans hqn
  have hu1 := huq.trans_lt hq1
  have hlog : |Real.log (1-u)| ≤ q^n/(1-q) := by
    calc
      _ ≤ u/(1-u) := log_bound u hu hu1
      _ ≤ q^n/(1-q) := by
        apply (div_le_div_iff₀ (by linarith : 0 < 1-u)
          (by linarith : 0 < 1-q)).2
        calc
          u*(1-q) ≤ q^n*(1-q) := mul_le_mul_of_nonneg_right hle (by linarith)
          _ ≤ q^n*(1-u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hm : |d2*(n:ℝ)^2+d0| ≤ (|d2| + |d0|)*(n:ℝ)^2 := by
    calc
      _ ≤ |d2*(n:ℝ)^2| + |d0| := abs_add_le _ _
      _ = |d2| * (n:ℝ)^2+|d0| := by rw [abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hn1 (abs_nonneg d0)]
  change |(d2*(n:ℝ)^2+d0)*Real.log (1-u)| ≤ _
  rw [abs_mul]
  calc
    _ ≤ ((|d2| + |d0|)*(n:ℝ)^2)*(q^n/(1-q)) :=
      mul_le_mul hm hlog (abs_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem absolute_thermal_series (P b d2 d0 : ℝ) (hP : 0 < P)
    (hb : 0 ≤ b) (hb9 : b < 9) :
    Summable (fun n : ℕ => |thermal P b d2 d0 (n+3)|) := by
  let q := Real.exp (-P*Real.sqrt (1-b/9))
  have hq : 0 < q := Real.exp_pos _
  have hc : 0 < Real.sqrt (1-b/9) := Real.sqrt_pos.2 (by linarith)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hP) hc)
  have hn : ‖q‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hq]; exact hq1
  have hs : Summable (fun n : ℕ => (n:ℝ)^2*q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hn
  let C : ℝ := (|d2| + |d0|)/(1-q)
  have hsShift : Summable (fun n : ℕ => ((n+3:ℕ):ℝ)^2*q^(n+3)) :=
    by
      first
      | exact (summable_nat_add_iff 3).2 hs
      | exact hs.comp_injective (fun a b h => Nat.add_right_cancel h)
      | exact (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^2*q^n) 3).mpr hs
  have hsMajor : Summable (fun n : ℕ => C*((n+3:ℕ):ℝ)^2*q^(n+3)) := by
    have hscaled : Summable (fun n : ℕ => C*(((n+3:ℕ):ℝ)^2*q^(n+3))) :=
      hsShift.mul_left C
    simpa only [mul_assoc] using hscaled
  have hnonneg : ∀ n : ℕ, 0 ≤ |thermal P b d2 d0 (n+3)| :=
    fun n => abs_nonneg _
  have hle : ∀ n : ℕ, |thermal P b d2 d0 (n+3)| ≤ C*((n+3:ℕ):ℝ)^2*q^(n+3) := by
    intro n
    exact thermal_bound P b d2 d0 hP hb hb9 (n+3) (by omega)
  exact Summable.of_nonneg_of_le hnonneg hle hsMajor

end M15.Semantic504Batch8.JointZetaThermalConvergence20261201


#print axioms M15.Semantic504Batch8.JointZetaThermalConvergence20261201.gap_bound
#print axioms M15.Semantic504Batch8.JointZetaThermalConvergence20261201.log_bound
#print axioms M15.Semantic504Batch8.JointZetaThermalConvergence20261201.thermal_bound
#print axioms M15.Semantic504Batch8.JointZetaThermalConvergence20261201.absolute_thermal_series
