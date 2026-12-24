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

/- Historical source: AntipodalDirichletTraces20261201.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 855-equation edition, grav-antipodal-Zplus, Zminus, Zratio,
seven-eighths, sech. The actual absolutely convergent scalar Dirichlet
and exponential series with the prescribed angular multiplicities.
Identification with a geometric Hilbert-space trace and termwise
integration on the half-line are separate. -/
noncomputable section
namespace M15.Semantic504Batch8.AntipodalDirichletTraces20261201

def term (s : ℝ) (n : ℕ) : ℝ := 1/(n:ℝ)^s
def Z (s : ℝ) : ℝ := ∑' n : ℕ, term s n
def Zminus (s : ℝ) : ℝ := ∑' n : ℕ, term s (2*n)
def Zplus (s : ℝ) : ℝ := ∑' n : ℕ, term s (2*n+1)

theorem summable_term (s : ℝ) (hs : 1 < s) : Summable (term s) :=
  Real.summable_one_div_nat_rpow.mpr hs

theorem summable_even (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => term s (2*n)) :=
  (summable_term s hs).comp_injective (by intro a b h; omega)

theorem summable_odd (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => term s (2*n+1)) :=
  (summable_term s hs).comp_injective (by intro a b h; change 2*a+1=2*b+1 at h; omega)

theorem even_scaling (s : ℝ) (n : ℕ) :
    term s (2*n) = (1/(2:ℝ)^s)*term s n := by
  unfold term
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (Nat.cast_nonneg n)]
  rw [one_div, one_div, one_div, mul_inv_rev, mul_comm]

theorem even_trace (s : ℝ) : Zminus s = (1/(2:ℝ)^s)*Z s := by
  unfold Zminus Z
  simp_rw [even_scaling]
  rw [tsum_mul_left]

theorem odd_trace (s : ℝ) (hs : 1 < s) : Zplus s = (1-1/(2:ℝ)^s)*Z s := by
  have h : Zminus s + Zplus s = Z s :=
    tsum_even_add_odd (summable_even s hs) (summable_odd s hs)
  rw [even_trace] at h
  linarith [h]

theorem Z_pos (s : ℝ) (hs : 1 < s) : 0 < Z s := by
  have h := (summable_term s hs).le_tsum 1 (fun n _ => by unfold term; positivity)
  change term s 1 ≤ Z s at h
  have h1 : term s 1 = 1 := by simp [term]
  rw [h1] at h
  linarith

theorem trace_ratio (s : ℝ) (hs : 1 < s) :
    Zminus s/Zplus s = 1/((2:ℝ)^s-1) := by
  have hZ : Z s ≠ 0 := (Z_pos s hs).ne'
  have h2 : 1 < (2:ℝ)^s := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2n : (2:ℝ)^s ≠ 0 := by positivity
  have hd : (2:ℝ)^s-1 ≠ 0 := by linarith
  have h3 : 1-1/(2:ℝ)^s = ((2:ℝ)^s-1)/(2:ℝ)^s := by
    field_simp [h2n] <;> ring
  rw [even_trace, odd_trace s hs, h3]
  field_simp [hZ,h2n,hd] <;> ring

theorem fifth_trace_fractions :
    Zminus 3 = Z 3/8 ∧ Zplus 3 = 7*Z 3/8 ∧ Zminus 3/Zplus 3=1/7 := by
  have h := even_trace 3
  have h' := odd_trace 3 (by norm_num)
  have h'' := trace_ratio 3 (by norm_num)
  have hp : (2:ℝ)^(3:ℝ)=8 := by
    rw [show (3:ℝ)=(3:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hp] at h h' h''
  norm_num at h h' h''
  constructor
  · linarith
  constructor
  · linarith
  · exact h''

theorem exponential_trace (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (n:ℝ)*(-Real.exp (-2*t))^n)
      (-Real.exp (-2*t)/(1+Real.exp (-2*t))^2) := by
  have he : Real.exp (-2*t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hn : ‖-Real.exp (-2*t)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using he
  simpa only [sub_neg_eq_add] using hasSum_coe_mul_geometric_of_norm_lt_one hn

theorem sech_exponential (t : ℝ) :
    1/(Real.cosh t)^2 = 4*Real.exp (-2*t)/(1+Real.exp (-2*t))^2 := by
  have h : Real.exp (-2*t)=1/(Real.exp t)^2 := by
    rw [show -2*t=-(t+t) by ring, Real.exp_neg, Real.exp_add, pow_two, one_div]
  have hE := (Real.exp_pos t).ne'
  have hc := (Real.cosh_pos t).ne'
  have hden : 1+(Real.exp t)^2 ≠ 0 := by positivity
  rw [h, Real.cosh_eq, Real.exp_neg]
  field_simp [hE,hden] <;> ring

theorem signed_exponential_trace (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => -((n:ℝ)*(-Real.exp (-2*t))^n))
      (1/(4*(Real.cosh t)^2)) := by
  have h := (exponential_trace t ht).neg
  have he := sech_exponential t
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hden : 1+Real.exp (-2*t) ≠ 0 := by positivity
  convert h using 1
  field_simp [hc,hden] at he ⊢
  nlinarith

end M15.Semantic504Batch8.AntipodalDirichletTraces20261201


#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.summable_term
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.summable_even
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.summable_odd
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.even_scaling
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.even_trace
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.odd_trace
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.Z_pos
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.trace_ratio
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.fifth_trace_fractions
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.exponential_trace
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.sech_exponential
#print axioms M15.Semantic504Batch8.AntipodalDirichletTraces20261201.signed_exponential_trace
