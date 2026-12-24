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

/- Historical source: MadelungGeneralLattice20261203.lean; manually checked semantic scope recorded in ledger. -/

noncomputable section
open scoped BigOperators
namespace M15.Semantic504Batch8.MadelungGeneralLattice20261203

/-- Equation (426): integral cubic lattice and its squared Euclidean norm. -/
def normSq {n : ℕ} (k : Fin n → ℤ) : ℤ := ∑ i, k i ^ 2

def parity {n : ℕ} (k : Fin n → ℤ) : ZMod 2 :=
  ∑ i, (k i : ZMod 2)

def shellSign (m : ℤ) : ℂ := if (m : ZMod 2) = 0 then 1 else -1

def alternatingSign {n : ℕ} (k : Fin n → ℤ) : ℂ :=
  if parity k = 0 then 1 else -1

theorem normSq_nonneg {n : ℕ} (k : Fin n → ℤ) : 0 ≤ normSq k := by
  unfold normSq
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (k i))

theorem normSq_eq_zero_iff {n : ℕ} (k : Fin n → ℤ) :
    normSq k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    have hle : k i ^ 2 ≤ normSq k := by
      unfold normSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
    have hz : k i ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    rw [pow_two, mul_eq_zero] at hz
    exact hz.elim id id
  · rintro rfl
    simp [normSq]

theorem normSq_pos_of_ne_zero {n : ℕ} (k : Fin n → ℤ) (hk : k ≠ 0) :
    0 < normSq k :=
  lt_of_le_of_ne (normSq_nonneg k) (Ne.symm (fun h => hk ((normSq_eq_zero_iff k).1 h)))

/-- The sign is constant on each norm shell, in every dimension. -/
theorem parity_eq_normSq {n : ℕ} (k : Fin n → ℤ) :
    parity k = (normSq k : ZMod 2) := by
  have h : ∀ x : ZMod 2, x ^ 2 = x := by decide
  unfold parity normSq
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  exact (h (k i : ZMod 2)).symm

theorem alternatingSign_eq_shellSign {n : ℕ} (k : Fin n → ℤ) :
    alternatingSign k = shellSign (normSq k) := by
  unfold alternatingSign shellSign
  rw [parity_eq_normSq]

/-- The summand, with the origin excluded by a subtype. The complex power
uses the positive real squared norm. No convergence is asserted by tsum. -/
def latticeTerm {n : ℕ} (s : ℂ) (k : {k : Fin n → ℤ // k ≠ 0}) : ℂ :=
  alternatingSign k.val / (Complex.cpow (normSq k.val : ℂ) s)

def madelung (n : ℕ) (s : ℂ) : ℂ :=
  ∑' k : {k : Fin n → ℤ // k ≠ 0}, latticeTerm s k

theorem latticeTerm_shell {n : ℕ} (s : ℂ)
    (k : {k : Fin n → ℤ // k ≠ 0}) :
    latticeTerm s k = shellSign (normSq k.val) /
      (Complex.cpow (normSq k.val : ℂ) s) := by
  unfold latticeTerm
  rw [alternatingSign_eq_shellSign]

/-- Exact finite shell regrouping, independently of analytic convergence. -/
theorem finite_shell_sum {n : ℕ} (s : ℂ)
    (S : Finset {k : Fin n → ℤ // k ≠ 0}) (m : ℤ)
    (hm : ∀ k ∈ S, normSq k.val = m) :
    (∑ k ∈ S, latticeTerm s k) =
      (S.card : ℂ) * (shellSign m / Complex.cpow (m : ℂ) s) := by
  calc
    (∑ k ∈ S, latticeTerm s k) =
        ∑ k ∈ S, (shellSign m / Complex.cpow (m : ℂ) s) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [latticeTerm_shell, hm k hk]
    _ = _ := by simp [nsmul_eq_mul]

end M15.Semantic504Batch8.MadelungGeneralLattice20261203


#print axioms M15.Semantic504Batch8.MadelungGeneralLattice20261203.normSq_nonneg
#print axioms M15.Semantic504Batch8.MadelungGeneralLattice20261203.normSq_eq_zero_iff
#print axioms M15.Semantic504Batch8.MadelungGeneralLattice20261203.normSq_pos_of_ne_zero
#print axioms M15.Semantic504Batch8.MadelungGeneralLattice20261203.parity_eq_normSq
#print axioms M15.Semantic504Batch8.MadelungGeneralLattice20261203.alternatingSign_eq_shellSign
#print axioms M15.Semantic504Batch8.MadelungGeneralLattice20261203.latticeTerm_shell
#print axioms M15.Semantic504Batch8.MadelungGeneralLattice20261203.finite_shell_sum
