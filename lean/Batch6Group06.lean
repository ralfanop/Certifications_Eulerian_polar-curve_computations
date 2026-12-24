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

/- Historical replay, pinned toolchain adaptation: CentralSlopeGenerators.lean -/

noncomputable section
open Finset
open scoped PowerSeries

namespace M15.Semantic502Batch6.CentralSlopeGenerators

/-- Euler's even zeta value, normalized exactly as in the manuscript. -/
def lam (l : ℕ) : ℚ :=
  6^l * ((-1:ℚ)^(l+1) * 2^(2*l-1) * bernoulli (2*l)) /
    ((l:ℚ) * ((2*l).factorial:ℚ))

theorem lam_zeta (l : ℕ) (hl : l ≠ 0) :
    (lam l : ℝ) =
      6^l * (∑' n : ℕ, 1/(n:ℝ)^(2*l)) / ((l:ℝ)*Real.pi^(2*l)) := by
  rw [(hasSum_zeta_nat hl).tsum_eq]
  have hp : Real.pi ^ (2*l) ≠ 0 := by positivity
  have hf : ((2*l).factorial:ℝ) ≠ 0 := by positivity
  have hn : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  unfold lam
  push_cast
  field_simp [hp, hf, hn] <;> ring

end M15.Semantic502Batch6.CentralSlopeGenerators


/- Historical replay, pinned toolchain adaptation: Order20Assembly.lean -/

noncomputable section
open Filter Set
open scoped Topology

namespace M15.Semantic502Batch6.Order20Assembly

def remainder (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ) : ℝ :=
  F N - ∑ k ∈ Finset.range j, a k/N^k

def scaled (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ) : ℝ :=
  N^j * remainder a F j N

theorem scaled_succ (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ)
    (hN : 0 < N) :
    scaled a F j N = a j + scaled a F (j+1) N/N := by
  unfold scaled remainder
  rw [Finset.sum_range_succ, pow_succ]
  field_simp [ne_of_gt hN]
  <;> ring

/-- Exact splitting at order 30; this uses the actual Taylor remainder, not an abstract residual. -/
theorem remainder_split (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ)
    (hj : j ≤ 30) :
    remainder a F j N = remainder a F 30 N +
      ∑ i ∈ Finset.range (30-j), a (j+i)/N^(j+i) := by
  have h := Finset.sum_range_add (f := fun k => a k/N^k) j (30-j)
  rw [Nat.add_sub_of_le hj] at h
  unfold remainder
  rw [h]
  ring

theorem strict_envelope (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ)
    (hN : 0 < N) (ha : a j * a (j+1) < 0)
    (h1 : |scaled a F j N-a j| < |a j|)
    (h2 : |scaled a F (j+1) N-a (j+1)| < |a (j+1)|) :
    0 < scaled a F j N/a j ∧ scaled a F j N/a j < 1 := by
  have hs := scaled_succ a F j N hN
  rcases lt_or_ge (a j) 0 with hj | hj
  · have hnext : 0 < a (j+1) := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hj.le hh)) ha
    rw [abs_of_neg hj, abs_lt] at h1
    rw [abs_of_pos hnext, abs_lt] at h2
    have hsn : 0 < scaled a F (j+1) N := by linarith
    have hdiv := div_pos hsn hN
    constructor
    · exact div_pos_of_neg_of_neg (by linarith) hj
    · apply (div_lt_iff_of_neg hj).2
      linarith
  · have hj' : 0 < a j := by
      by_contra! hh
      have hz : a j=0 := le_antisymm hh hj
      simp [hz] at ha
    have hnext : a (j+1) < 0 := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg hj hh)) ha
    rw [abs_of_pos hj', abs_lt] at h1
    rw [abs_of_neg hnext, abs_lt] at h2
    have hsn : scaled a F (j+1) N < 0 := by linarith
    have hdiv := div_neg_of_neg_of_pos hsn hN
    constructor
    · exact div_pos (by linarith) hj'
    · apply (div_lt_one hj').2
      linarith

/-- Absolute envelope on the infinite tail, with no additive exponential term. -/
theorem absolute_envelope (a : ℕ → ℝ) (F : ℝ → ℝ) (j : ℕ) (N : ℝ)
    (hN : 0 < N) (ha : a j*a (j+1)<0)
    (h1 : |scaled a F j N-a j| < |a j|)
    (h2 : |scaled a F (j+1) N-a (j+1)| < |a (j+1)|) :
    |remainder a F j N| < |a j|/N^j := by
  obtain ⟨hpos,hlt⟩ := strict_envelope a F j N hN ha h1 h2
  have h := abs_lt.mpr (show -1 < scaled a F j N/a j ∧ _ from ⟨by linarith,hlt⟩)
  rw [abs_div] at h
  have han : a j ≠ 0 := by intro hz; simp [hz] at ha
  have hh := (div_lt_one (abs_pos.mpr han)).mp h
  unfold scaled at hh
  rw [abs_mul, abs_of_pos (pow_pos hN _)] at hh
  exact (lt_div_iff₀ (pow_pos hN _)).2 (by linarith)

def admissibleConstants (v : ℕ → ℝ) (nmin : ℕ) : Set ℝ :=
  {K | ∀ n ≥ nmin, v n ≤ K}

/-- Exact global minimax conclusion when the finite maximum is attained. -/
theorem finite_optimal (v : ℕ → ℝ) (nmin T nstar : ℕ) (K A : ℝ)
    (hn : nmin ≤ nstar) (hfin : ∀ n, nmin ≤ n → n < T → v n ≤ K)
    (htail : ∀ n ≥ T, v n ≤ A) (hAK : A ≤ K) (hattain : v nstar = K) :
    IsLeast (admissibleConstants v nmin) K := by
  constructor
  · intro n h
    by_cases ht : n<T
    · exact hfin n h ht
    · exact (htail n (by omega)).trans hAK
  · intro L hL
    exact hattain ▸ hL nstar hn

/-- Exact global minimax conclusion when the first omitted coefficient is the limit. -/
theorem asymptotic_optimal (v : ℕ → ℝ) (nmin T : ℕ) (A : ℝ)
    (hfin : ∀ n, nmin ≤ n → n < T → v n ≤ A)
    (htail : ∀ n ≥ T, v n ≤ A) (hlim : Tendsto v atTop (𝓝 A)) :
    IsLeast (admissibleConstants v nmin) A := by
  constructor
  · intro n h
    by_cases ht : n<T
    · exact hfin n h ht
    · exact htail n (by omega)
  · intro L hL
    apply le_of_tendsto hlim
    exact eventually_atTop.2 ⟨nmin,fun n hn => hL n hn⟩

end M15.Semantic502Batch6.Order20Assembly


#print axioms M15.Semantic502Batch6.CentralSlopeGenerators.lam_zeta
#print axioms M15.Semantic502Batch6.Order20Assembly.scaled_succ
#print axioms M15.Semantic502Batch6.Order20Assembly.remainder_split
#print axioms M15.Semantic502Batch6.Order20Assembly.strict_envelope
#print axioms M15.Semantic502Batch6.Order20Assembly.absolute_envelope
#print axioms M15.Semantic502Batch6.Order20Assembly.finite_optimal
#print axioms M15.Semantic502Batch6.Order20Assembly.asymptotic_optimal
