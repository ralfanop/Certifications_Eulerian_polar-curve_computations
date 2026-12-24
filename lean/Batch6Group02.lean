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

/- Historical replay, pinned toolchain adaptation: CuspQuotientLimit.lean -/
/-
Manuscript 15 — genuine punctured-neighbourhood limit of the cusp
quotient, conditional only on the two precise characteristic-function
asymptotic inputs. This is a Filter.Tendsto proof, not merely a
rational-expression simplification.

The remaining probabilistic lemma is to establish the normalized
second-order characteristic-function expansion from finite variance.
-/

open Filter Topology
noncomputable section
namespace M15.Semantic502Batch6.CuspQuotientLimit

def cuspX (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * t * (1 - f (2 * t))

def cuspY (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * t ^ 2 / 2 * (f t) ^ 2

def cuspQ (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (cuspX a f t) ^ 2 / (cuspY a f t) ^ 3

/-- Exact factorisation of the quotient for any nonzero scale,
    nonzero parameter and nonvanishing characteristic value. -/
theorem cusp_quotient_factorization
    (a t : ℝ) (f : ℝ → ℝ)
    (ha : a ≠ 0) (ht : t ≠ 0) (hf : f t ≠ 0) :
    cuspQ a f t =
      (8 / a) * (((1 - f (2 * t)) / t ^ 2) ^ 2 / (f t) ^ 6) := by
  unfold cuspQ cuspX cuspY
  field_simp [ha, ht, hf]
  <;> ring

/-- The full cusp quotient limit follows from the true real
    second-moment characteristic asymptotics. The hypotheses are
    explicit rather than an unproved implicit measure-theoretic step. -/
theorem cusp_quotient_tendsto
    (a sigma2 : ℝ) (f : ℝ → ℝ)
    (ha : a ≠ 0)
    (hsecond :
      Tendsto (fun t : ℝ => (1 - f (2 * t)) / t ^ 2)
        (nhdsWithin 0 ({0}ᶜ)) (𝓝 (2 * sigma2)))
    (hzero :
      Tendsto f (nhdsWithin 0 ({0}ᶜ)) (𝓝 1)) :
    Tendsto (cuspQ a f)
      (nhdsWithin 0 ({0}ᶜ))
      (𝓝 (32 * sigma2 ^ 2 / a)) := by
  let L := nhdsWithin (0 : ℝ) ({0}ᶜ)
  have hpow : Tendsto
      (fun t : ℝ => ((1 - f (2 * t)) / t ^ 2) ^ 2)
      L (𝓝 ((2 * sigma2) ^ 2)) := hsecond.pow 2
  have hf6 : Tendsto (fun t : ℝ => (f t) ^ 6)
      L (𝓝 ((1 : ℝ) ^ 6)) := hzero.pow 6
  have hdiv : Tendsto
      (fun t : ℝ =>
        (8 / a) * (((1 - f (2 * t)) / t ^ 2) ^ 2 / (f t) ^ 6))
      L
      (𝓝 ((8 / a) * (((2 * sigma2) ^ 2) / ((1 : ℝ) ^ 6)))) :=
    tendsto_const_nhds.mul (hpow.div hf6 (by norm_num))
  have hnonzero_t : ∀ᶠ t : ℝ in L, t ≠ 0 := by
    change ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) ({0}ᶜ), t ≠ 0
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have hnonzero_f : ∀ᶠ t : ℝ in L, f t ≠ 0 :=
    hzero.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
  have hcongr : (cuspQ a f) =ᶠ[L]
      (fun t : ℝ =>
        (8 / a) * (((1 - f (2 * t)) / t ^ 2) ^ 2 / (f t) ^ 6)) := by
    filter_upwards [hnonzero_t, hnonzero_f] with t ht hf
    exact cusp_quotient_factorization a t f ha ht hf
  have hlim := hdiv.congr' hcongr.symm
  convert hlim using 1 <;> ring


end M15.Semantic502Batch6.CuspQuotientLimit

/- Historical replay, pinned toolchain adaptation: HigherCuspArithmetic.lean -/
/-
Manuscript 15 — formal arithmetic core of the fourth-moment cusp and
convolution-hierarchy formulas. Exact polynomial identities only.

No analytic limits, asymptotic error estimates, or probabilistic
moment existence are asserted or imported into these theorems.
-/

noncomputable section
namespace M15.Semantic502Batch6.HigherCuspArithmetic

/-- In the centred-uniform convolution model, the fourth-moment
    arithmetic coming from independent summands simplifies to the
    polynomial displayed in the manuscript. The combinatorial/probability
    derivation of the first expression is a separate obligation. -/
theorem uniform_sum_fourth_moment_arithmetic (M : ℝ) :
    M / 80 + 6 * (M * (M - 1) / 2) * (1 / 12 : ℝ) ^ 2 =
      (5 * M ^ 2 - 2 * M) / 240 := by
  ring

/-- The leading normalized cusp quotient after substituting
    sigma_M² = M/12; the proof is purely algebraic. -/
theorem uniform_sum_leading_cusp_arithmetic (M a : ℝ) :
    32 * (M / 12) ^ 2 / a = 2 * M ^ 2 / (9 * a) := by
  ring

/-- Algebraic substitution of sigma_M² and m4_M into the universal
    fourth-moment correction 3 sigma² - 2 m4/(3 sigma²). -/
theorem uniform_sum_quadratic_cusp_arithmetic (M : ℝ) (hM : M ≠ 0) :
    3 * (M / 12) -
      2 * ((5 * M ^ 2 - 2 * M) / 240) / (3 * (M / 12)) =
        (5 * M + 4) / 60 := by
  field_simp [hM]
  <;> ring

/-- Inversion of the quadratic cusp-correction coefficient: if
    b = 3 sigma² - 2 m4/(3 sigma²), then the fourth moment is
    algebraically determined for nonzero variance. -/
theorem fourth_moment_recovery_arithmetic (sigma2 m4 b : ℝ)
    (hs : sigma2 ≠ 0)
    (hb : b = 3 * sigma2 - 2 * m4 / (3 * sigma2)) :
    m4 = (3 * sigma2 / 2) * (3 * sigma2 - b) := by
  rw [hb]
  field_simp [hs]
  <;> ring


end M15.Semantic502Batch6.HigherCuspArithmetic

/- Historical replay, pinned toolchain adaptation: EWMomentUniqueness.lean -/
noncomputable section
open Finset
namespace M15.Semantic502Batch6.EWMomentUniqueness
def coeff (m : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), m i*m (n-i)
theorem triangular (m : ℕ → ℝ) (hm : m 0=1) (n : ℕ) (hn : 0 < n) :
    coeff m n=2*m n+∑ i ∈ range (n-1), m (i+1)*m (n-(i+1)) := by
  unfold coeff
  rw [sum_range_succ]
  have he : n-1+1=n := by omega
  have hs : (∑ x ∈ range n, m x*m (n-x)) =
      (∑ i ∈ range (n-1), m (i+1)*m (n-(i+1)))+m 0*m (n-0) := by
    calc
      _ = ∑ x ∈ range (n-1+1), m x*m (n-x) := by rw [he]
      _ = _ := by rw [sum_range_succ']
  rw [hs]
  simp [hm]
  ring
theorem square_coeff_injective (m v : ℕ → ℝ) (hm : m 0=1) (hv : v 0=1)
    (h : ∀ n, coeff m n=coeff v n) : m=v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,hm,hv]
    · have hp : 0 < n := Nat.pos_of_ne_zero hn
      have hsum : (∑ i ∈ range (n-1), m (i+1)*m (n-(i+1))) =
          ∑ i ∈ range (n-1), v (i+1)*v (n-(i+1)) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [ih (i+1) (by omega),ih (n-(i+1)) (by omega)]
      have he := h n
      rw [triangular m hm n hp,triangular v hv n hp,hsum] at he
      linarith
theorem normalized_moments_injective (m v : ℕ → ℝ)
    (h : ∀ n, m n/((Nat.factorial (2*n)):ℝ)=v n/((Nat.factorial (2*n)):ℝ)) : m=v := by
  funext n
  have hd : ((Nat.factorial (2*n)):ℝ) ≠ 0 := by positivity
  have he := h n
  field_simp [hd] at he
  exact he
theorem inverse_jet_injective (m v : ℕ → ℝ) (P : ℕ → (ℕ → ℝ) → ℝ)
    (hP : ∀ n f g, (∀ k<n, f k=g k) → P n f=P n g)
    (h : ∀ n, ((2*n+2:ℕ):ℝ)*(2*n+1)*m n+P n m=
      ((2*n+2:ℕ):ℝ)*(2*n+1)*v n+P n v) : m=v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp := hP n m v ih
    have he := h n
    rw [hp] at he
    have hc : 0 < ((2*n+2:ℕ):ℝ)*(2*n+1) := by positivity
    nlinarith
end M15.Semantic502Batch6.EWMomentUniqueness

/- Historical replay, pinned toolchain adaptation: UniformMoments.lean -/
/-
Manuscript 15 — exact Lebesgue moments of the centred uniform law.

Every integral is a literal intervalIntegral, not a substituted
rational constant. The interval [-1/2,1/2] has total mass 1.
These proofs supply the moment values used by the manuscript's
fourth-order cusp and uniform-convolution formulas.

They do not assert independence, existence of a probability measure
instance, or a probabilistic convolution theorem.
-/

open Real MeasureTheory
noncomputable section
namespace M15.Semantic502Batch6.UniformMoments

theorem centred_uniform_mass :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), (1 : ℝ)) = 1 := by
  norm_num

theorem centred_uniform_first_moment :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), x ^ 1) = 0 := by
  rw [integral_pow]
  norm_num

theorem centred_uniform_second_moment :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), x ^ 2) = 1 / 12 := by
  rw [integral_pow]
  norm_num

theorem centred_uniform_third_moment :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), x ^ 3) = 0 := by
  rw [integral_pow]
  norm_num

theorem centred_uniform_fourth_moment :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), x ^ 4) = 1 / 80 := by
  rw [integral_pow]
  norm_num

theorem centred_uniform_sixth_moment :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), x ^ 6) = 1 / 448 := by
  rw [integral_pow]
  norm_num

/-- The exact fourth cumulant is negative, -1/120, for the uniform law. -/
theorem centred_uniform_fourth_cumulant :
    (1 / 80 : ℝ) - 3 * (1 / 12 : ℝ) ^ 2 = -(1 / 120 : ℝ) := by
  norm_num


end M15.Semantic502Batch6.UniformMoments

#print axioms M15.Semantic502Batch6.CuspQuotientLimit.cusp_quotient_factorization
#print axioms M15.Semantic502Batch6.CuspQuotientLimit.cusp_quotient_tendsto
#print axioms M15.Semantic502Batch6.HigherCuspArithmetic.uniform_sum_fourth_moment_arithmetic
#print axioms M15.Semantic502Batch6.HigherCuspArithmetic.uniform_sum_leading_cusp_arithmetic
#print axioms M15.Semantic502Batch6.HigherCuspArithmetic.uniform_sum_quadratic_cusp_arithmetic
#print axioms M15.Semantic502Batch6.HigherCuspArithmetic.fourth_moment_recovery_arithmetic
#print axioms M15.Semantic502Batch6.EWMomentUniqueness.triangular
#print axioms M15.Semantic502Batch6.EWMomentUniqueness.square_coeff_injective
#print axioms M15.Semantic502Batch6.EWMomentUniqueness.normalized_moments_injective
#print axioms M15.Semantic502Batch6.EWMomentUniqueness.inverse_jet_injective
#print axioms M15.Semantic502Batch6.UniformMoments.centred_uniform_mass
#print axioms M15.Semantic502Batch6.UniformMoments.centred_uniform_first_moment
#print axioms M15.Semantic502Batch6.UniformMoments.centred_uniform_second_moment
#print axioms M15.Semantic502Batch6.UniformMoments.centred_uniform_third_moment
#print axioms M15.Semantic502Batch6.UniformMoments.centred_uniform_fourth_moment
#print axioms M15.Semantic502Batch6.UniformMoments.centred_uniform_sixth_moment
#print axioms M15.Semantic502Batch6.UniformMoments.centred_uniform_fourth_cumulant

noncomputable section
namespace M15.Semantic502Batch6.Direct2

theorem square_root_recurrence (h : ℕ → ℝ) (b : ℝ) (k : ℕ)
    (hb : b = 2*h k + ∑ i ∈ Finset.Ico 1 k, h i*h (k-i)) :
    h k = (b - ∑ i ∈ Finset.Ico 1 k, h i*h (k-i))/2 := by linarith
theorem sixth_quotient_coefficient (v w z : ℝ) (hv : v ≠ 0) :
    (3*v/2-w/(3*v))^2+2*(3*v^2/2-5*w/8+2*z/(45*v)) =
    21*v^2/4-9*w/4+w^2/(9*v^2)+4*z/(45*v) := by
  field_simp [hv] <;> ring

end M15.Semantic502Batch6.Direct2
#print axioms M15.Semantic502Batch6.Direct2.square_root_recurrence
#print axioms M15.Semantic502Batch6.Direct2.sixth_quotient_coefficient
