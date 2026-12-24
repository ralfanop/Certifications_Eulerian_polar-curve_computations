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

/- Historical source: AntipodalCoefficientDomains20261201.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 855-equation edition, grav-antipodal-D, intertwine, laplace,
projectors and commute. Actual dependent angular coefficient families
and square-summability graph domains. No identification with geometric
spherical harmonics is assumed as a theorem. -/
noncomputable section
namespace M15.Semantic504Batch8.AntipodalCoefficientDomains20261201

variable (V : ℕ → Type*) [∀ l, NormedAddCommGroup (V l)]
  [∀ l, NormedSpace ℝ (V l)]

def evenProj (f : ∀ l, V l) : ∀ l, V l :=
  fun l => if l % 2 = 0 then f l else 0

def oddProj (f : ∀ l, V l) : ∀ l, V l :=
  fun l => if l % 2 = 0 then 0 else f l

def antipode (f : ∀ l, V l) : ∀ l, V l :=
  fun l => (-1:ℝ)^l • f l

def diag (s : ℕ → ℝ) (f : ∀ l, V l) : ∀ l, V l :=
  fun l => s l • f l

def squareSummable (f : ∀ l, V l) : Prop :=
  Summable (fun l => ‖f l‖^2)

def graphDomain (A : ∀ l, V l →ₗ[ℝ] V l) (f : ∀ l, V l) : Prop :=
  squareSummable V f ∧ squareSummable V (fun l => A l (f l))

theorem degree_sqrt (l : ℕ) :
    Real.sqrt ((l:ℝ)*((l:ℝ)+2)+1) = (l:ℝ)+1 := by
  rw [show (l:ℝ)*((l:ℝ)+2)+1=((l:ℝ)+1)^2 by ring,
    Real.sqrt_sq (by positivity)]

theorem spectral_square (f : ∀ l, V l) :
    diag V (fun l => (l:ℝ)+1) (diag V (fun l => (l:ℝ)+1) f) =
      fun l => diag V (fun l => (l:ℝ)*((l:ℝ)+2)) f l+f l := by
  funext l
  simp only [diag, smul_smul, ← add_smul, one_smul]
  calc
    (((l:ℝ)+1)*((l:ℝ)+1)) • f l =
      ((l:ℝ)*((l:ℝ)+2)+1) • f l := by congr 1 <;> ring
    _ = _ := by rw [add_smul, one_smul]

theorem sign_mod_two (l : ℕ) :
    (-1:ℝ)^l = if l % 2 = 0 then 1 else -1 := by
  have hl : l % 2 + 2*(l/2) = l := Nat.mod_add_div l 2
  have hr : l % 2 < 2 := Nat.mod_lt _ (by decide)
  conv_lhs => rw [← hl, pow_add, pow_mul]
  have h : (-1:ℝ)^2 = 1 := by norm_num
  rw [h, one_pow, mul_one]
  split_ifs with he
  · rw [he, pow_zero]
  · have hh : l % 2 = 1 := by omega
    rw [hh, pow_one]

theorem complementary (f : ∀ l, V l) :
    (fun l => evenProj V f l+oddProj V f l) = f := by
  funext l
  by_cases h : l%2=0 <;> simp [evenProj,oddProj,h]

theorem even_idempotent (f : ∀ l, V l) :
    evenProj V (evenProj V f) = evenProj V f := by
  funext l
  by_cases h : l%2=0 <;> simp [evenProj,h]

theorem odd_idempotent (f : ∀ l, V l) :
    oddProj V (oddProj V f) = oddProj V f := by
  funext l
  by_cases h : l%2=0 <;> simp [oddProj,h]

theorem antipode_difference (f : ∀ l, V l) :
    antipode V f = fun l => evenProj V f l-oddProj V f l := by
  funext l
  simp only [antipode,sign_mod_two]
  by_cases h : l%2=0 <;> simp [evenProj,oddProj,h]

theorem antipode_involution (f : ∀ l, V l) :
    antipode V (antipode V f) = f := by
  funext l
  simp only [antipode,smul_smul,sign_mod_two]
  by_cases h : l%2=0 <;> simp [h]

theorem even_commutes (A : ∀ l, V l →ₗ[ℝ] V l) (f : ∀ l, V l) :
    evenProj V (fun l => A l (f l)) = fun l => A l (evenProj V f l) := by
  funext l
  by_cases h : l%2=0 <;> simp [evenProj,h]

theorem odd_commutes (A : ∀ l, V l →ₗ[ℝ] V l) (f : ∀ l, V l) :
    oddProj V (fun l => A l (f l)) = fun l => A l (oddProj V f l) := by
  funext l
  by_cases h : l%2=0 <;> simp [oddProj,h]

theorem even_summable (f : ∀ l, V l) (hf : squareSummable V f) :
    squareSummable V (evenProj V f) := by
  unfold squareSummable at *
  apply Summable.of_nonneg_of_le (fun l => sq_nonneg _)
    (fun l => ?_) hf
  by_cases h : l%2=0 <;> simp [evenProj,h,sq_nonneg]

theorem odd_summable (f : ∀ l, V l) (hf : squareSummable V f) :
    squareSummable V (oddProj V f) := by
  unfold squareSummable at *
  apply Summable.of_nonneg_of_le (fun l => sq_nonneg _)
    (fun l => ?_) hf
  by_cases h : l%2=0 <;> simp [oddProj,h,sq_nonneg]

theorem even_domain (A : ∀ l, V l →ₗ[ℝ] V l) (f : ∀ l, V l)
    (hf : graphDomain V A f) : graphDomain V A (evenProj V f) := by
  refine ⟨even_summable V f hf.1, ?_⟩
  rw [← even_commutes V A f]
  exact even_summable V _ hf.2

theorem odd_domain (A : ∀ l, V l →ₗ[ℝ] V l) (f : ∀ l, V l)
    (hf : graphDomain V A f) : graphDomain V A (oddProj V f) := by
  refine ⟨odd_summable V f hf.1, ?_⟩
  rw [← odd_commutes V A f]
  exact odd_summable V _ hf.2

end M15.Semantic504Batch8.AntipodalCoefficientDomains20261201


#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.degree_sqrt
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.spectral_square
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.sign_mod_two
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.complementary
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.even_idempotent
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.odd_idempotent
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.antipode_difference
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.antipode_involution
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.even_commutes
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.odd_commutes
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.even_summable
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.odd_summable
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.even_domain
#print axioms M15.Semantic504Batch8.AntipodalCoefficientDomains20261201.odd_domain
