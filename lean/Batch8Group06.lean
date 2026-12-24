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

/- Historical source: EBJacobiCubical.lean; manually checked semantic scope recorded in ledger. -/

noncomputable section
open Finset

namespace M15.Semantic504Batch8.EBJacobiCubical

def volume (n : ℕ) (x : ℝ) : ℝ := x*(x+n)^(n-1)/(n.factorial:ℝ)
def reducedVolume (n : ℕ) (x : ℝ) : ℝ := (x+n)^(n-1)/(n.factorial:ℝ)

theorem reduced_positive (n : ℕ) (hn : 0<n) (x : ℝ) (hx : 0≤x) :
    0<reducedVolume n x := by
  unfold reducedVolume
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  positivity

theorem log_reduced (n : ℕ) (x : ℝ) (hx : 0<x+n) :
    Real.log (reducedVolume n x) =
      ((n-1:ℕ):ℝ)*Real.log (x+n)-Real.log (n.factorial:ℝ) := by
  unfold reducedVolume
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow]

theorem log_reduced_deriv (n : ℕ) (x : ℝ) (hx : 0<x+n) :
    deriv (fun t => Real.log (reducedVolume n t)) x = ((n-1:ℕ):ℝ)/(x+n) := by
  have hloc : (fun t : ℝ => Real.log (reducedVolume n t)) =ᶠ[nhds x]
      (fun t => ((n-1:ℕ):ℝ)*Real.log (t+n)-Real.log (n.factorial:ℝ)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
      (Ioi_mem_nhds hx)] with t ht
    exact log_reduced n t ht
  rw [hloc.deriv_eq]
  have h := ((Real.hasDerivAt_log (ne_of_gt hx)).comp x
    ((hasDerivAt_id x).add_const (n:ℝ)))
  have h' := (h.const_mul ((n-1:ℕ):ℝ)).sub_const (Real.log (n.factorial:ℝ))
  simpa [Function.comp_def,div_eq_mul_inv] using h'.deriv

theorem normalized_volume_count (n : ℕ) :
    (n.factorial:ℝ)*volume n 1=(n+1:ℝ)^(n-1) := by
  unfold volume
  rw [one_mul,mul_div_cancel₀ _ (by positivity : (n.factorial:ℝ)≠0)]
  congr 1
  ring

theorem volume_inverse_link (n : ℕ) (hn : 1≤n) :
    (n.factorial:ℝ)*volume n 1/(n+1:ℝ)^(n+1)=1/(n+1:ℝ)^2 := by
  rw [normalized_volume_count,show n+1=n-1+2 by omega,pow_add]
  field_simp
  <;> ring

def variance (n : ℝ) : ℝ := n*(n-1)/(n+1)^2

/-- Exact endpoint kernel summands of the two imported Jacobi normalizations. -/
def jacobiTerm (beta j : ℕ) : ℝ := ((j:ℝ)+1)*(2*(j:ℝ)+beta+2)*((j:ℝ)+beta+1)

theorem jacobi_sum_zero (N : ℕ) :
    (∑ j ∈ range (N+1), jacobiTerm 0 j) = ((N:ℝ)+1)^2*((N:ℝ)+2)^2/2 := by
  induction N with
  | zero => norm_num [jacobiTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold jacobiTerm
    push_cast
    ring

theorem jacobi_sum_one (N : ℕ) :
    (∑ j ∈ range (N+1), jacobiTerm 1 j) =
      ((N:ℝ)+1)*((N:ℝ)+2)^2*((N:ℝ)+3)/2 := by
  induction N with
  | zero => norm_num [jacobiTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold jacobiTerm
    push_cast
    ring

/-- Pointwise comparison of the exact logarithmic weight with both Jacobi weights. -/
theorem jacobi_weights (x : ℝ) (hx : 0<x) (hx1 : x≤1) :
    x*(1-x)≤x*Real.log (1/x) ∧ x*Real.log (1/x)≤1-x := by
  rw [one_div,Real.log_inv]
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h2
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · have h := mul_le_mul_of_nonneg_left h2 hx.le
    have he : x*(x⁻¹-1)=1-x := by field_simp [ne_of_gt hx] <;> ring
    rwa [he] at h

def lower (m : ℝ) (N : ℕ) : ℝ :=
  2*m^2/(((N:ℝ)+1)*((N:ℝ)+2)^2*((N:ℝ)+3))
def upper (m : ℝ) (N : ℕ) : ℝ :=
  2*m^2/(((N:ℝ)+1)^2*((N:ℝ)+2)^2)

theorem jacobi_bounds_order (m : ℝ) (N : ℕ) : lower m N≤upper m N := by
  unfold lower upper
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h : 0≤((N:ℝ)+1)*((N:ℝ)+2)^2 := by positivity
  have h' := mul_nonneg h (show 0≤(N:ℝ)+3-((N:ℝ)+1) by linarith)
  nlinarith

/-- The reciprocal finite Jacobi sums are exactly the stated quartic bounds. -/
theorem jacobi_reciprocals (m : ℝ) (N : ℕ) :
    m^2/(∑ j ∈ range (N+1),jacobiTerm 1 j)=lower m N ∧
    m^2/(∑ j ∈ range (N+1),jacobiTerm 0 j)=upper m N := by
  rw [jacobi_sum_one,jacobi_sum_zero]
  unfold lower upper
  constructor <;> field_simp <;> ring

end M15.Semantic504Batch8.EBJacobiCubical


#print axioms M15.Semantic504Batch8.EBJacobiCubical.reduced_positive
#print axioms M15.Semantic504Batch8.EBJacobiCubical.log_reduced
#print axioms M15.Semantic504Batch8.EBJacobiCubical.log_reduced_deriv
#print axioms M15.Semantic504Batch8.EBJacobiCubical.normalized_volume_count
#print axioms M15.Semantic504Batch8.EBJacobiCubical.volume_inverse_link
#print axioms M15.Semantic504Batch8.EBJacobiCubical.jacobi_sum_zero
#print axioms M15.Semantic504Batch8.EBJacobiCubical.jacobi_sum_one
#print axioms M15.Semantic504Batch8.EBJacobiCubical.jacobi_weights
#print axioms M15.Semantic504Batch8.EBJacobiCubical.jacobi_bounds_order
#print axioms M15.Semantic504Batch8.EBJacobiCubical.jacobi_reciprocals
