import Mathlib
import SpecialImaginaryPoint.Section67ScalarCertificate

/-! M14 Proposition 6.2: relative spectral zeta difference at zero.
The finite relative zeta is the actual difference of spectral powers,
not a determinant defined to equal a product. Its derivative is computed
at zero, and the derivatives converge to the logarithm of the established
Euler product for each boundary condition. The holomorphic extension and
interchange of derivative and infinite summation are separate obligations. -/
noncomputable section
namespace Manuscript14.RelativeZeta
open Filter Topology Finset
open scoped BigOperators
open Manuscript14Section67

def shiftedPower (a s : ℝ) := Real.exp (-s*Real.log a)
def relativeTerm (a t s : ℝ) := shiftedPower (a+t) s-shiftedPower a s
def relativeTruncation (a : ℕ → ℝ) (t : ℝ) (N : ℕ) (s : ℝ) :=
  ∑ n ∈ Finset.range N, relativeTerm (a n) t s

def dirichletLambda (n : ℕ) : ℝ := Real.pi^2*((n:ℝ)+1)^2
def mixedLambda (n : ℕ) : ℝ := Real.pi^2*((n:ℝ)+1/2)^2

theorem dirichletLambda_pos (n : ℕ) : 0 < dirichletLambda n := by
  unfold dirichletLambda
  positivity

theorem mixedLambda_pos (n : ℕ) : 0 < mixedLambda n := by
  unfold mixedLambda
  positivity

theorem relativeTerm_zero (a t : ℝ) : relativeTerm a t 0=0 := by
  simp [relativeTerm,shiftedPower]

theorem shiftedPower_derivative (a s : ℝ) :
    HasDerivAt (shiftedPower a) (-Real.log a*shiftedPower a s) s := by
  have h := ((hasDerivAt_id s).neg.mul_const (Real.log a)).exp
  convert h using 1
  · funext u
    simp [shiftedPower]
  · simp [shiftedPower]
    <;> ring

theorem relativeTerm_derivative_zero (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (relativeTerm a t) (-Real.log (1+t/a)) 0 := by
  have h := (shiftedPower_derivative (a+t) 0).sub (shiftedPower_derivative a 0)
  have hp : 0 < a+t := by linarith
  have he : 1+t/a=(a+t)/a := by field_simp [ha.ne'] <;> ring
  convert h using 1
  · rfl
  · rw [he,Real.log_div hp.ne' ha.ne']
    simp [shiftedPower] <;> ring

theorem relativeTruncation_derivative_zero (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    HasDerivAt (relativeTruncation a t N)
      (-(∑ n ∈ Finset.range N, Real.log (1+t/a n))) 0 := by
  induction N with
  | zero =>
    have he : relativeTruncation a t 0 = fun _ : ℝ => (0:ℝ) := by
      funext u
      simp [relativeTruncation]
    rw [he]
    simpa using (hasDerivAt_const (0:ℝ) (0:ℝ))
  | succ N ih =>
    have he : relativeTruncation a t (N+1) =
        fun s => relativeTruncation a t N s+relativeTerm (a N) t s := by
      funext s
      exact Finset.sum_range_succ _ _
    rw [he,Finset.sum_range_succ,neg_add]
    exact ih.add (relativeTerm_derivative_zero (a N) t (ha N) ht)

theorem relativeTruncation_zero (a : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    relativeTruncation a t N 0=0 := by
  simp [relativeTruncation,relativeTerm_zero]

theorem log_sum_eq_log_prod (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) (N : ℕ) :
    (∑ n ∈ Finset.range N, Real.log (f n)) =
      Real.log (∏ n ∈ Finset.range N, f n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.prod_range_succ,ih,Real.log_mul]
    · exact (Finset.prod_pos (fun n _ => hf n)).ne'
    · exact (hf N).ne'

theorem log_sum_limit (f : ℕ → ℝ) (hf : ∀ n, 0 < f n)
    (p : ℝ) (hp : 0 < p) (h : HasProd f p) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Real.log (f n))
      atTop (𝓝 (Real.log p)) := by
  have hprod : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, f n) atTop (𝓝 p) :=
    h.multipliable.hasProd_iff_tendsto_nat.mp h
  have hc := (Real.continuousAt_log hp.ne').tendsto.comp hprod
  simpa only [Function.comp_def,← log_sum_eq_log_prod f hf] using hc

theorem relativeDerivative_limit (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (t : ℝ) (ht : 0 ≤ t) (p : ℝ) (hp : 0 < p)
    (h : HasProd (fun n => 1+t/a n) p) :
    Tendsto (fun N : ℕ => deriv (relativeTruncation a t N) 0) atTop
      (𝓝 (-Real.log p)) := by
  have hpos (n : ℕ) : 0 < 1+t/a n := by
    have hn := div_nonneg ht (ha n).le
    linarith
  have hh := (log_sum_limit _ hpos p hp h).neg
  simpa only [(relativeTruncation_derivative_zero a ha t ht _).deriv] using hh

theorem dirichlet_relativeDerivative_limit (x : ℝ) (hx : 0 < x) :
    Tendsto (fun N : ℕ => deriv (relativeTruncation dirichletLambda (x^2) N) 0)
      atTop (𝓝 (-Real.log (Real.sinh x/x))) := by
  apply relativeDerivative_limit dirichletLambda dirichletLambda_pos _ (sq_nonneg x)
  · exact div_pos (Real.sinh_pos_iff.mpr hx) hx
  · exact hasProd_sinh x hx.ne'

theorem mixed_relativeDerivative_limit (x : ℝ) (hx : 0 < x) :
    Tendsto (fun N : ℕ => deriv (relativeTruncation mixedLambda (x^2) N) 0)
      atTop (𝓝 (-Real.log (Real.cosh x))) := by
  apply relativeDerivative_limit mixedLambda mixedLambda_pos _ (sq_nonneg x)
  · exact Real.cosh_pos x
  · exact hasProd_cosh x hx.ne'

#print axioms dirichletLambda_pos
#print axioms mixedLambda_pos
#print axioms relativeTerm_zero
#print axioms shiftedPower_derivative
#print axioms relativeTerm_derivative_zero
#print axioms relativeTruncation_derivative_zero
#print axioms relativeTruncation_zero
#print axioms log_sum_eq_log_prod
#print axioms log_sum_limit
#print axioms relativeDerivative_limit
#print axioms dirichlet_relativeDerivative_limit
#print axioms mixed_relativeDerivative_limit
end Manuscript14.RelativeZeta
