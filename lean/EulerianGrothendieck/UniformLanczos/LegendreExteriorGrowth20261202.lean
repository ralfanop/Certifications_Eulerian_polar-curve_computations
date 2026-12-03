import UniformLanczos.LegendreUnitEndpoint20261202
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
open Polynomial Finset MeasureTheory
open UniformLanczos.LegendreExactGram20261202
open UniformLanczos.LegendreOrthogonality20261202
open UniformLanczos.LegendreUnitGram20261202
open UniformLanczos.LegendreFiniteSpan20261202
namespace UniformLanczos.LegendreExteriorGrowth20261202

theorem legendre_term_bound (n j : ℕ) (hj : j≤n) {x : ℝ} (hx : |x|≤2) :
    |(legendreReal n).coeff j*x^j|≤(16:ℝ)^n := by
  have h1 : (n.choose j:ℝ)≤(2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n j
  have h2 : ((n+j).choose n:ℝ)≤(2:ℝ)^(n+j) := by exact_mod_cast Nat.choose_le_two_pow (n+j) n
  have h3 : |x|^j≤(2:ℝ)^j := pow_le_pow_left₀ (abs_nonneg _) hx _
  have h4 : (2:ℝ)^j≤(2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hj
  rw [legendreReal_coeff,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0≤(n.choose j:ℝ)),
    abs_of_nonneg (by positivity : 0≤((n+j).choose n:ℝ)),abs_pow]
  calc
    _ ≤ (2:ℝ)^n*((2:ℝ)^n*(2:ℝ)^j)*(2:ℝ)^j := by rw [← pow_add]; gcongr
    _ ≤ (2:ℝ)^n*((2:ℝ)^n*(2:ℝ)^n)*(2:ℝ)^n := by gcongr
    _ = (16:ℝ)^n := by rw [show (16:ℝ)=2*2*2*2 by norm_num]; simp only [mul_pow]; ring

theorem legendre_eval_bound (n : ℕ) {x : ℝ} (hx : |x|≤2) :
    |(legendreReal n).eval x|≤((n:ℝ)+1)*16^n := by
  rw [Polynomial.eval_eq_sum_range' (show (legendreReal n).natDegree<n+1 from
    Nat.lt_succ_of_le (legendre_degree_le n))]
  calc
    _ ≤ ∑ j ∈ range (n+1),|(legendreReal n).coeff j*x^j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range (n+1),(16:ℝ)^n := by
      apply Finset.sum_le_sum
      intro j hj
      exact legendre_term_bound n j (Nat.le_of_lt_succ (mem_range.mp hj)) hx
    _ = _ := by simp

theorem unit_square_bound (n : ℕ) {x : ℝ} (hx : |x|≤2) :
    unit n x^2≤(2*(n:ℝ)+1)*(((n:ℝ)+1)*16^n)^2 := by
  unfold unit
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := legendre_eval_bound n hx
  nlinarith [abs_nonneg ((legendreReal n).eval x),sq_abs ((legendreReal n).eval x)]

theorem unit_exterior_christoffel (n : ℕ) {x : ℝ} (hx : |x|≤2) :
    (∑ j ∈ range (n+1),unit j x^2)≤2*(4096:ℝ)^n := by
  have hn : (n:ℝ)+1≤(2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ]
      linarith
  have hpoint (j : ℕ) (hj : j∈range (n+1)) :
      unit j x^2≤2*((n:ℝ)+1)^3*(256:ℝ)^n := by
    have hjn : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hjr : (j:ℝ)≤n := by exact_mod_cast hjn
    calc
      _ ≤ (2*(j:ℝ)+1)*(((j:ℝ)+1)*16^j)^2 := unit_square_bound j hx
      _ ≤ (2*((n:ℝ)+1))*(((n:ℝ)+1)*16^n)^2 := by
        have hp : (16:ℝ)^j≤16^n := pow_le_pow_right₀ (by norm_num) hjn
        gcongr <;> linarith
      _ = _ := by
        have hp : ((16:ℝ)^n)^2 = (256:ℝ)^n := by
          rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
          norm_num
        rw [mul_pow,hp]
        ring
  calc
    _ ≤ ∑ _j ∈ range (n+1),2*((n:ℝ)+1)^3*(256:ℝ)^n := Finset.sum_le_sum hpoint
    _ = 2*((n:ℝ)+1)^4*(256:ℝ)^n := by simp; ring
    _ ≤ 2*((2:ℝ)^n)^4*(256:ℝ)^n := by gcongr
    _ = _ := by
      have hp : ((2:ℝ)^n)^4 = (16:ℝ)^n := by
        rw [← pow_mul, Nat.mul_comm n 4,pow_mul]
        norm_num
      rw [hp,mul_assoc,← mul_pow]
      norm_num

/-- A crude but exponentially bounded exterior evaluation estimate.
The polynomial is arbitrary, with its literal integral on the unit interval. -/
theorem polynomial_exterior_l2 (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n)
    {x : ℝ} (hx : |x|≤2) :
    (p.eval x)^2≤2*(4096:ℝ)^n*(∫ y in (0:ℝ)..1,(p.eval y)^2) := by
  obtain ⟨a,ha⟩ := finite_unit_expansion n p hp
  have hi := finite_unit_parseval (range (n+1)) a
  have he : (∫ y in (0:ℝ)..1,(p.eval y)^2)=∑ j ∈ range (n+1),a j^2 := by
    simp_rw [ha]
    exact hi
  rw [he,ha]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (range (n+1)) a (fun j => unit j x)
  exact hc.trans (by
    rw [mul_comm (2*(4096:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left (unit_exterior_christoffel n hx)
      (Finset.sum_nonneg fun j _ => sq_nonneg (a j)))

end UniformLanczos.LegendreExteriorGrowth20261202
#print axioms UniformLanczos.LegendreExteriorGrowth20261202.legendre_term_bound
#print axioms UniformLanczos.LegendreExteriorGrowth20261202.legendre_eval_bound
#print axioms UniformLanczos.LegendreExteriorGrowth20261202.unit_square_bound
#print axioms UniformLanczos.LegendreExteriorGrowth20261202.unit_exterior_christoffel
#print axioms UniformLanczos.LegendreExteriorGrowth20261202.polynomial_exterior_l2
