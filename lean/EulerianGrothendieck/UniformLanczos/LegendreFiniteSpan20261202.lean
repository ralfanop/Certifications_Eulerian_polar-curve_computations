import UniformLanczos.LegendreLeadingDerivative20261202
import UniformLanczos.LegendreUnitGram20261202

noncomputable section
open Polynomial Finset
open UniformLanczos.LegendreExactGram20261202
open UniformLanczos.LegendreOrthogonality20261202
open UniformLanczos.LegendreLeadingDerivative20261202
open UniformLanczos.LegendreUnitGram20261202
namespace UniformLanczos.LegendreFiniteSpan20261202

theorem leading_nonzero (n : ℕ) : (legendreReal n).coeff n ≠ 0 := by
  rw [leading_coefficient]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by
    exact_mod_cast (Nat.choose_pos (show n ≤ n+n by omega)).ne')

theorem finite_legendre_expansion (n : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∃ a : ℕ → ℝ, p = ∑ j ∈ range (n+1), C (a j)*legendreReal j := by
  classical
  induction n generalizing p with
  | zero =>
    have h : p.natDegree=0 := by omega
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero h]
    simp [legendreReal,Polynomial.shiftedLegendre]
  | succ n ih =>
    let c := p.coeff (n+1)/(legendreReal (n+1)).coeff (n+1)
    let r := p-C c*legendreReal (n+1)
    have hr : r.natDegree ≤ n := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      dsimp [r]
      rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
      by_cases he : j=n+1
      · subst j
        dsimp [c]
        field_simp [leading_nonzero (n+1)] <;> ring
      · have h1 : p.natDegree<j := by omega
        have h2 : (legendreReal (n+1)).natDegree<j := by
          have := legendre_degree_le (n+1)
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1,
          Polynomial.coeff_eq_zero_of_natDegree_lt h2,mul_zero,sub_zero]
    obtain ⟨a,ha⟩ := ih r hr
    refine ⟨Function.update a (n+1) c,?_⟩
    rw [Finset.sum_range_succ,Function.update_self]
    have he : (∑ j ∈ range (n+1), C ((Function.update a (n+1) c) j)*legendreReal j) = r := by
      rw [ha]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (by have := Finset.mem_range.mp hj; omega)]
    rw [he]
    dsimp [r]
    abel

theorem finite_unit_expansion (n : ℕ) (p : ℝ[X]) (hp : p.natDegree≤n) :
    ∃ a : ℕ → ℝ, ∀ x : ℝ, p.eval x=∑ j ∈ range (n+1),a j*unit j x := by
  obtain ⟨b,hb⟩ := finite_legendre_expansion n p hp
  refine ⟨fun j => b j/Real.sqrt (2*(j:ℝ)+1),?_⟩
  intro x
  rw [hb,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Polynomial.eval_mul,Polynomial.eval_C,unit]
  have h : Real.sqrt (2*(j:ℝ)+1)≠0 := by positivity
  field_simp

end UniformLanczos.LegendreFiniteSpan20261202
#print axioms UniformLanczos.LegendreFiniteSpan20261202.leading_nonzero
#print axioms UniformLanczos.LegendreFiniteSpan20261202.finite_legendre_expansion
#print axioms UniformLanczos.LegendreFiniteSpan20261202.finite_unit_expansion
