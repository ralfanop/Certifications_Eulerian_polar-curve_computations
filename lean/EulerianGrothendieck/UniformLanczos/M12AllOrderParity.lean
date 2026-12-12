import UniformLanczos.M12AllOrderGram
import UniformLanczos.ActualParityMultiplication20261130

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129 (family family_degree_monic family_orthogonal interior_nonroot)
open UniformLanczos.Theorem59
open UniformLanczos.M12AllOrderDensitySupport UniformLanczos.M12AllOrderMoments UniformLanczos.M12AllOrderGram
open UniformLanczos.ActualParityMultiplication20261130 (reflect_integral)
open UniformLanczos.Lemma513ActualGM
namespace UniformLanczos.M12AllOrderParity

/-- Reflection is valid almost everywhere for M=1: the two endpoint
values of the half-open indicator must not be identified pointwise. -/
theorem density_even_ae (M : ℕ) (hM : 0<M) :
    (fun x : ℝ => gM M (-x)) =ᵐ[volume] gM M := by
  by_cases h : M=1
  · subst M
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -(1/2:ℝ) ∧ x ≠ (1/2:ℝ) := by
      rw [ae_iff]
      have he : {x : ℝ | ¬(x ≠ -(1/2:ℝ) ∧ x ≠ (1/2:ℝ))} =
          {-(1/2:ℝ)} ∪ {(1/2:ℝ)} := by
        ext x
        simp only [mem_setOf_eq,mem_union,mem_singleton_iff]
        tauto
      rw [he]
      exact measure_union_null (by simp) (by simp)
    filter_upwards [hne] with x hx
    change gM 1 (-x)=gM 1 x
    unfold gM
    norm_num
    rw [w_one_eq,w_one_eq]
    have he : -x∈Ioc (-1/2:ℝ) (1/2) ↔ x∈Ioc (-1/2:ℝ) (1/2) := by
      constructor <;> intro h <;> constructor
      · by_contra! hh; exact hx.1 (by linarith [h.2])
      · linarith [h.1]
      · by_contra! hh; exact hx.2 (by linarith [h.2])
      · linarith [h.1]
    by_cases hmem : x∈Ioc (-1/2:ℝ) (1/2)
    · rw [if_pos (he.mpr hmem),if_pos hmem]
    · rw [if_neg (fun h => hmem (he.mp h)),if_neg hmem]
  · exact Filter.Eventually.of_forall (actual_gM_even (by omega : 2≤M))

theorem actual_moment_reflection (M : ℕ) (hM : 0 < M)
    (p : ℝ[X]) (a : ℝ) (hp : ∀ x : ℝ, p.eval (-x) = a * p.eval x) :
    momentFunctional M hM p = a * momentFunctional M hM p := by
  change (∫ x : ℝ, p.eval x * gM M x) =
    a * (∫ x : ℝ, p.eval x * gM M x)
  calc
    _ = ∫ x : ℝ, p.eval (-x) * gM M (-x) :=
      (reflect_integral (fun x : ℝ => p.eval x * gM M x)).symm
    _ = ∫ x : ℝ, a * (p.eval x * gM M x) := by
      apply integral_congr_ae
      filter_upwards [density_even_ae M hM] with x hx
      change p.eval (-x) * gM M (-x) = a * (p.eval x * gM M x)
      rw [hp x,hx,mul_assoc]
    _ = _ := integral_const_mul _ _

/-- Parity is deduced from the actual recursive Gram–Schmidt formula,
rather than stipulated as an extra property of the polynomials. -/
theorem actual_family_parity (M : ℕ) (hM : 0 < M) (n : ℕ) :
    ∀ x : ℝ, (family (momentFunctional M hM) n).eval (-x) =
      (-1:ℝ)^n * (family (momentFunctional M hM) n).eval x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let L := momentFunctional M hM
    let c : Fin n → ℝ := fun i =>
      L (X^n * family L i.val) / L (family L i.val * family L i.val)
    have hf : family L n = X^n - ∑ i : Fin n, c i • family L i.val := by
      dsimp [c]
      rw [family]
    have hc (i : Fin n) : c i * (-1:ℝ)^i.val = (-1:ℝ)^n * c i := by
      have hnum : L (X^n * family L i.val) =
          ((-1:ℝ)^n * (-1:ℝ)^i.val) * L (X^n * family L i.val) := by
        apply actual_moment_reflection M hM
        intro x
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        rw [ih i.val i.isLt x]
        have hx : (-x)^n = (-1:ℝ)^n * x^n := by
          rw [← mul_pow, neg_one_mul]
        rw [hx]
        ring
      have hcoef : c i = ((-1:ℝ)^n * (-1:ℝ)^i.val) * c i := by
        have hh := congrArg (fun z : ℝ => z / L (family L i.val * family L i.val)) hnum
        dsimp only at hh
        rw [mul_div_assoc] at hh
        exact hh
      have hs : (-1:ℝ)^i.val * (-1:ℝ)^i.val = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        _ = (((-1:ℝ)^n * (-1:ℝ)^i.val) * c i) * (-1:ℝ)^i.val :=
          congrArg (fun z : ℝ => z * (-1:ℝ)^i.val) hcoef
        _ = ((-1:ℝ)^i.val * (-1:ℝ)^i.val) * ((-1:ℝ)^n * c i) := by ring
        _ = _ := by rw [hs, one_mul]
    intro x
    change (family L n).eval (-x) = (-1:ℝ)^n * (family L n).eval x
    rw [hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finset_sum, Polynomial.eval_smul, smul_eq_mul]
    have hx : (-x)^n = (-1:ℝ)^n * x^n := by
      rw [← mul_pow, neg_one_mul]
    have hsum : (∑ i : Fin n, c i * (family L i.val).eval (-x)) =
        (-1:ℝ)^n * ∑ i : Fin n, c i * (family L i.val).eval x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt x]
      calc
        _ = (c i * (-1:ℝ)^i.val) * (family L i.val).eval x := by ring
        _ = _ := by rw [hc i]; ring
    rw [hx, hsum]
    ring

/-- The diagonal entry of multiplication by the coordinate vanishes
for the literal monic orthogonal family at every degree. -/
theorem actual_diagonal_zero (M : ℕ) (hM : 0 < M) (n : ℕ) :
    momentFunctional M hM
      (X * family (momentFunctional M hM) n * family (momentFunctional M hM) n) = 0 := by
  let P := family (momentFunctional M hM) n
  have hp : ∀ x : ℝ, (X*P*P).eval (-x) = (-1:ℝ) * (X*P*P).eval x := by
    intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    have he : P.eval (-x) = (-1:ℝ)^n * P.eval x := actual_family_parity M hM n x
    rw [he]
    have hs : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = -(((-1:ℝ)^n * (-1:ℝ)^n) * (x * P.eval x * P.eval x)) := by ring
      _ = _ := by rw [hs, one_mul]; ring
  have h := actual_moment_reflection M hM (X*P*P) (-1) hp
  change momentFunctional M hM (X*P*P) = 0
  linarith

/-- The normalization is arbitrary here, so the identity also holds for
the normalized orthogonal polynomials used in the Jacobi matrix. -/
theorem actual_scaled_diagonal_zero (M : ℕ) (hM : 0 < M) (n : ℕ) (a : ℝ) :
    momentFunctional M hM
      (X * (a • family (momentFunctional M hM) n) *
        (a • family (momentFunctional M hM) n)) = 0 := by
  simp only [mul_smul_comm, smul_mul_assoc, map_smul]
  rw [actual_diagonal_zero M hM n]
  simp

/-- Literal multiplication bound on the polynomial core of the weighted
Hilbert space. Uses the actual support and nonnegativity of the density. -/
theorem actual_multiplication_square_bound (M : ℕ) (hM : 0 < M) (p : ℝ[X]) :
    momentFunctional M hM ((X*p)*(X*p)) ≤
      (1/4:ℝ) * momentFunctional M hM (p*p) := by
  have h := integral_mono
    (eval_weight_integrable M hM ((X*p)*(X*p)))
    (eval_weight_integrable M hM ((1/4:ℝ) • (p*p)))
    (fun x : ℝ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul]
      by_cases hx : |x| ≤ (1/2:ℝ)
      · have hh := abs_le.mp hx
        have hx2 : x*x ≤ (1/4:ℝ) := by
          nlinarith [mul_nonneg (show 0 ≤ x+1/2 by linarith [hh.1])
            (show 0 ≤ 1/2-x by linarith [hh.2])]
        have hq : 0 ≤ p.eval x * p.eval x * gM M x :=
          mul_nonneg (mul_self_nonneg _) (actual_gM_nonneg M x)
        calc
          _ = (x*x) * (p.eval x * p.eval x * gM M x) := by ring
          _ ≤ (1/4:ℝ) * (p.eval x * p.eval x * gM M x) :=
            mul_le_mul_of_nonneg_right hx2 hq
          _ = _ := by ring
      · rw [density_outside M hM (lt_of_not_ge hx)]
        simp)
  change momentFunctional M hM ((X*p)*(X*p)) ≤
    momentFunctional M hM ((1/4:ℝ) • (p*p)) at h
  rw [map_smul, smul_eq_mul] at h
  exact h

end UniformLanczos.M12AllOrderParity
#print axioms UniformLanczos.M12AllOrderParity.density_even_ae
#print axioms UniformLanczos.M12AllOrderParity.actual_moment_reflection
#print axioms UniformLanczos.M12AllOrderParity.actual_family_parity
#print axioms UniformLanczos.M12AllOrderParity.actual_diagonal_zero
#print axioms UniformLanczos.M12AllOrderParity.actual_scaled_diagonal_zero
#print axioms UniformLanczos.M12AllOrderParity.actual_multiplication_square_bound
