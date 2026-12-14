import UniformLanczos.M12JetPolynomialDegree

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12FixedDegreeProductMajorant

/-- Uniform coefficient bound for products of bounded-degree factors,
with exponential base depending on the factor degree Q, not the
growing degree of the entire walk polynomial. -/
theorem fixed_degree_product_majorant {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (P : ι → Polynomial ℝ) (Q : ℕ) (C L : ℝ)
    (hC : 1≤C) (hL : 1≤L)
    (hdeg : ∀ i, (P i).natDegree≤Q)
    (hcoeff : ∀ i k, k≤Q → |(P i).coeff k|≤C*L^k) (q : ℕ) :
    |(∏ i ∈ S,P i).coeff q|≤(C*((Q:ℝ)+1))^S.card*L^q := by
  induction S using Finset.induction_on generalizing q with
  | empty => cases q <;> simp [Polynomial.coeff_one] <;> positivity
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    let R : Polynomial ℝ := ∏ j ∈ S,P j
    let A : ℝ := C*((Q:ℝ)+1)
    have hA : 0≤A := by dsimp [A]; positivity
    have hconv : (P i*R).coeff q =
        ∑ k ∈ range (q+1), (P i).coeff k * R.coeff (q-k) := by
      rw [Polynomial.coeff_mul,Nat.antidiagonal_eq_map]
      simp
    change |(P i*R).coeff q| ≤ A^(S.card+1)*L^q
    rw [hconv]
    have he : (∑ k ∈ range (q+1), (P i).coeff k * R.coeff (q-k)) =
        ∑ k ∈ range (Q+1), if k≤q then (P i).coeff k*R.coeff (q-k) else 0 := by
      have h₁ : (∑ k ∈ range (q+1), (P i).coeff k * R.coeff (q-k)) =
          ∑ k ∈ (range (q+1)).filter (fun k => k≤Q), (P i).coeff k*R.coeff (q-k) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : k≤Q
        · simp [h]
        · simp [h,Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_lt (lt_of_not_ge h))]
      rw [h₁,← Finset.sum_filter]
      congr 1
      ext k
      simp only [mem_filter,Finset.mem_range]
      omega
    rw [he]
    calc
      _ ≤ ∑ k ∈ range (Q+1), |if k≤q then (P i).coeff k*R.coeff (q-k) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range (Q+1), C*A^S.card*L^q := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases h : k≤q
        · rw [if_pos h,abs_mul]
          calc
            _ ≤ (C*L^k)*(A^S.card*L^(q-k)) :=
              mul_le_mul (hcoeff i k (by have := Finset.mem_range.mp hk; omega))
                (ih (q-k)) (abs_nonneg _) (by positivity)
            _ = C*A^S.card*(L^k*L^(q-k)) := by ring
            _ = _ := by rw [← pow_add,Nat.add_sub_of_le h]
        · simp [h]
          positivity
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ]
        push_cast
        dsimp [A]
        ring

end UniformLanczos.M12FixedDegreeProductMajorant
#print axioms UniformLanczos.M12FixedDegreeProductMajorant.fixed_degree_product_majorant
