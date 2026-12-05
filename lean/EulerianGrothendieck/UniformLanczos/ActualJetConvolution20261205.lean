import UniformLanczos.ActualResolventAssembly20261205
import Mathlib.Algebra.BigOperators.NatAntidiagonal

noncomputable section
open Complex Finset Set
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ActualFiniteJetDefect20261205
namespace UniformLanczos.ActualJetConvolution20261205

def insertionTerm (b : Profiles) (α : ℝ) (z : ℂ) (h : ℝ)
    (i j : ℤ) (k q : ℕ) : ℂ :=
  (h:ℂ)^(k+q)*localAction (frozenKernel (b 0 α) z)
    (bondJet b α k) (fun m => resolventJet b α z q m j) i

/-- Apply the finite antidiagonal reindexing theorem to exactly the
positive-degree coefficient in the manuscript resolvent recursion. -/
theorem positive_degree_convolution (b : Profiles) (α : ℝ) (z : ℂ)
    (h : ℝ) (i j : ℤ) (n : ℕ) :
    (∑ p ∈ (Finset.antidiagonal (n+1)).filter (fun p : ℕ × ℕ => 0 < p.1),
      insertionTerm b α z h i j p.1 p.2) =
      (h:ℂ)^(n+1)*resolventJet b α z (n+1) i j := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_succ]
  simp only [lt_self_iff_false, if_false, zero_add, Nat.zero_lt_succ, if_true]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [resolventJet, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := k.isLt
  have he : k.val+1+(n-k.val) = n+1 := by omega
  unfold insertionTerm
  dsimp only
  rw [he]
  rfl

/-- All low-degree products cancel exactly in the literal truncated
resolvent column. No analytic remainder hypothesis appears here. -/
theorem finite_column_low_degrees (b : Profiles) (α : ℝ) (z : ℂ)
    (h : ℝ) (N : ℕ) (i j : ℤ) (hN : 0 < N) :
    (∑ k ∈ range N, ∑ q ∈ range N,
      if 0 < k ∧ k+q < N then insertionTerm b α z h i j k q else 0) =
      finiteColumn b α z h N j i-frozenKernel (b 0 α) z i j := by
  let s : Finset (ℕ × ℕ) := ((range N) ×ˢ (range N)).filter (fun p => 0 < p.1)
  let F : ℕ × ℕ → ℂ := fun p => insertionTerm b α z h i j p.1 p.2
  have hfiber (l : ℕ) (hl : l ∈ range N) :
      s.filter (fun p => p.1+p.2=l) =
        (Finset.antidiagonal l).filter (fun p : ℕ × ℕ => 0 < p.1) := by
    ext p
    have hl' := Finset.mem_range.mp hl
    simp only [s,mem_filter,mem_product,Finset.mem_range,Finset.mem_antidiagonal]
    omega
  have hset : s.filter (fun p => p.1+p.2 ∈ range N) =
      ((range N) ×ˢ (range N)).filter (fun p => 0 < p.1 ∧ p.1+p.2 < N) := by
    ext p
    simp only [s,mem_filter,mem_product,Finset.mem_range]
    tauto
  have hlow : (∑ k ∈ range N, ∑ q ∈ range N,
      if 0 < k ∧ k+q < N then insertionTerm b α z h i j k q else 0) =
      ∑ p ∈ s.filter (fun p => p.1+p.2 ∈ range N), F p := by
    rw [hset,Finset.sum_filter,Finset.sum_product]
  have hgroup := Finset.sum_fiberwise_eq_sum_filter s (range N)
    (fun p : ℕ × ℕ => p.1+p.2) F
  rw [hlow,← hgroup]
  have hterm (l : ℕ) (hl : l ∈ range N) :
      (∑ p ∈ s.filter (fun p => p.1+p.2=l), F p) =
      if 0 < l then (h:ℂ)^l*resolventJet b α z l i j else 0 := by
    rw [hfiber l hl]
    cases l with
    | zero => simp [F, Finset.filter_singleton]
    | succ n =>
      rw [if_pos (Nat.zero_lt_succ n)]
      exact positive_degree_convolution b α z h i j n
  have hsum : (∑ l ∈ range N, ∑ p ∈ s.filter (fun p => p.1+p.2=l), F p) =
      ∑ l ∈ range N, if 0 < l then (h:ℂ)^l*resolventJet b α z l i j else 0 :=
    Finset.sum_congr rfl hterm
  rw [hsum]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  unfold finiteColumn
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [Nat.zero_lt_succ, if_true, lt_self_iff_false, if_false, add_zero,
    pow_zero, one_mul, resolvent_zero]
  ring

/-- The full finite double sum decomposes into the frozen-column
difference and precisely the tail of total degree at least N. -/
theorem finite_column_full_decomposition (b : Profiles) (α : ℝ) (z : ℂ)
    (h : ℝ) (N : ℕ) (i j : ℤ) (hN : 0 < N) :
    (∑ k ∈ range N, ∑ q ∈ range N,
      if 0 < k then insertionTerm b α z h i j k q else 0) =
      finiteColumn b α z h N j i-frozenKernel (b 0 α) z i j +
      ∑ k ∈ range N, ∑ q ∈ range N,
        if 0 < k ∧ N ≤ k+q then insertionTerm b α z h i j k q else 0 := by
  rw [← finite_column_low_degrees b α z h N i j hN, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hk0 : 0 < k
  · by_cases hs : k+q < N
    · simp [hk0,hs,not_le.mpr hs]
    · simp [hk0,hs,le_of_not_gt hs]
  · simp [hk0]

end UniformLanczos.ActualJetConvolution20261205
#print axioms UniformLanczos.ActualJetConvolution20261205.positive_degree_convolution
#print axioms UniformLanczos.ActualJetConvolution20261205.finite_column_low_degrees
#print axioms UniformLanczos.ActualJetConvolution20261205.finite_column_full_decomposition
