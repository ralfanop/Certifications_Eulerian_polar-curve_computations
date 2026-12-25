import M15_V574B_RotatedVolume

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace M15.LensEnvelope
namespace RawRows
open M15.BrokenStick
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false

/- Normalized Eulerian recurrence with the manuscript's one-based columns.
The all-order upper bound uses symmetry and total mass rather than
numerical enumeration or a spline maximum assumption. -/
def prob : ℕ → ℕ → ℝ
| 0, _ => 0
| 1, k => if k=1 then 1 else 0
| n+2, k => ((k:ℝ)*prob (n+1) k+((n:ℝ)+3-k)*prob (n+1) (k-1))/((n:ℝ)+2)

theorem prob_zero (n : ℕ) : prob n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => norm_num [prob]
    | succ n => simp [prob,ih]

theorem prob_outside {n k : ℕ} (h : n < k) : prob n k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [prob,show k ≠ 1 by omega]
    | succ n => simp [prob,ih (by omega : n+1 < k),ih (by omega : n+1 < k-1)]

theorem prob_nonneg (n k : ℕ) : 0 ≤ prob n k := by
  induction n generalizing k with
  | zero => norm_num [prob]
  | succ n ih =>
    cases n with
    | zero => unfold prob; split_ifs <;> norm_num
    | succ n =>
      by_cases hk : n+2 < k
      · rw [prob_outside hk]
      · have hk' : (k:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast show k ≤ n+2 by omega
        rw [prob]
        exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih k))
          (mul_nonneg (by linarith) (ih (k-1)))) (by positivity)

theorem prob_symm {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n+1) :
    prob n (n+1-k) = prob n k := by
  induction n,hn using Nat.le_induction generalizing k with
  | base => have hk' : k=0 ∨ k=1 ∨ k=2 := by omega
            rcases hk' with rfl|rfl|rfl <;> norm_num [prob]
  | succ n hn ih =>
    by_cases hz : k=0
    · subst k; rw [prob_zero,prob_outside (by omega)]
    by_cases hh : k=n+2
    · subst k; rw [Nat.sub_self,prob_zero,prob_outside (by omega)]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hkl : 1 ≤ k := by omega
    have hku : k ≤ m+2 := by omega
    have he1 : m+1+1+1-k = (m+2)-(k-1) := by omega
    have he2 : m+1+1+1-k-1 = (m+2)-k := by omega
    rw [he1,show m+1+1=m+2 by omega,prob,prob]
    have h1 : m+2-(k-1) ≤ m+2 := by omega
    have hi1 := ih (k := k-1) (by omega)
    have hi2 := ih (k := k) (by omega)
    have h3 : m+2-(k-1)-1=m+2-k := by omega
    rw [h3,hi1,hi2]
    push_cast [Nat.cast_sub (show k-1 ≤ m+2 by omega),Nat.cast_sub hkl]
    ring

theorem prob_total {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ Finset.range (n+1), prob n k = 1 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [prob,Finset.sum_range_succ]
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change ∑ k ∈ Finset.range (m+3), prob (m+2) k = 1
    simp_rw [prob,add_div]
    rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div]
    rw [Finset.sum_range_succ (fun k => (k:ℝ)*prob (m+1) k),prob_outside (by omega : m+1<m+2),mul_zero,add_zero,
      Finset.sum_range_succ' (fun k => ((m:ℝ)+3-k)*prob (m+1) (k-1))]
    norm_num only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,Nat.sub_zero,Nat.cast_zero,sub_zero,prob_zero,mul_zero,add_zero]
    rw [← add_div,← Finset.sum_add_distrib]
    have he : ∑ k ∈ Finset.range (m+2), ((k:ℝ)*prob (m+1) k + ((m:ℝ)+3-((k:ℝ)+1))*prob (m+1) k) =
        ((m:ℝ)+2)*∑ k ∈ Finset.range (m+2), prob (m+1) k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he,ih,mul_one]
    field_simp

theorem paired_prob_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hne : n+1-k ≠ k) : prob n k ≤ 1/2 := by
  let j := n+1-k
  have hj : j ∈ Finset.range (n+1) := by simp [j]; omega
  have hk' : k ∈ Finset.range (n+1) := by simp; omega
  have hsub : {j,k} ⊆ Finset.range (n+1) := by exact Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk')
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => prob_nonneg n i)
  rw [Finset.sum_pair hne,prob_total hn,prob_symm hn (by omega : k ≤ n+1)] at h
  linarith

theorem even_prob_bound {n : ℕ} (hn : 1 ≤ n) (he : Even n) (k : ℕ) :
    prob n k ≤ 1/2 := by
  by_cases hk : k=0
  · simp [hk,prob_zero]
  by_cases hk' : n<k
  · simp [prob_outside hk']
  apply paired_prob_bound hn (by omega) (by omega)
  obtain ⟨a,ha⟩ := he
  omega

theorem all_higher_rows_bound {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    prob n k ≤ 3/5 := by
  by_cases hz : k=0
  · norm_num [hz,prob_zero]
  by_cases ho : n<k
  · norm_num [prob_outside ho]
  by_cases he : Even n
  · linarith [even_prob_bound (by omega : 1 ≤ n) he k]
  by_cases hpair : n+1-k ≠ k
  · linarith [paired_prob_bound (by omega : 1 ≤ n) (by omega : 1 ≤ k) (by omega : k ≤ n) hpair]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst n
  have hE : Even (j+1) := by
    rw [Nat.even_add_one]
    intro hj
    obtain ⟨a,ha⟩ := hj
    exact he ⟨a+1,by omega⟩
  -- The central entry is bounded by two equal-even-row maxima.
  have h1 := even_prob_bound (by omega : 1 ≤ j+1) hE k
  have h2 := even_prob_bound (by omega : 1 ≤ j+1) hE (k-1)
  have hj : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
  have hk : (k:ℝ) ≤ (j:ℝ)+2 := by exact_mod_cast (show k ≤ j+2 by omega)
  rw [prob]
  apply (div_le_iff₀ (by positivity)).2
  have hA := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k:ℝ) by positivity)
  have hB := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (j:ℝ)+3-k by linarith)
  linarith

theorem fifth_spline_central_value :
    ((5:ℝ)^4-5*3^4+10)/(16*24) = 115/192 ∧ (115:ℝ)/192 < 5/8 := by norm_num

theorem row_three_values : prob 3 1 = 1/6 ∧ prob 3 2 = 2/3 ∧ prob 3 3 = 1/6 := by norm_num [prob]

def ordinate (n k : ℕ) (t : ℝ) := (1-t)*prob n k+t*prob n (k+1)
def transverse (n k : ℕ) (t : ℝ) := 2*((k:ℝ)+t)/((n:ℝ)+1)-1

theorem higher_segment_bound {n : ℕ} (hn : 4 ≤ n) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ordinate n k t ≤ 3/5 := by
  unfold ordinate
  have h1 := mul_le_mul_of_nonneg_left (all_higher_rows_bound hn k) (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left (all_higher_rows_bound hn (k+1)) ht.1
  linarith

theorem order_three_segment {k : ℕ} (hk : 1 ≤ k) (hk' : k+1 ≤ 3) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |transverse 3 k t| = 2/3*(1-3/2*ordinate 3 k t) := by
  have h := row_three_values
  have hk2 : k=1 ∨ k=2 := by omega
  rcases hk2 with rfl|rfl
  · norm_num [transverse,ordinate,h.1,h.2.1]
    rw [abs_of_nonpos (by linarith [ht.2])]
    ring
  · norm_num [transverse,ordinate,h.2.1,h.2.2]
    rw [abs_of_nonneg (by linarith [ht.1])]
    ring

def rawSolid (N : ℕ) : Set (ℂ × ℝ) :=
  {a | ‖a.1‖ ≤ 1 ∧ ∃ n k : ℕ, 3 ≤ n ∧ n ≤ N ∧ 1 ≤ k ∧ k+1 ≤ n ∧
    ∃ t ∈ Icc (0:ℝ) 1, chart ‖a.1‖ = 3/2*ordinate n k t ∧
      |a.2| ≤ |transverse n k t|/2}

theorem raw_outer_bound {N : ℕ} {a : ℂ × ℝ} (ha : a ∈ rawSolid N)
    (hu : 15/16 ≤ chart ‖a.1‖) : |a.2| ≤ thickness ‖a.1‖/3 := by
  rcases ha with ⟨hr,n,k,hn,hN,hk,hkn,t,ht,hu',hv⟩
  have he : n=3 := by
    by_contra! hne
    have hh := higher_segment_bound (by omega : 4 ≤ n) k ht
    linarith
  subst n
  rw [order_three_segment hk hkn ht,← hu'] at hv
  rw [← chart_tent,tent,abs_of_nonneg (chart_nonneg _)]
  linarith

end RawRows
end M15.LensEnvelope
