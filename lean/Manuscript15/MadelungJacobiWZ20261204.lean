import Manuscript15.MadelungJacobiCounting20261203

noncomputable section
open scoped BigOperators
namespace Manuscript15.MadelungJacobiWZ20261204

/-- Finite telescoping, including both endpoints, over the exact range. -/
theorem telescope {K : Type*} [AddCommGroup K] (g : ℕ → K) (n : ℕ) :
    ∑ k ∈ Finset.range n, (g (k+1)-g k) = g n-g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    abel

theorem wz_sum_step {K : Type*} [AddCommGroup K]
    (F F' G : ℕ → K) (n : ℕ)
    (h : ∀ k < n, F' k-F k = G (k+1)-G k) :
    (∑ k ∈ Finset.range n,F' k)-(∑ k ∈ Finset.range n,F k) = G n-G 0 := by
  rw [← Finset.sum_sub_distrib,← telescope G n]
  apply Finset.sum_congr rfl
  intro k hk
  exact h k (Finset.mem_range.mp hk)

/-- Boundary-corrected WZ step, when the next row has one more term. -/
theorem wz_growing_step {K : Type*} [AddCommGroup K]
    (F F' G : ℕ → K) (n : ℕ)
    (h : ∀ k < n, F' k-F k = G (k+1)-G k) :
    (∑ k ∈ Finset.range (n+1),F' k)-(∑ k ∈ Finset.range n,F k)
      = G n-G 0+F' n := by
  rw [Finset.sum_range_succ]
  rw [show (∑ k ∈ Finset.range n,F' k)+F' n-(∑ k ∈ Finset.range n,F k)
    = ((∑ k ∈ Finset.range n,F' k)-(∑ k ∈ Finset.range n,F k))+F' n by abel]
  rw [wz_sum_step F F' G n h]

theorem coefficient_sign (r k : ℕ) :
    (-1:ℤ)^((r+1)*(k+1)) = if 2 ∣ r ∧ 2 ∣ k then -1 else 1 := by
  rcases Nat.mod_two_eq_zero_or_one r with hr|hr <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk|hk
  all_goals
    have he : ((r+1)*(k+1)) % 2 = ((r+1)%2*((k+1)%2))%2 :=
      Nat.mul_mod _ _ _
    have hr' : (r+1)%2 = (r%2+1)%2 := by omega
    have hk' : (k+1)%2 = (k%2+1)%2 := by omega
    rw [hr',hk',hr,hk] at he
    norm_num at he
    have hsplit : (r+1)*(k+1) = 2*(((r+1)*(k+1))/2)+((r+1)*(k+1))%2 := by omega
    rw [hsplit, pow_add, pow_mul]
    norm_num [he,Nat.dvd_iff_mod_eq_zero,hr,hk]

/-- The arithmetic bijection in the coefficient calculation: double an
even divisor whose complementary divisor is even. -/
theorem divisor_double_forward (n r : ℕ) (hr : r ∣ n) (h : 2 ∣ r)
    (hk : 2 ∣ n/r) : 2*r ∣ n ∧ 4 ∣ 2*r := by
  have hmul : n/r*r=n := Nat.div_mul_cancel hr
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hk
  constructor
  · refine ⟨b,?_⟩
    rw [← hmul,hb]
    ring
  · refine ⟨a,?_⟩
    rw [ha]
    ring

theorem divisor_double_reverse (n d : ℕ) (hd : d ∣ n) (h4 : 4 ∣ d) :
    2*(d/2)=d ∧ d/2 ∣ n ∧ 2 ∣ d/2 ∧ 2 ∣ n/(d/2) := by
  obtain ⟨a,ha⟩ := h4
  obtain ⟨b,hb⟩ := hd
  have hd2 : d/2=2*a := by omega
  have hn : n=(2*a)*(2*b) := by rw [hb,ha]; ring
  have hmul : 2*(d/2)=d := by omega
  refine ⟨hmul,⟨2*b,by simpa only [hd2] using hn⟩,⟨a,hd2⟩,?_⟩
  by_cases h0 : a=0
  · subst a
    simp [hd2]
  · have hp : 0 < 2*a := by omega
    rw [hd2,hn,Nat.mul_comm (2*a) (2*b),Nat.mul_div_cancel _ hp]
    exact ⟨b,rfl⟩

end Manuscript15.MadelungJacobiWZ20261204

#print axioms Manuscript15.MadelungJacobiWZ20261204.telescope
#print axioms Manuscript15.MadelungJacobiWZ20261204.wz_sum_step
#print axioms Manuscript15.MadelungJacobiWZ20261204.wz_growing_step
#print axioms Manuscript15.MadelungJacobiWZ20261204.coefficient_sign
#print axioms Manuscript15.MadelungJacobiWZ20261204.divisor_double_forward
#print axioms Manuscript15.MadelungJacobiWZ20261204.divisor_double_reverse
