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

namespace Manuscript15.MadelungJacobiWZ20261204

open Manuscript15.MadelungJacobiCounting20261203

/-- Exact weighted divisor reduction in the last coefficient calculation. -/
theorem doubled_divisor_sum (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors.filter (fun d => 2 ∣ d ∧ 2 ∣ n/d), (2:ℤ)*(d:ℤ)) =
      ∑ d ∈ n.divisors.filter (fun d => 4 ∣ d), (d:ℤ) := by
  classical
  apply Finset.sum_nbij' (fun d : ℕ => 2*d) (fun d : ℕ => d/2)
  · intro d hd
    rw [Finset.mem_filter,Nat.mem_divisors] at hd ⊢
    obtain ⟨h1,h2⟩ := divisor_double_forward n d hd.1.1 hd.2.1 hd.2.2
    exact ⟨⟨h1,hn.ne'⟩,h2⟩
  · intro d hd
    rw [Finset.mem_filter,Nat.mem_divisors] at hd ⊢
    obtain ⟨_,h1,h2,h3⟩ := divisor_double_reverse n d hd.1.1 hd.2
    exact ⟨⟨h1,hn.ne'⟩,h2,h3⟩
  · intro d hd
    omega
  · intro d hd
    rw [Finset.mem_filter,Nat.mem_divisors] at hd
    exact (divisor_double_reverse n d hd.1.1 hd.2).1
  · intro d hd
    push_cast
    ring

theorem signed_divisor_coefficient (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (-1:ℤ)^((d+1)*(n/d+1))*(d:ℤ)) =
      ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), (d:ℤ) := by
  classical
  have he : (∑ d ∈ n.divisors, (-1:ℤ)^((d+1)*(n/d+1))*(d:ℤ)) =
      (∑ d ∈ n.divisors, (d:ℤ)) -
      ∑ d ∈ n.divisors.filter (fun d => 2 ∣ d ∧ 2 ∣ n/d), (2:ℤ)*(d:ℤ) := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [coefficient_sign]
    split_ifs <;> ring
  rw [he, doubled_divisor_sum n hn]
  have h := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 4 ∣ d)
    (fun d : ℕ => (d:ℤ))
  omega

/-- The finite H-product used by Andrews, Ekhad and Zeilberger. -/
def H (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => H q n * ((1+q^(n+1))/(1-q^(n+1)))

theorem H_pos (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < H q n := by
  induction n with
  | zero => norm_num [H]
  | succ n ih =>
    rw [H]
    have ht : q^(n+1) < 1 := by
      exact pow_lt_one₀ hq.le hq1 (by omega)
    exact mul_pos ih (div_pos (by positivity) (sub_pos.mpr ht))

/-- Actual summand of finite identity (b), not just its normalized ratio. -/
def F2 (q : ℝ) (n k : ℕ) : ℝ :=
  2*(-q^(n+1))^k/(1+q^k) * H q k / H q n

/-- Algebraically cancelled form of its WZ certificate. -/
def G2 (q : ℝ) (n k : ℕ) : ℝ :=
  -2*q^(n+1)*(-q^(n+1))^k*H q k/((1+q^(n+1))*H q n)

theorem wz_second_boundary_zero (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    F2 q (n+1) 0-F2 q n 0 = G2 q n 0 := by
  have hp := H_pos q hq hq1 n
  have ha : q^(n+1) < 1 := pow_lt_one₀ hq.le hq1 (by omega)
  have hb : 0 < 1+q^(n+1) := by positivity
  unfold F2 G2
  simp only [pow_zero, H, mul_one, div_one]
  field_simp [hp.ne', (sub_pos.mpr ha).ne', hb.ne'] <;> ring

theorem wz_second_interior (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n k : ℕ) :
    F2 q (n+1) (k+1)-F2 q n (k+1) = G2 q n (k+1)-G2 q n k := by
  have hp := H_pos q hq hq1 n
  have ha : q^(n+1) < 1 := pow_lt_one₀ hq.le hq1 (by omega)
  have hb : q^(k+1) < 1 := pow_lt_one₀ hq.le hq1 (by omega)
  have hc : 0 < 1+q^(n+1) := by positivity
  have hd : 0 < 1+q^(k+1) := by positivity
  have he : (-q^(n+1+1))^(k+1) = (-q^(n+1))^(k+1)*q^(k+1) := by
    rw [pow_succ q (n+1), ← neg_mul, mul_pow]
  unfold F2 G2
  rw [he]
  simp only [H]
  rw [pow_succ (-q^(n+1)) k]
  field_simp [hp.ne', (sub_pos.mpr ha).ne', (sub_pos.mpr hb).ne', hc.ne', hd.ne'] <;> ring

theorem wz_second_upper_endpoint (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    G2 q n n + F2 q (n+1) (n+1) = 2*(-q^(n+1))^(n+1) := by
  have hp := H_pos q hq hq1 n
  have hp' := H_pos q hq hq1 (n+1)
  have hc : 0 < 1+q^(n+1) := by positivity
  have he : (-q^(n+1+1))^(n+1) = (-q^(n+1))^(n+1)*q^(n+1) := by
    rw [pow_succ q (n+1), ← neg_mul, mul_pow]
  unfold F2 G2
  rw [he, pow_succ (-q^(n+1)) n]
  field_simp [hp.ne',hp'.ne',hc.ne'] <;> ring

theorem wz_second_row_step (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n+2),F2 q (n+1) k) -
      (∑ k ∈ Finset.range (n+1),F2 q n k) =
        2*(-q^(n+1))^(n+1) := by
  let g : ℕ → ℝ := fun k => if k=0 then 0 else G2 q n (k-1)
  have hg : ∀ k < n+1, F2 q (n+1) k-F2 q n k = g (k+1)-g k := by
    intro k hk
    cases k with
    | zero => simpa [g] using wz_second_boundary_zero q hq hq1 n
    | succ k => simpa [g] using wz_second_interior q hq hq1 n k
  have h := wz_growing_step (F2 q n) (F2 q (n+1)) g (n+1) hg
  simpa [g,wz_second_upper_endpoint q hq hq1 n] using h

end Manuscript15.MadelungJacobiWZ20261204

#print axioms Manuscript15.MadelungJacobiWZ20261204.doubled_divisor_sum
#print axioms Manuscript15.MadelungJacobiWZ20261204.signed_divisor_coefficient
#print axioms Manuscript15.MadelungJacobiWZ20261204.H_pos
#print axioms Manuscript15.MadelungJacobiWZ20261204.wz_second_boundary_zero
#print axioms Manuscript15.MadelungJacobiWZ20261204.wz_second_interior
#print axioms Manuscript15.MadelungJacobiWZ20261204.wz_second_upper_endpoint
#print axioms Manuscript15.MadelungJacobiWZ20261204.wz_second_row_step
