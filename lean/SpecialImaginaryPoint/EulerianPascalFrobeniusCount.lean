import Mathlib

/-! M14.130 (260–261). Count the actual affine Legendre fibers and
include the unique point at infinity. The geometric smooth-projective
identification and Hasse polynomial coefficient calculation remain separate. -/
open scoped BigOperators
noncomputable section
namespace Manuscript14PascalFrobenius
variable (p : ℕ) [Fact p.Prime]

def cubic (z x : ZMod p) : ZMod p := x*(x-1)*(x-z)

def fiber (z x : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun y => y^2=cubic p z x)

def affineCount (z : ZMod p) : ℕ :=
  ∑ x : ZMod p, (fiber p z x).card

def projectiveCount (z : ZMod p) : ℕ := affineCount p z + 1

def trace (z : ZMod p) : ℤ := (p:ℤ)+1-(projectiveCount p z:ℤ)

def reticularTruncation (q : ZMod p) : ZMod p :=
  ∑ k ∈ Finset.range ((p-1)/2+1), (Nat.choose (2*k) k : ZMod p)^2*q^(2*k)

def hassePolynomial (z : ZMod p) : ZMod p :=
  ∑ k ∈ Finset.range ((p-1)/2+1), (Nat.choose ((p-1)/2) k : ZMod p)^2*z^k

theorem fiber_card (hpodd : 2 < p) (z x : ZMod p) :
    ((fiber p z x).card : ℤ) = quadraticChar (ZMod p) (cubic p z x)+1 := by
  have hc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have he : fiber p z x = {y : ZMod p | y^2 = cubic p z x}.toFinset := by
    ext y
    simp [fiber]
  rw [he]
  exact quadraticChar_card_sqrts hc _

theorem affine_character_count (hpodd : 2 < p) (z : ZMod p) :
    (affineCount p z : ℤ) = (p:ℤ) +
      ∑ x : ZMod p, quadraticChar (ZMod p) (cubic p z x) := by
  unfold affineCount
  push_cast
  simp_rw [fiber_card p hpodd z]
  rw [Finset.sum_add_distrib]
  simp [ZMod.card, add_comm]

theorem trace_character_sum (hpodd : 2 < p) (z : ZMod p) :
    trace p z = -(∑ x : ZMod p, quadraticChar (ZMod p) (cubic p z x)) := by
  unfold trace projectiveCount
  push_cast
  rw [affine_character_count p hpodd z]
  ring

theorem half_prime_index (hpodd : 2 < p) : p/2 = (p-1)/2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem trace_power_sum (hpodd : 2 < p) (z : ZMod p) :
    (trace p z : ZMod p) =
      -(∑ x : ZMod p, (cubic p z x)^((p-1)/2)) := by
  have hc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  rw [trace_character_sum p hpodd z]
  push_cast
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hc, ZMod.card,
    half_prime_index p hpodd]

theorem power_sum_below (i : ℕ) (hi : i < p-1) :
    (∑ x : ZMod p, x^i) = 0 := by
  apply FiniteField.sum_pow_lt_card_sub_one
  simpa [ZMod.card] using hi

#print axioms Manuscript14PascalFrobenius.fiber_card
#print axioms Manuscript14PascalFrobenius.affine_character_count
#print axioms Manuscript14PascalFrobenius.trace_character_sum
#print axioms Manuscript14PascalFrobenius.half_prime_index
#print axioms Manuscript14PascalFrobenius.trace_power_sum
#print axioms Manuscript14PascalFrobenius.power_sum_below

theorem odd_prime_half (hpodd : 2 < p) : 2*((p-1)/2)=p-1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

theorem power_sum_middle (hpodd : 2 < p) :
    (∑ x : ZMod p, x^(p-1)) = -1 := by
  have he : ∀ x : ZMod p, x^(p-1) = 1-(if x=0 then 1 else 0) := by
    intro x
    rw [ZMod.pow_card_sub_one]
    by_cases hx : x=0 <;> simp [hx]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp [ZMod.card]

theorem power_sum_above (hpodd : 2 < p) (i : ℕ)
    (hi : p-1 < i) (hi' : i < 2*(p-1)) :
    (∑ x : ZMod p, x^i) = 0 := by
  have h : i=(p-1)+(i-(p-1)) := by omega
  calc
    (∑ x : ZMod p, x^i) = ∑ x : ZMod p, x^(i-(p-1)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x=0
      · simp [hx,show i≠0 by omega,show i-(p-1)≠0 by omega]
      · conv_lhs => rw [h,pow_add,ZMod.pow_card_sub_one_eq_one hx,one_mul]
    _ = 0 := power_sum_below p _ (by omega)

theorem power_sum_window (hpodd : 2<p) (i : ℕ) (hi : i<2*(p-1)) :
    (∑ x : ZMod p, x^i) = if i=p-1 then -1 else 0 := by
  split
  next h => simpa [h] using power_sum_middle p hpodd
  next h =>
    rcases lt_or_gt_of_ne h with h'|h'
    · exact power_sum_below p i h'
    · exact power_sum_above p hpodd i h' hi

def halfIndex : ℕ := (p-1)/2

/-- Literal binomial expansion of the cubic power. -/
theorem cubic_power_expand (z x : ZMod p) :
    cubic p z x ^ (halfIndex p) =
      ∑ i ∈ Finset.range (halfIndex p+1),
        ∑ j ∈ Finset.range (halfIndex p+1),
          (Nat.choose (halfIndex p) i : ZMod p) *
          (Nat.choose (halfIndex p) j : ZMod p) *
          (-1:ZMod p)^(halfIndex p-i)*(-z)^(halfIndex p-j) *
          x^(halfIndex p+i+j) := by
  let m := halfIndex p
  unfold cubic
  simp only [mul_pow, sub_eq_add_neg, add_pow]
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_add,pow_add]
  ring

/-- The trace modulo p equals the signed Hasse polynomial for the
actual counted Legendre fibers, not a formal coefficient hypothesis. -/
theorem trace_eq_signed_hasse (hpodd : 2<p) (z : ZMod p) :
    (trace p z : ZMod p) = (-1:ZMod p)^(halfIndex p)*hassePolynomial p z := by
  let m := halfIndex p
  have hm : 2*m=p-1 := odd_prime_half p hpodd
  rw [trace_power_sum p hpodd z]
  change -(∑ x : ZMod p, cubic p z x ^ m) = _
  have hexpand : (fun x : ZMod p => cubic p z x^m) = fun x : ZMod p =>
      ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
      (Nat.choose m i : ZMod p)*(Nat.choose m j : ZMod p)*
      (-1:ZMod p)^(m-i)*(-z)^(m-j)*x^(m+i+j) := funext (cubic_power_expand p z)
  rw [hexpand]
  rw [Finset.sum_comm]
  have he : (∑ i ∈ Finset.range (m+1), ∑ x : ZMod p,
        ∑ j ∈ Finset.range (m+1),
        (Nat.choose m i : ZMod p)*(Nat.choose m j : ZMod p)*
        (-1:ZMod p)^(m-i)*(-z)^(m-j)*x^(m+i+j)) =
      ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
        (Nat.choose m i : ZMod p)*(Nat.choose m j : ZMod p)*
        (-1:ZMod p)^(m-i)*(-z)^(m-j)*
        (∑ x : ZMod p, x^(m+i+j)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
  rw [he]
  rw [← Finset.sum_neg_distrib]
  unfold hassePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
  have hj : m-i ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem (m-i) hj]
  · rw [power_sum_window p hpodd _ (by omega),if_pos (by omega),
      Nat.choose_symm hi',show m-(m-i)=i by omega]
    have hs : (-1:ZMod p)^(m-i)*(-z)^i = (-1:ZMod p)^m*z^i := by
      rw [show -z=(-1:ZMod p)*z by ring,mul_pow,← mul_assoc,← pow_add,
        show m-i+i=m by omega]
    rw [show -(↑(m.choose i) * ↑(m.choose i) * (-1:ZMod p)^(m-i) * (-z)^i * -1) =
      (↑(m.choose i):ZMod p)^2*((-1:ZMod p)^(m-i)*(-z)^i) by ring,hs]
    change _ = (-1:ZMod p)^m*((m.choose i:ZMod p)^2*z^i)
    ring
  · intro j hj' hne
    have hj'' := Finset.mem_range.mp hj'
    rw [power_sum_window p hpodd _ (by omega),if_neg (by omega),mul_zero]

/-- The two binomial sequences satisfy the same finite-field recurrence. -/
theorem half_choose_congruence (hpodd : 2<p) (k : ℕ) (hk : k≤halfIndex p) :
    (Nat.choose (halfIndex p) k : ZMod p) * (-4:ZMod p)^k =
      (Nat.centralBinom k : ZMod p) := by
  let m := halfIndex p
  have hm : 2*m=p-1 := odd_prime_half p hpodd
  have hp0 : (p:ZMod p)=0 := by simp
  have hmp : 2*(m:ZMod p)=-1 := by
    have h : 2*m+1=p := by omega
    have he := congrArg (fun a : ℕ => (a:ZMod p)) h
    push_cast at he
    rw [hp0] at he
    linear_combination he
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < m := by omega
    have hkn : ¬ p ∣ (k+1) := by
      intro hd
      have h := Nat.le_of_dvd (by omega : 0<k+1) hd
      omega
    have hne : ((k:ZMod p)+1)≠0 := by
      rw [← Nat.cast_succ]
      exact fun h => hkn ((ZMod.natCast_eq_zero_iff (k+1) p).mp h)
    have hc := congrArg (fun a : ℕ => (a:ZMod p)) (Nat.choose_succ_right_eq m k)
    push_cast at hc
    rw [Nat.cast_sub (by omega : k ≤ m)] at hc
    have hd := congrArg (fun a : ℕ => (a:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hd
    apply mul_left_cancel₀ hne
    rw [pow_succ]
    have hi := ih (by omega)
    calc
      _ = ((Nat.choose m (k+1):ZMod p)*((k:ZMod p)+1))*
          (-4:ZMod p)^k*(-4) := by ring
      _ = 2*(2*(k:ZMod p)+1)*(Nat.centralBinom k:ZMod p) := by
        rw [hc,← hi]
        linear_combination -2*(Nat.choose m k:ZMod p)*(-4:ZMod p)^k*hmp
      _ = _ := hd.symm

theorem reticular_eq_hasse (hpodd : 2<p) (q : ZMod p) :
    reticularTruncation p q = hassePolynomial p (16*q^2) := by
  unfold reticularTruncation hassePolynomial
  apply Finset.sum_congr rfl
  intro k hk
  have h := half_choose_congruence p hpodd k (by
    unfold halfIndex
    have := Finset.mem_range.mp hk
    omega)
  change (Nat.centralBinom k:ZMod p)^2*q^(2*k) = _
  rw [← h,mul_pow,mul_pow,← pow_mul]
  have h16 : (-4:ZMod p)^(k*2)=(16:ZMod p)^k := by
    rw [Nat.mul_comm,pow_mul]
    norm_num
  rw [h16,← pow_mul]
  unfold halfIndex
  ring

theorem trace_reticular (hpodd : 2<p) (q : ZMod p) :
    (trace p (16*q^2) : ZMod p) =
      (-1:ZMod p)^(halfIndex p)*reticularTruncation p q := by
  rw [trace_eq_signed_hasse p hpodd,reticular_eq_hasse p hpodd]

theorem trace_zero_iff_hasse (hpodd : 2<p) (z : ZMod p) :
    (trace p z : ZMod p)=0 ↔ hassePolynomial p z=0 := by
  rw [trace_eq_signed_hasse p hpodd]
  exact mul_eq_zero_iff_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

#print axioms Manuscript14PascalFrobenius.odd_prime_half
#print axioms Manuscript14PascalFrobenius.power_sum_middle
#print axioms Manuscript14PascalFrobenius.power_sum_above
#print axioms Manuscript14PascalFrobenius.power_sum_window
#print axioms Manuscript14PascalFrobenius.cubic_power_expand
#print axioms Manuscript14PascalFrobenius.trace_eq_signed_hasse
#print axioms Manuscript14PascalFrobenius.half_choose_congruence
#print axioms Manuscript14PascalFrobenius.reticular_eq_hasse
#print axioms Manuscript14PascalFrobenius.trace_reticular
#print axioms Manuscript14PascalFrobenius.trace_zero_iff_hasse
end Manuscript14PascalFrobenius
