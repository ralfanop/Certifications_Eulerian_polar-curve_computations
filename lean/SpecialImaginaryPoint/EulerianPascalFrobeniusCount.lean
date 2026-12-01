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
end Manuscript14PascalFrobenius
