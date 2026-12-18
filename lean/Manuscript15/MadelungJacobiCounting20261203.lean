import Manuscript15.MadelungGeneralLattice20261203

noncomputable section
open scoped BigOperators
namespace Manuscript15.MadelungJacobiCounting20261203
open Manuscript15.MadelungGeneralLattice20261203

/-- A finite cube contains the entire shell of squared norm m, including
all signs and ordered coordinates. -/
def shell (n m : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
    (fun k => normSq k = (m : ℤ))

theorem mem_shell_iff (n m : ℕ) (k : Fin n → ℤ) :
    k ∈ shell n m ↔ normSq k = (m : ℤ) := by
  classical
  unfold shell
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_,h⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : k i ^ 2 ≤ (m : ℤ) := by
      rw [← h]
      unfold normSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
    have hm : 0 ≤ (m : ℤ) := by positivity
    constructor
    · by_contra! hh
      have h1 : k i ≤ -1 := by omega
      have h2 : 0 ≤ k i * (k i + 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith
    · by_contra! hh
      have h1 : 1 ≤ k i := by omega
      have h2 : 0 ≤ k i * (k i - 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith

def r4 (m : ℕ) : ℕ := (shell 4 m).card

def jacobiDivisorSum (m : ℕ) : ℕ :=
  8 * ∑ d ∈ m.divisors.filter (fun d => ¬ 4 ∣ d), d

/-- The arithmetic theorem to be proved, not a new axiom. -/
def JacobiFourSquares : Prop :=
  ∀ m : ℕ, 0 < m → r4 m = jacobiDivisorSum m

theorem shell_zero (n : ℕ) : shell n 0 = {0} := by
  ext k
  rw [mem_shell_iff, Nat.cast_zero, normSq_eq_zero_iff, Finset.mem_singleton]

theorem r4_zero : r4 0 = 1 := by
  simp [r4, shell_zero]

theorem shell_sign (n m : ℕ) (k : Fin n → ℤ) (hk : k ∈ shell n m) :
    alternatingSign k = shellSign (m : ℤ) := by
  rw [alternatingSign_eq_shellSign, (mem_shell_iff n m k).1 hk]

/-- Algebraic certificate for the interior WZ recurrence (b) of Andrews,
Ekhad and Zeilberger, Amer. Math. Monthly 100 (1993), 273-276.
a=q^(N+1), b=q^k. This is the normalized rational identity after
division by the current nonzero summand, not the finite sum identity. -/
theorem wz_second_ratio {K : Type*} [Field K] (a b : K) (ha : 1+a ≠ 0) :
    b*(1-a)/(1+a)-1 =
      -a*(1+b)/(1+a)-(1-b)/(1+a) := by
  field_simp [ha] <;> ring

/-- Normalized rational identity for the first interior WZ recurrence.
The factors are the ratios of the consecutive H-products; the separate
boundary and q-adic coefficient arguments remain to be assembled. -/
theorem wz_first_ratio {K : Type*} [Field K] (a b : K)
    (ha : 1-a ≠ 0) (ha' : 1+a ≠ 0) (hb : b ≠ 0)
    (hab : 1-a*b ≠ 0) (hba : b-a ≠ 0) :
    ((1+a)/(1-a))^2*((1+a*b)/(1-a*b))*((b+a)/(b-a))-1 =
      a*(1+a^2)*(1+b)^2/(b*(1-a)^3*(1+a)) *
        ((1+a*b)/(1-a*b)+(b+a)/(b-a)) := by
  field_simp [ha,ha',hb,hab,hba] <;> ring

end Manuscript15.MadelungJacobiCounting20261203

#print axioms Manuscript15.MadelungJacobiCounting20261203.mem_shell_iff
#print axioms Manuscript15.MadelungJacobiCounting20261203.shell_zero
#print axioms Manuscript15.MadelungJacobiCounting20261203.r4_zero
#print axioms Manuscript15.MadelungJacobiCounting20261203.shell_sign
#print axioms Manuscript15.MadelungJacobiCounting20261203.wz_second_ratio
#print axioms Manuscript15.MadelungJacobiCounting20261203.wz_first_ratio
