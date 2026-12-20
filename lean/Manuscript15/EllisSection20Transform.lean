import Mathlib
import Manuscript15.EllisSection20Overlap

/-!
M15 20261219, Proposition "Throat potential and radial null energy".
Exact scalar identities and positivity estimates for the Ellis throat potential,
null-energy density, Fourier profile and closed Eulerian transform.
The operator reduction and Fourier-integral derivation remain separate obligations.
-/
noncomputable section
namespace Manuscript15.EllisSection20Transform

open Manuscript15.EllisSection20Overlap

def nullEnergy (a G ell : ℝ) : ℝ :=
  -throatV a ell / (4*Real.pi*G)

def fourierV (a q : ℝ) : ℝ :=
  Real.pi/(2*a) * (1+a* |q|) * Real.exp (-a* |q|)

def avgIntegrand (a p t : ℝ) : ℝ :=
  (1+a* |p| *t) * Real.exp (-a* |p| *t)

def closedNumerator (x : ℝ) : ℝ :=
  2-(2+x)*Real.exp (-x)

def eulerClosed (a p : ℝ) : ℝ :=
  if p=0 then Real.pi/(2*a)
  else Real.pi/(2*a^2* |p|) * closedNumerator (a* |p|)

theorem nullEnergy_even (a G ell : ℝ) :
    nullEnergy a G (-ell) = nullEnergy a G ell := by
  simp [nullEnergy, throatV_even]

theorem nullEnergy_negative (a G ell : ℝ) (ha : a ≠ 0) (hG : 0 < G) :
    nullEnergy a G ell < 0 := by
  unfold nullEnergy
  exact div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (throatV_positive a ell ha))
    (by positivity)

theorem nullEnergy_at_throat (a G : ℝ) (ha : a ≠ 0) :
    nullEnergy a G 0 = -(1/a^2)/(4*Real.pi*G) := by
  unfold nullEnergy
  rw [throatV_zero a ha]

theorem nullEnergy_recovers_potential (a G ell : ℝ) (hG : G ≠ 0) :
    -(4*Real.pi*G) * nullEnergy a G ell = throatV a ell := by
  unfold nullEnergy
  field_simp [hG, ne_of_gt Real.pi_pos]

theorem fourierV_even (a q : ℝ) :
    fourierV a (-q) = fourierV a q := by
  simp [fourierV, abs_neg]

theorem fourierV_zero (a : ℝ) :
    fourierV a 0 = Real.pi/(2*a) := by
  simp [fourierV]

theorem fourierV_positive (a q : ℝ) (ha : 0 < a) :
    0 < fourierV a q := by
  unfold fourierV
  have hfac : 0 < Real.pi/(2*a) := by positivity
  have hlin : 0 < 1+a* |q| := by positivity
  exact mul_pos (mul_pos hfac hlin) (Real.exp_pos _)

theorem avgIntegrand_zero_p (a t : ℝ) :
    avgIntegrand a 0 t = 1 := by
  simp [avgIntegrand]

theorem avgIntegrand_zero_t (a p : ℝ) :
    avgIntegrand a p 0 = 1 := by
  simp [avgIntegrand]

theorem avgIntegrand_even (a p t : ℝ) :
    avgIntegrand a (-p) t = avgIntegrand a p t := by
  simp [avgIntegrand, abs_neg]

theorem avgIntegrand_positive (a p t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 < avgIntegrand a p t := by
  unfold avgIntegrand
  have hlin : 0 < 1+a* |p| *t := by positivity
  exact mul_pos hlin (Real.exp_pos _)

theorem avgIntegrand_le_one (a p t : ℝ) :
    avgIntegrand a p t ≤ 1 := by
  unfold avgIntegrand
  have h : 1 + a * |p| * t ≤ Real.exp (a * |p| * t) := by
    simpa [add_comm] using Real.add_one_le_exp (a * |p| * t)
  have hm := mul_le_mul_of_nonneg_right h
    (Real.exp_pos (-a * |p| * t)).le
  have he : Real.exp (a * |p| * t) * Real.exp (-a * |p| * t) = 1 := by
    rw [← Real.exp_add]
    have hz : a * |p| * t + (-a * |p| * t) = 0 := by ring
    rw [hz, Real.exp_zero]
  calc
    (1 + a * |p| * t) * Real.exp (-a * |p| * t)
        ≤ Real.exp (a * |p| * t) * Real.exp (-a * |p| * t) := hm
    _ = 1 := he

theorem fourierV_le_throat_value (a q : ℝ) (ha : 0 < a) :
    fourierV a q ≤ Real.pi/(2*a) := by
  have h := avgIntegrand_le_one a q 1
  simp [avgIntegrand] at h
  have hf : 0 ≤ Real.pi/(2*a) := by positivity
  have hm := mul_le_mul_of_nonneg_left h hf
  simpa [fourierV, mul_assoc] using hm

theorem closedNumerator_zero :
    closedNumerator 0 = 0 := by
  norm_num [closedNumerator]

theorem closedNumerator_nonnegative (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ closedNumerator x := by
  have h1 : 1+x ≤ Real.exp x := by
    simpa [add_comm] using Real.add_one_le_exp x
  have h2 : 2+x ≤ 2*(1+x) := by linarith
  have h3 : 2*(1+x) ≤ 2*Real.exp x :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h4 : (2+x)*Real.exp (-x) ≤
      (2*Real.exp x)*Real.exp (-x) :=
    mul_le_mul_of_nonneg_right (le_trans h2 h3) (Real.exp_pos (-x)).le
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold closedNumerator
  rw [mul_assoc, he] at h4
  linarith

theorem eulerClosed_zero (a : ℝ) :
    eulerClosed a 0 = Real.pi/(2*a) := by
  simp [eulerClosed]

theorem eulerClosed_even (a p : ℝ) :
    eulerClosed a (-p) = eulerClosed a p := by
  by_cases hp : p=0
  · subst p
    simp [eulerClosed]
  · have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
    simp [eulerClosed, hp, hnp, abs_neg]

theorem eulerClosed_nonnegative (a p : ℝ) (ha : 0 < a) :
    0 ≤ eulerClosed a p := by
  by_cases hp : p=0
  · simp [eulerClosed, hp]
    positivity
  · rw [eulerClosed, if_neg hp]
    have hfac : 0 ≤ Real.pi/(2*a^2* |p|) := by positivity
    have hnum := closedNumerator_nonnegative (a* |p|) (by positivity)
    exact mul_nonneg hfac hnum

theorem eulerClosed_nonzero_formula (a p : ℝ) (hp : p ≠ 0) :
    eulerClosed a p =
      Real.pi/(2*a^2* |p|) * closedNumerator (a* |p|) := by
  simp [eulerClosed, hp]

theorem eulerClosed_zero_positive (a : ℝ) (ha : 0 < a) :
    0 < eulerClosed a 0 := by
  rw [eulerClosed_zero]
  positivity

end Manuscript15.EllisSection20Transform

#print axioms Manuscript15.EllisSection20Transform.nullEnergy_even
#print axioms Manuscript15.EllisSection20Transform.nullEnergy_negative
#print axioms Manuscript15.EllisSection20Transform.nullEnergy_at_throat
#print axioms Manuscript15.EllisSection20Transform.nullEnergy_recovers_potential
#print axioms Manuscript15.EllisSection20Transform.fourierV_even
#print axioms Manuscript15.EllisSection20Transform.fourierV_zero
#print axioms Manuscript15.EllisSection20Transform.fourierV_positive
#print axioms Manuscript15.EllisSection20Transform.avgIntegrand_zero_p
#print axioms Manuscript15.EllisSection20Transform.avgIntegrand_zero_t
#print axioms Manuscript15.EllisSection20Transform.avgIntegrand_even
#print axioms Manuscript15.EllisSection20Transform.avgIntegrand_positive
#print axioms Manuscript15.EllisSection20Transform.avgIntegrand_le_one
#print axioms Manuscript15.EllisSection20Transform.fourierV_le_throat_value
#print axioms Manuscript15.EllisSection20Transform.closedNumerator_zero
#print axioms Manuscript15.EllisSection20Transform.closedNumerator_nonnegative
#print axioms Manuscript15.EllisSection20Transform.eulerClosed_zero
#print axioms Manuscript15.EllisSection20Transform.eulerClosed_even
#print axioms Manuscript15.EllisSection20Transform.eulerClosed_nonnegative
#print axioms Manuscript15.EllisSection20Transform.eulerClosed_nonzero_formula
#print axioms Manuscript15.EllisSection20Transform.eulerClosed_zero_positive
