import Mathlib

/-!
M15, 2026-12-15 DEDEKIND_COMPLETE, eq. (1698), and its preceding
marked-lift action comparison. Source SHA256 of 15.tex:
b2390f9924798802953479dedfc27513e24ac4cfe2dcccd045ee94a5d6cfa4dc.

This module isolates the finite arithmetic and the scalar comparison.
The identification with the Kronecker character, analytic class number
formula, class-group/reduced-form correspondence and geometric distance
result are not asserted as formalised here.
-/
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace Manuscript15.DedekindSpinDistance

def chi8 (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

def chi7 (n : ℕ) : ℤ :=
  if n % 7 = 0 then 0 else
    if n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 then 1 else -1

def chi56 (n : ℕ) : ℤ := chi8 n * chi7 n

theorem character_period (n : ℕ) : chi56 (n + 56) = chi56 n := by
  simp [chi56, chi8, chi7, Nat.add_mod]

theorem character_positive_residues :
    (List.range 56).filter (fun n => chi56 n == 1) =
      [1,3,5,9,13,15,19,23,25,27,39,45] := by decide

theorem character_negative_residues :
    (List.range 56).filter (fun n => chi56 n == -1) =
      [11,17,29,31,33,37,41,43,47,51,53,55] := by decide

theorem character_zero_residues :
    (List.range 56).filter (fun n => chi56 n == 0) =
      [0,2,4,6,7,8,10,12,14,16,18,20,21,22,24,26,28,30,32,34,35,36,38,40,42,44,46,48,49,50,52,54] := by decide

theorem character_sum :
    (∑ n ∈ Finset.range 56, chi56 n) = 0 := by decide

theorem character_first_moment :
    (∑ n ∈ Finset.range 56, (n : ℤ) * chi56 n) = -224 := by decide

theorem character_second_moment :
    (∑ n ∈ Finset.range 56, (n : ℤ)^2 * chi56 n) = -12544 := by decide

theorem character_odd_on_period (n : ℕ) (hn : n ≤ 56) :
    chi56 (56 - n) = -chi56 n := by
  interval_cases n <;> decide

theorem character_support_on_period (n : ℕ) (hn : n < 56) :
    chi56 n ≠ 0 ↔ Nat.Coprime n 56 := by
  interval_cases n <;> decide

/-- Finite conductor obstruction on units. Not a proof of the
    Kronecker character identification or analytic conductor theorem. -/
theorem no_proper_divisor_induction (d : ℕ) (hd : d ∣ 56)
    (hd' : d < 56) :
    ∃ a b : ℕ, a < 56 ∧ b < 56 ∧ Nat.Coprime a 56 ∧
      Nat.Coprime b 56 ∧ a % d = b % d ∧ chi56 a ≠ chi56 b := by
  have hdpos : 0 < d := by
    by_contra hn
    have hz : d = 0 := by omega
    subst d
    norm_num at hd
  interval_cases d <;> first
    | exact ⟨1, 11, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 17, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 29, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | norm_num at hd

/-- Reduced positive definite forms, with the usual boundary convention. -/
def Reduced56 (a b c : ℤ) : Prop :=
  0 < a ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧
    (a = c → 0 ≤ b) ∧ b*b - 4*a*c = -56

theorem reduced_le_four {a b c : ℤ} (h : Reduced56 a b c) : a ≤ 4 := by
  rcases h with ⟨ha, hb₁, hb₂, hac, _, hd⟩
  have h₁ := mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ a+b by omega)
  have h₂ := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ c-a by omega)
  have h₃ : 3*a*a ≤ 56 := by nlinarith
  by_contra hh
  have h₄ := mul_nonneg (show 0 ≤ a-5 by omega) (show 0 ≤ a+5 by omega)
  nlinarith

theorem reduced_classification {a b c : ℤ} (h : Reduced56 a b c) :
    (a = 1 ∧ b = 0 ∧ c = 14) ∨
    (a = 2 ∧ b = 0 ∧ c = 7) ∨
    (a = 3 ∧ b = -2 ∧ c = 5) ∨
    (a = 3 ∧ b = 2 ∧ c = 5) := by
  have hab := reduced_le_four h
  rcases h with ⟨ha, hb₁, hb₂, hac, hboundary, hd⟩
  interval_cases a <;> interval_cases b <;> norm_num at * <;> omega

theorem reduced_forms_exist :
    Reduced56 1 0 14 ∧ Reduced56 2 0 7 ∧
    Reduced56 3 (-2) 5 ∧ Reduced56 3 2 5 := by
  norm_num [Reduced56]

theorem reduced_forms_primitive {a b c : ℤ} (h : Reduced56 a b c) :
    Int.gcd a (Int.gcd b c : ℤ) = 1 := by
  rcases reduced_classification h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem order_basis_discriminant :
    (2 : ℤ) * (-28) - 0^2 = -56 := by norm_num

theorem order_norm_one {a b : ℤ} (h : a*a + 14*b*b = 1) :
    b = 0 ∧ (a = 1 ∨ a = -1) := by
  have hb : b = 0 := by
    by_contra hn
    have hcases : b ≤ -1 ∨ 1 ≤ b := by omega
    rcases hcases with hc | hc
    · have hh := mul_nonneg (show 0 ≤ -b-1 by omega) (show 0 ≤ -b+1 by omega)
      nlinarith [sq_nonneg a]
    · have hh := mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ b+1 by omega)
      nlinarith [sq_nonneg a]
  subst b
  constructor
  · rfl
  · have hh : a*a = 1 := by simpa using h
    have hz : (a-1)*(a+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz <;> omega

theorem sqrt_discriminant :
    Real.sqrt 56 = 2 * Real.sqrt 14 := by
  rw [show (56 : ℝ) = 4 * 14 by norm_num, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
  norm_num

theorem seven_residues_equal_spin_distance :
    7 * (4 * Real.pi / Real.sqrt 56) = Real.pi * Real.sqrt 14 := by
  have hp : 0 < Real.sqrt 14 := Real.sqrt_pos.2 (by norm_num)
  calc
    _ = 14 * Real.pi / Real.sqrt 14 := by
      rw [sqrt_discriminant]
      field_simp [ne_of_gt hp] <;> ring
    _ = Real.pi * Real.sqrt 14 := by
      apply (div_eq_iff (ne_of_gt hp)).2
      calc
        14 * Real.pi = Real.pi * (14 : ℝ) := by ring
        _ = Real.pi * (Real.sqrt 14)^2 := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (14 : ℝ))]
        _ = Real.pi * Real.sqrt 14 * Real.sqrt 14 := by ring

/-- Only the arithmetic substitution into the analytic formula is proved. -/
theorem residue_from_field_data (residue : ℝ)
    (h : residue = (2 * Real.pi * 4) / (2 * Real.sqrt 56)) :
    7 * residue = Real.pi * Real.sqrt 14 := by
  rw [h]
  calc
    _ = 7 * (4 * Real.pi / Real.sqrt 56) := by
      field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (56 : ℝ)))] <;> ring
    _ = _ := seven_residues_equal_spin_distance

/-- Independent first-moment substitution into the odd-character formula,
    whose analytic justification is a separate obligation. -/
theorem distance_from_character_moment (Lvalue : ℝ)
    (h : Lvalue = -Real.pi *
      ((∑ n ∈ Finset.range 56, (n : ℤ) * chi56 n) : ℝ) /
      (56 * Real.sqrt 56)) :
    7 * Lvalue = Real.pi * Real.sqrt 14 := by
  have hm := congrArg (fun k : ℤ => (k : ℝ)) character_first_moment
  push_cast at hm
  simp only [Int.cast_natCast] at h
  rw [h, hm]
  norm_num
  calc
    _ = 7 * (4 * Real.pi / Real.sqrt 56) := by
      field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (56 : ℝ)))] <;> ring
    _ = _ := seven_residues_equal_spin_distance

theorem spin_distance_sq :
    (Real.pi * Real.sqrt 14)^2 = 14 * Real.pi^2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (14 : ℝ))]
  ring

theorem vertical_distance_strict :
    Real.pi * Real.sqrt 14 < 4 * Real.pi := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hq : Real.sqrt 14 < 4 := by
    have hh := Real.sq_sqrt (by norm_num : 0 ≤ (14 : ℝ))
    have hn := Real.sqrt_nonneg (14 : ℝ)
    by_contra hc
    have hmul := mul_nonneg (show 0 ≤ Real.sqrt 14 - 4 by linarith)
      (show 0 ≤ Real.sqrt 14 + 4 by linarith)
    nlinarith
  nlinarith [mul_pos hp (sub_pos.mpr hq)]

def actionFactor (w m C : ℝ) : ℝ :=
  2*(w+2*(2*m+1))^2-4*w^2+C^2

theorem action_factor_golden (C : ℝ) :
    actionFactor 1 0 C = 14+C^2 := by
  unfold actionFactor
  ring

theorem action_factor_one_gap (m C : ℝ) :
    actionFactor 1 m C - actionFactor 1 0 C = 16*m*(2*m+3) := by
  unfold actionFactor
  ring

theorem action_factor_geometric (w m C x : ℝ)
    (h : 2*w*x = w+2*(2*m+1)) :
    actionFactor w m C = 4*w^2*(2*x^2-1)+C^2 := by
  unfold actionFactor
  rw [← h]
  ring

theorem action_one_strict (m C : ℝ) (hm : 0 < m) :
    actionFactor 1 0 C < actionFactor 1 m C := by
  have h := action_factor_one_gap m C
  have hp : 0 < 16*m*(2*m+3) := by positivity
  linarith

theorem action_multiple_winding_strict (w m C x : ℝ)
    (hw : 2 ≤ w) (hx : 1 < x)
    (h : 2*w*x = w+2*(2*m+1)) :
    actionFactor 1 0 C < actionFactor w m C := by
  rw [action_factor_golden, action_factor_geometric w m C x h]
  have hw2 : 4 ≤ w^2 := by
    nlinarith [mul_nonneg (show 0 ≤ w-2 by linarith) (show 0 ≤ w+2 by linarith)]
  have hx2 : 0 < x^2-1 := by
    nlinarith [mul_pos (show 0 < x-1 by linarith) (show 0 < x+1 by linarith)]
  have hp := mul_pos (show 0 < w^2 by positivity) hx2
  nlinarith

theorem action_unique_minimum (w m : ℕ) (C x : ℝ)
    (hw : 1 ≤ w) (hx : 1 < x)
    (h : 2*(w:ℝ)*x = (w:ℝ)+2*(2*(m:ℝ)+1))
    (hne : (w,m) ≠ (1,0)) :
    actionFactor 1 0 C < actionFactor (w:ℝ) (m:ℝ) C := by
  by_cases hw1 : w = 1
  · subst w
    have hm : 0 < m := by
      by_contra hh
      have hm0 : m = 0 := by omega
      exact hne (by simp [hm0])
    simpa using action_one_strict (m:ℝ) C (by exact_mod_cast hm)
  · have hw2 : 2 ≤ w := by omega
    exact action_multiple_winding_strict (w:ℝ) (m:ℝ) C x
      (by exact_mod_cast hw2) hx h

theorem golden_vs_vertical_factor (C : ℝ) :
    actionFactor 1 0 C < 16 + C^2 := by
  rw [action_factor_golden]
  linarith

end Manuscript15.DedekindSpinDistance

#print axioms Manuscript15.DedekindSpinDistance.character_period
#print axioms Manuscript15.DedekindSpinDistance.character_positive_residues
#print axioms Manuscript15.DedekindSpinDistance.character_negative_residues
#print axioms Manuscript15.DedekindSpinDistance.character_zero_residues
#print axioms Manuscript15.DedekindSpinDistance.character_sum
#print axioms Manuscript15.DedekindSpinDistance.character_first_moment
#print axioms Manuscript15.DedekindSpinDistance.character_second_moment
#print axioms Manuscript15.DedekindSpinDistance.character_odd_on_period
#print axioms Manuscript15.DedekindSpinDistance.character_support_on_period
#print axioms Manuscript15.DedekindSpinDistance.no_proper_divisor_induction
#print axioms Manuscript15.DedekindSpinDistance.reduced_le_four
#print axioms Manuscript15.DedekindSpinDistance.reduced_classification
#print axioms Manuscript15.DedekindSpinDistance.reduced_forms_exist
#print axioms Manuscript15.DedekindSpinDistance.reduced_forms_primitive
#print axioms Manuscript15.DedekindSpinDistance.order_basis_discriminant
#print axioms Manuscript15.DedekindSpinDistance.order_norm_one
#print axioms Manuscript15.DedekindSpinDistance.sqrt_discriminant
#print axioms Manuscript15.DedekindSpinDistance.seven_residues_equal_spin_distance
#print axioms Manuscript15.DedekindSpinDistance.residue_from_field_data
#print axioms Manuscript15.DedekindSpinDistance.distance_from_character_moment
#print axioms Manuscript15.DedekindSpinDistance.spin_distance_sq
#print axioms Manuscript15.DedekindSpinDistance.vertical_distance_strict
#print axioms Manuscript15.DedekindSpinDistance.action_factor_golden
#print axioms Manuscript15.DedekindSpinDistance.action_factor_one_gap
#print axioms Manuscript15.DedekindSpinDistance.action_factor_geometric
#print axioms Manuscript15.DedekindSpinDistance.action_one_strict
#print axioms Manuscript15.DedekindSpinDistance.action_multiple_winding_strict
#print axioms Manuscript15.DedekindSpinDistance.action_unique_minimum
#print axioms Manuscript15.DedekindSpinDistance.golden_vs_vertical_factor
