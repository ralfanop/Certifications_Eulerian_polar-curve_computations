import SpecialImaginaryPoint.EulerianStieltjesPade
import Mathlib.NumberTheory.Real.Irrational

/-! Arithmetic of the actual spin parameter m = 2J+1 ≥ 2.
The monic quadratic, irrationality, conjugate bounds and integral traces
give the quadratic Pisot-unit criterion. The integer minimizer is explicit,
rather than a premise about nearest-integer approximation. -/
namespace M14.EulerianSpin
noncomputable section

def spinDisc (m : ℕ) : ℝ := Real.sqrt ((m:ℝ)^2-1)
def pisotUnit (m : ℕ) : ℝ := m+spinDisc m
def pisotConj (m : ℕ) : ℝ := m-spinDisc m

theorem spinDisc_sq (m : ℕ) (hm : 2 ≤ m) :
    spinDisc m^2 = (m:ℝ)^2-1 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact Real.sq_sqrt (by nlinarith)

theorem spinDisc_pos (m : ℕ) (hm : 2 ≤ m) : 0 < spinDisc m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact Real.sqrt_pos.2 (by nlinarith)

theorem pisot_sum (m : ℕ) : pisotUnit m+pisotConj m = 2*(m:ℝ) := by
  unfold pisotUnit pisotConj
  ring

theorem pisot_norm (m : ℕ) (hm : 2 ≤ m) : pisotUnit m*pisotConj m = 1 := by
  unfold pisotUnit pisotConj
  nlinarith [spinDisc_sq m hm]

theorem pisot_unit_gt_two (m : ℕ) (hm : 2 ≤ m) : 2 < pisotUnit m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold pisotUnit
  linarith [spinDisc_pos m hm]

theorem pisot_conj_eq_inv (m : ℕ) (hm : 2 ≤ m) : pisotConj m = 1/pisotUnit m := by
  have h : pisotUnit m ≠ 0 := by linarith [pisot_unit_gt_two m hm]
  apply (eq_div_iff h).2
  rw [mul_comm,pisot_norm m hm]

theorem pisot_conj_pos (m : ℕ) (hm : 2 ≤ m) : 0 < pisotConj m := by
  rw [pisot_conj_eq_inv m hm]
  exact div_pos (by norm_num) (by linarith [pisot_unit_gt_two m hm])

theorem pisot_conj_lt_half (m : ℕ) (hm : 2 ≤ m) : pisotConj m < 1/2 := by
  rw [pisot_conj_eq_inv m hm]
  apply (div_lt_iff₀ (by linarith [pisot_unit_gt_two m hm] : 0 < pisotUnit m)).2
  linarith [pisot_unit_gt_two m hm]

theorem pisot_unit_quadratic (m : ℕ) (hm : 2 ≤ m) :
    pisotUnit m^2-2*(m:ℝ)*pisotUnit m+1 = 0 := by
  unfold pisotUnit
  nlinarith [spinDisc_sq m hm]

theorem pisot_conj_quadratic (m : ℕ) (hm : 2 ≤ m) :
    pisotConj m^2-2*(m:ℝ)*pisotConj m+1 = 0 := by
  unfold pisotConj
  nlinarith [spinDisc_sq m hm]

theorem spinDisc_not_square (m : ℕ) (hm : 2 ≤ m) :
    ¬ IsSquare (m^2-1) := by
  rintro ⟨k,hk⟩
  have hm1 : 1 ≤ m*m := by nlinarith
  rw [pow_two] at hk
  have hsq : m*m = k*k+1 := by omega
  have hlt : k < m := by
    by_contra! hle
    have hh := Nat.mul_le_mul hle hle
    omega
  have hk1 : 1 ≤ k := by
    by_contra! hh
    have hz : k = 0 := by omega
    subst k
    nlinarith
  have hkm : k+1 ≤ m := by omega
  have hh := Nat.mul_le_mul hkm hkm
  nlinarith

theorem spinDisc_irrational (m : ℕ) (hm : 2 ≤ m) : Irrational (spinDisc m) := by
  have hn : 1 ≤ m^2 := by nlinarith
  unfold spinDisc
  rw [← Nat.cast_pow,← Nat.cast_one,← Nat.cast_sub hn]
  exact irrational_sqrt_natCast_iff.mpr (spinDisc_not_square m hm)

theorem pisotUnit_irrational (m : ℕ) (hm : 2 ≤ m) : Irrational (pisotUnit m) := by
  unfold pisotUnit
  exact (spinDisc_irrational m hm).natCast_add m

/-- Integral trace sequence of the two quadratic conjugates. -/
def pisotTrace (m : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => 2*(m:ℤ)
  | n+2 => 2*(m:ℤ)*pisotTrace m (n+1)-pisotTrace m n

theorem pisot_power_recurrence (x a : ℝ) (h : x^2-a*x+1=0) (n : ℕ) :
    x^(n+2) = a*x^(n+1)-x^n := by
  rw [pow_succ x (n+1),pow_succ x n]
  linear_combination x^n*h

theorem pisotTrace_pair (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (pisotTrace m n:ℝ) = pisotUnit m^n+pisotConj m^n ∧
    (pisotTrace m (n+1):ℝ) = pisotUnit m^(n+1)+pisotConj m^(n+1) := by
  induction n with
  | zero =>
    constructor
    · norm_num [pisotTrace]
    · simpa [pisotTrace] using (pisot_sum m).symm
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change (pisotTrace m (n+2):ℝ) = pisotUnit m^(n+2)+pisotConj m^(n+2)
    rw [pisotTrace]
    push_cast
    rw [ih.1,ih.2,pisot_power_recurrence _ _ (pisot_unit_quadratic m hm) n,
      pisot_power_recurrence _ _ (pisot_conj_quadratic m hm) n]
    ring

theorem pisotTrace_eq (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (pisotTrace m n:ℝ) = pisotUnit m^n+pisotConj m^n :=
  (pisotTrace_pair m hm n).1

theorem pisotTrace_error (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    |(pisotTrace m n:ℝ)-pisotUnit m^n| = pisotConj m^n := by
  rw [pisotTrace_eq m hm n]
  have h : pisotUnit m^n+pisotConj m^n-pisotUnit m^n = pisotConj m^n := by ring
  rw [h,abs_of_nonneg (pow_nonneg (pisot_conj_pos m hm).le n)]

theorem pisotTrace_error_lt_half (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : 0 < n) :
    pisotConj m^n < 1/2 := by
  have hq := pisot_conj_pos m hm
  have hq1 := pisot_conj_lt_half m hm
  have hp : pisotConj m^n ≤ pisotConj m^1 :=
    pow_le_pow_of_le_one hq.le (by linarith) (by omega)
  rw [pow_one] at hp
  linarith

theorem pisotTrace_nearest (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : 0 < n)
    (z : ℤ) (hz : z ≠ pisotTrace m n) :
    pisotConj m^n < |(z:ℝ)-pisotUnit m^n| := by
  have hzi : (1:ℤ) ≤ |z-pisotTrace m n| := by
    by_cases hh : 0 ≤ z-pisotTrace m n
    · rw [abs_of_nonneg hh]; omega
    · rw [abs_of_neg (lt_of_not_ge hh)]; omega
  have hzr : (1:ℝ) ≤ |(z:ℝ)-(pisotTrace m n:ℝ)| := by exact_mod_cast hzi
  have ht := abs_sub_le (z:ℝ) (pisotUnit m^n) (pisotTrace m n:ℝ)
  rw [abs_sub_comm (pisotUnit m^n),pisotTrace_error m hm n] at ht
  linarith [pisotTrace_error_lt_half m hm n hn]

theorem pisot_parameter (m : ℕ) (hm : 2 ≤ m) :
    4*pisotConj m/(1-pisotConj m)^2 = 2/((m:ℝ)-1) := by
  have hq := pisot_conj_lt_half m hm
  have hq0 := pisot_conj_pos m hm
  have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1-pisotConj m ≠ 0 := by linarith
  have h2 : (m:ℝ)-1 ≠ 0 := by linarith
  field_simp [h1,h2]
  nlinarith [pisot_conj_quadratic m hm]

theorem pisot_uniform_rate (m : ℕ) (hm : 2 ≤ m) :
    pisotConj m ≤ 2-Real.sqrt 3 := by
  have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd : Real.sqrt 3 ≤ spinDisc m := by
    unfold spinDisc
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hu : 2+Real.sqrt 3 ≤ pisotUnit m := by unfold pisotUnit; linarith
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs0 := Real.sqrt_nonneg 3
  have h3 : Real.sqrt 3 < 2 := by nlinarith
  rw [pisot_conj_eq_inv m hm]
  apply (div_le_iff₀ (by linarith [pisot_unit_gt_two m hm] : 0 < pisotUnit m)).2
  have he : (2-Real.sqrt 3)*(2+Real.sqrt 3)=1 := by nlinarith
  calc
    1 = (2-Real.sqrt 3)*(2+Real.sqrt 3) := he.symm
    _ ≤ (2-Real.sqrt 3)*pisotUnit m := mul_le_mul_of_nonneg_left hu (by linarith)

theorem pade_geometric_bound (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    |padeIter r n-(1-r)| ≤ r^(n+1) := by
  have hd := padeDen_pos r hr hr1 n
  have h1 : 0 < 1-r^2 := by nlinarith
  rw [padeIter_error r hr hr1 n,abs_div,abs_mul,abs_mul,abs_of_pos h1,abs_pow,
      abs_neg,abs_of_pos hr,abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  have hpow : r^(n+2) ≤ r^2 := pow_le_pow_of_le_one hr.le hr1.le (by omega)
  have habs : (-r)^(n+2) ≤ r^(n+2) := by
    calc
      _ ≤ |(-r)^(n+2)| := le_abs_self _
      _ = _ := by rw [abs_pow,abs_neg,abs_of_pos hr]
  rw [pow_succ r n]
  exact (show (1-r^2)*r^n*r ≤ r^n*r*(1-(-r)^(n+2)) by
    calc
      _ = (r^n*r)*(1-r^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem pade_spin_uniform (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    |padeIter (pisotConj m) n-(1-pisotConj m)| ≤ (2-Real.sqrt 3)^(n+1) := by
  have hq := pisot_conj_pos m hm
  have hq1 := pisot_conj_lt_half m hm
  exact (pade_geometric_bound _ hq (by linarith) n).trans
    (pow_le_pow_left₀ hq.le (pisot_uniform_rate m hm) _)

theorem pisot_silver : pisotUnit 3 = (1+Real.sqrt 2)^2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hh : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  unfold pisotUnit spinDisc
  norm_num
  rw [hh]
  nlinarith

theorem pisot_golden : pisotUnit 9 = ((1+Real.sqrt 5)/2)^6 := by
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hh : Real.sqrt 80 = 4*Real.sqrt 5 := by
    rw [show (80:ℝ)=16*5 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
    norm_num
  unfold pisotUnit spinDisc
  norm_num
  rw [hh]
  have h3 : (Real.sqrt 5)^3=5*Real.sqrt 5 := by
    linear_combination Real.sqrt 5*h5
  have h4 : (Real.sqrt 5)^4=25 := by
    linear_combination ((Real.sqrt 5)^2+5)*h5
  have h5p : (Real.sqrt 5)^5=25*Real.sqrt 5 := by
    linear_combination (Real.sqrt 5*((Real.sqrt 5)^2+5))*h5
  have h6 : (Real.sqrt 5)^6=125 := by
    linear_combination ((Real.sqrt 5)^4+5*(Real.sqrt 5)^2+25)*h5
  ring_nf
  nlinarith [h3,h4,h5p,h6]

#print axioms spinDisc_sq
#print axioms spinDisc_pos
#print axioms pisot_sum
#print axioms pisot_norm
#print axioms pisot_unit_gt_two
#print axioms pisot_conj_eq_inv
#print axioms pisot_conj_pos
#print axioms pisot_conj_lt_half
#print axioms pisot_unit_quadratic
#print axioms pisot_conj_quadratic
#print axioms spinDisc_not_square
#print axioms spinDisc_irrational
#print axioms pisotUnit_irrational
#print axioms pisot_power_recurrence
#print axioms pisotTrace_pair
#print axioms pisotTrace_eq
#print axioms pisotTrace_error
#print axioms pisotTrace_error_lt_half
#print axioms pisotTrace_nearest
#print axioms pisot_parameter
#print axioms pisot_uniform_rate
#print axioms pade_geometric_bound
#print axioms pade_spin_uniform
#print axioms pisot_silver
#print axioms pisot_golden
end
end M14.EulerianSpin
