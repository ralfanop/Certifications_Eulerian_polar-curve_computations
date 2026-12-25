import M15_Jost522_ExplicitProfile

/-! Smooth integral representation of sinh(ku)/(ku), and its arbitrary
integer powers. The removable value is part of the definition. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace M15.Normalized

def B (k u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, Real.cosh (k*u*t)
def B1 (k u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, k*t*Real.sinh (k*u*t)
def B2 (k u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, (k*t)^2*Real.cosh (k*u*t)

theorem B_deriv (k u : ℝ) : HasDerivAt (B k) (B1 k u) u := by
  unfold B B1
  refine M15.Jost522.Fredholm.Eulerian.integral_param_deriv (fun u t => Real.cosh (k*u*t)) (fun u t => k*t*Real.sinh (k*u*t)) ?_ ?_ ?_ u
  · fun_prop
  · fun_prop
  · intro u t
    convert (((hasDerivAt_id u).const_mul k).mul_const t).cosh using 1
    simp only [id_eq]
    ring

theorem B1_deriv (k u : ℝ) : HasDerivAt (B1 k) (B2 k u) u := by
  unfold B1 B2
  refine M15.Jost522.Fredholm.Eulerian.integral_param_deriv (fun u t => k*t*Real.sinh (k*u*t)) (fun u t => (k*t)^2*Real.cosh (k*u*t)) ?_ ?_ ?_ u
  · fun_prop
  · fun_prop
  · intro u t
    convert ((((hasDerivAt_id u).const_mul k).mul_const t).sinh.const_mul (k*t)) using 1
    simp only [id_eq]
    ring

theorem B_cont (k : ℝ) : Continuous (B k) :=
  continuous_iff_continuousAt.mpr fun u => (B_deriv k u).continuousAt

theorem B1_cont (k : ℝ) : Continuous (B1 k) :=
  continuous_iff_continuousAt.mpr fun u => (B1_deriv k u).continuousAt

theorem B2_cont (k : ℝ) : Continuous (B2 k) := by
  exact continuous_iff_continuousAt.mpr fun u =>
    (M15.Jost522.Fredholm.Eulerian.integral_param_deriv
      (fun u t => (k*t)^2*Real.cosh (k*u*t))
      (fun u t => (k*t)^3*Real.sinh (k*u*t))
      (by fun_prop) (by fun_prop)
      (fun u t => by
        convert ((((hasDerivAt_id u).const_mul k).mul_const t).cosh.const_mul ((k*t)^2)) using 1
        simp only [id_eq]
        ring) u).continuousAt

theorem B_zero (k : ℝ) : B k 0 = 1 := by simp [B]
theorem B1_zero (k : ℝ) : B1 k 0 = 0 := by simp [B1]

theorem B_even (k u : ℝ) : B k (-u) = B k u := by
  unfold B
  apply intervalIntegral.integral_congr
  intro t _
  simp [mul_neg,neg_mul,Real.cosh_neg]

theorem B1_odd (k u : ℝ) : B1 k (-u) = -B1 k u := by
  unfold B1
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp [mul_neg,neg_mul,Real.sinh_neg]

theorem B2_even (k u : ℝ) : B2 k (-u) = B2 k u := by
  unfold B2
  apply intervalIntegral.integral_congr
  intro t _
  simp [mul_neg,neg_mul,Real.cosh_neg]

theorem B_ge_one (k u : ℝ) : 1 ≤ B k u := by
  have hh : (∫ t in (0:ℝ)..1, (1:ℝ)) ≤ B k u := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact continuous_const.intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun t => Real.cosh (k*u*t))).intervalIntegrable _ _
    · intro t _
      exact Real.one_le_cosh _
  simpa using hh

theorem B_pos (k u : ℝ) : 0 < B k u := zero_lt_one.trans_le (B_ge_one k u)

theorem B1_nonneg {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) : 0 ≤ B1 k u := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact mul_nonneg (mul_nonneg hk ht.1) (Real.sinh_nonneg_iff.mpr (mul_nonneg (mul_nonneg hk hu) ht.1))

theorem B2_nonneg (k u : ℝ) : 0 ≤ B2 k u := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t _
  positivity

theorem B1_le {k u : ℝ} (hk : 0 ≤ k) (_hu : 0 ≤ u) : B1 k u ≤ k*B k u := by
  unfold B1 B
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (by fun_prop : Continuous (fun t => k*t*Real.sinh (k*u*t))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun t => k*Real.cosh (k*u*t))).intervalIntegrable _ _
  intro t ht
  exact (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh _).le (mul_nonneg hk ht.1)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hk (sub_nonneg.mpr ht.2)]) (Real.cosh_pos _).le)

theorem B2_le {k : ℝ} (hk : 0 ≤ k) (u : ℝ) : B2 k u ≤ k^2*B k u := by
  unfold B2 B
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (by fun_prop : Continuous (fun t => (k*t)^2*Real.cosh (k*u*t))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun t => k^2*Real.cosh (k*u*t))).intervalIntegrable _ _
  intro t ht
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hk ht.1) (by nlinarith [mul_nonneg hk (sub_nonneg.mpr ht.2)]) 2)
    (Real.cosh_pos _).le

theorem B_formula (k u : ℝ) (h : k*u ≠ 0) : B k u = Real.sinh (k*u)/(k*u) := by
  unfold B
  have hd (t : ℝ) : HasDerivAt (fun t => Real.sinh (k*u*t)/(k*u))
      (Real.cosh (k*u*t)) t := by
    convert (((hasDerivAt_id t).const_mul (k*u)).sinh.div_const (k*u)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp
  · exact (by fun_prop : Continuous (fun t => Real.cosh (k*u*t))).intervalIntegrable _ _

def A (k : ℝ) (n : ℕ) (u : ℝ) : ℝ := B k u ^ n
def A1 (k : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, u => A1 k n u * B k u + A k n u * B1 k u
def A2 (k : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, u => A2 k n u * B k u + 2*A1 k n u*B1 k u + A k n u*B2 k u

theorem A_succ (k : ℝ) (n : ℕ) (u : ℝ) : A k (n+1) u = A k n u*B k u := by simp [A,pow_succ]

theorem A_deriv (k : ℝ) (n : ℕ) (u : ℝ) : HasDerivAt (A k n) (A1 k n u) u := by
  induction n with
  | zero => simpa [A,A1] using hasDerivAt_const u (1:ℝ)
  | succ n ih =>
    simpa only [show A k (n+1) = fun x => A k n x*B k x by exact funext (A_succ k n),A1] using ih.mul (B_deriv k u)

theorem A1_deriv (k : ℝ) (n : ℕ) (u : ℝ) : HasDerivAt (A1 k n) (A2 k n u) u := by
  induction n with
  | zero => simpa [A1,A2] using hasDerivAt_const u (0:ℝ)
  | succ n ih =>
    convert (ih.mul (B_deriv k u)).add ((A_deriv k n u).mul (B1_deriv k u)) using 1
    rw [A2]
    ring

theorem A_cont (k : ℝ) (n : ℕ) : Continuous (A k n) := (B_cont k).pow n
theorem A1_cont (k : ℝ) (n : ℕ) : Continuous (A1 k n) :=
  continuous_iff_continuousAt.mpr fun u => (A1_deriv k n u).continuousAt
theorem A2_cont (k : ℝ) (n : ℕ) : Continuous (A2 k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ((ih.mul (B_cont k)).add ((continuous_const.mul (A1_cont k n)).mul (B1_cont k))).add ((A_cont k n).mul (B2_cont k))

theorem A_zero (k : ℝ) (n : ℕ) : A k n 0 = 1 := by simp [A,B_zero]
theorem A1_zero (k : ℝ) (n : ℕ) : A1 k n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [A1,ih,B1_zero]

theorem A_ge_one (k : ℝ) (n : ℕ) (u : ℝ) : 1 ≤ A k n u := one_le_pow₀ (B_ge_one k u)
theorem A_pos (k : ℝ) (n : ℕ) (u : ℝ) : 0 < A k n u := zero_lt_one.trans_le (A_ge_one k n u)
theorem A_even (k : ℝ) (n : ℕ) (u : ℝ) : A k n (-u) = A k n u := by simp [A,B_even]
theorem A1_odd (k : ℝ) (n : ℕ) (u : ℝ) : A1 k n (-u) = -A1 k n u := by
  induction n with
  | zero => simp [A1]
  | succ n ih => simp [A1,ih,B_even,B1_odd,A_even]; ring
theorem A2_even (k : ℝ) (n : ℕ) (u : ℝ) : A2 k n (-u) = A2 k n u := by
  induction n with
  | zero => rfl
  | succ n ih => simp [A2,ih,B_even,B2_even,A1_odd,B1_odd,A_even]
theorem A1_nonneg {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (n : ℕ) : 0 ≤ A1 k n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact add_nonneg (mul_nonneg ih (B_pos k u).le) (mul_nonneg (A_pos k n u).le (B1_nonneg hk hu))
theorem A2_nonneg {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (n : ℕ) : 0 ≤ A2 k n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact add_nonneg (add_nonneg (mul_nonneg ih (B_pos k u).le)
      (mul_nonneg (mul_nonneg (by norm_num) (A1_nonneg hk hu n)) (B1_nonneg hk hu)))
      (mul_nonneg (A_pos k n u).le (B2_nonneg k u))

theorem A1_le {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (n : ℕ) : A1 k n u ≤ (n:ℝ)*k*A k n u := by
  induction n with
  | zero => simp [A1]
  | succ n ih =>
    rw [A1,A_succ]
    calc
      _ ≤ ((n:ℝ)*k*A k n u)*B k u + A k n u*(k*B k u) :=
        add_le_add (mul_le_mul_of_nonneg_right ih (B_pos k u).le) (mul_le_mul_of_nonneg_left (B1_le hk hu) (A_pos k n u).le)
      _ = _ := by push_cast; ring

theorem A2_le {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (n : ℕ) : A2 k n u ≤ ((n:ℝ)*k)^2*A k n u := by
  induction n with
  | zero => simp [A2]
  | succ n ih =>
    rw [A2,A_succ]
    have ha := A1_le hk hu n
    have hb := B1_le hk hu
    calc
      _ ≤ (((n:ℝ)*k)^2*A k n u)*B k u+2*((n:ℝ)*k*A k n u)*(k*B k u)+A k n u*(k^2*B k u) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ih (B_pos k u).le)
          (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb
            (B1_nonneg hk hu) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hk) (A_pos k n u).le)))) (mul_le_mul_of_nonneg_left (B2_le hk u) (A_pos k n u).le)
      _ = _ := by push_cast; ring

end M15.Normalized
