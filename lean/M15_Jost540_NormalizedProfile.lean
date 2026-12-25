import M15_Jost540_NormalizedMoment

/-! Exact normalized Eulerian generator for every natural order, with
derivative identities, global convexity and global relative curvature. -/
noncomputable section
open Set Filter
open scoped Topology
namespace M15.Normalized

def f (k : ℝ) (n : ℕ) (u : ℝ) := u*A k n u
def f1 (k : ℝ) (n : ℕ) (u : ℝ) := A k n u+u*A1 k n u
def f2 (k : ℝ) (n : ℕ) (u : ℝ) := 2*A1 k n u+u*A2 k n u
def h (k : ℝ) (n : ℕ) (u : ℝ) := 1+(f k n u)^2/2
def hp (k : ℝ) (n : ℕ) (u : ℝ) := f k n u*f1 k n u
def hpp (k : ℝ) (n : ℕ) (u : ℝ) := (f1 k n u)^2+f k n u*f2 k n u

theorem f_deriv (k : ℝ) (n : ℕ) (u : ℝ) : HasDerivAt (f k n) (f1 k n u) u := by
  simpa [f,f1] using (hasDerivAt_id u).mul (A_deriv k n u)

theorem f1_deriv (k : ℝ) (n : ℕ) (u : ℝ) : HasDerivAt (f1 k n) (f2 k n u) u := by
  convert (A_deriv k n u).add ((hasDerivAt_id u).mul (A1_deriv k n u)) using 1
  simp [f2]
  ring

theorem h_deriv (k : ℝ) (n : ℕ) (u : ℝ) : HasDerivAt (h k n) (hp k n u) u := by
  convert (((f_deriv k n u).pow 2).div_const 2).const_add 1 using 1
  simp [hp]
  ring

theorem hp_deriv (k : ℝ) (n : ℕ) (u : ℝ) : HasDerivAt (hp k n) (hpp k n u) u := by
  convert (f_deriv k n u).mul (f1_deriv k n u) using 1
  simp [hpp,pow_two]

theorem f_cont (k : ℝ) (n : ℕ) : Continuous (f k n) := continuous_id.mul (A_cont k n)
theorem f1_cont (k : ℝ) (n : ℕ) : Continuous (f1 k n) := (A_cont k n).add (continuous_id.mul (A1_cont k n))
theorem f2_cont (k : ℝ) (n : ℕ) : Continuous (f2 k n) :=
  (continuous_const.mul (A1_cont k n)).add (continuous_id.mul (A2_cont k n))
theorem h_cont (k : ℝ) (n : ℕ) : Continuous (h k n) := continuous_const.add ((f_cont k n).pow 2 |>.div_const 2)
theorem hp_cont (k : ℝ) (n : ℕ) : Continuous (hp k n) := (f_cont k n).mul (f1_cont k n)
theorem hpp_cont (k : ℝ) (n : ℕ) : Continuous (hpp k n) :=
  ((f1_cont k n).pow 2).add ((f_cont k n).mul (f2_cont k n))

theorem f_odd (k : ℝ) (n : ℕ) (u : ℝ) : f k n (-u) = -f k n u := by simp [f,A_even]
theorem f1_even (k : ℝ) (n : ℕ) (u : ℝ) : f1 k n (-u) = f1 k n u := by simp [f1,A_even,A1_odd]
theorem f2_odd (k : ℝ) (n : ℕ) (u : ℝ) : f2 k n (-u) = -f2 k n u := by simp [f2,A1_odd,A2_even]; ring
theorem h_even (k : ℝ) (n : ℕ) (u : ℝ) : h k n (-u) = h k n u := by simp [h,f_odd]
theorem hp_odd (k : ℝ) (n : ℕ) (u : ℝ) : hp k n (-u) = -hp k n u := by simp [hp,f_odd,f1_even]
theorem hpp_even (k : ℝ) (n : ℕ) (u : ℝ) : hpp k n (-u) = hpp k n u := by simp [hpp,f_odd,f1_even,f2_odd]

theorem f_zero (k : ℝ) (n : ℕ) : f k n 0 = 0 := by simp [f]
theorem f1_zero (k : ℝ) (n : ℕ) : f1 k n 0 = 1 := by simp [f1,A_zero]
theorem h_zero (k : ℝ) (n : ℕ) : h k n 0 = 1 := by simp [h,f_zero]
theorem hp_zero (k : ℝ) (n : ℕ) : hp k n 0 = 0 := by simp [hp,f_zero]
theorem hpp_zero (k : ℝ) (n : ℕ) : hpp k n 0 = 1 := by simp [hpp,f_zero,f1_zero]

theorem f_ge_self {k u : ℝ} (hu : 0 ≤ u) (n : ℕ) : u ≤ f k n u := by
  exact le_mul_of_one_le_right hu (A_ge_one k n u)
theorem f_nonneg {k u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ f k n u := hu.trans (f_ge_self hu n)
theorem f_pos {k u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < f k n u := hu.trans_le (f_ge_self hu.le n)
theorem f1_ge_one {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (u : ℝ) : 1 ≤ f1 k n u := by
  have hh (z : ℝ) (hz : 0 ≤ z) : 1 ≤ f1 k n z :=
    (A_ge_one k n z).trans (le_add_of_nonneg_right (mul_nonneg hz (A1_nonneg hk hz n)))
  rcases le_total 0 u with hu|hu
  · exact hh u hu
  · simpa only [f1_even] using hh (-u) (neg_nonneg.mpr hu)
theorem f1_pos {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (u : ℝ) : 0 < f1 k n u := zero_lt_one.trans_le (f1_ge_one hk n u)
theorem f2_nonneg {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (n : ℕ) : 0 ≤ f2 k n u :=
  add_nonneg (mul_nonneg (by norm_num) (A1_nonneg hk hu n)) (mul_nonneg hu (A2_nonneg hk hu n))
theorem f_f2_nonneg {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (u : ℝ) : 0 ≤ f k n u*f2 k n u := by
  rcases le_total 0 u with hu|hu
  · exact mul_nonneg (f_nonneg hu n) (f2_nonneg hk hu n)
  · simpa only [f_odd,f2_odd,neg_mul_neg] using mul_nonneg
      (f_nonneg (k:=k) (neg_nonneg.mpr hu) n) (f2_nonneg hk (neg_nonneg.mpr hu) n)
theorem h_ge_one (k : ℝ) (n : ℕ) (u : ℝ) : 1 ≤ h k n u := by unfold h; linarith [sq_nonneg (f k n u)]
theorem h_pos (k : ℝ) (n : ℕ) (u : ℝ) : 0 < h k n u := zero_lt_one.trans_le (h_ge_one k n u)
theorem hpp_ge_one {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (u : ℝ) : 1 ≤ hpp k n u := by
  unfold hpp
  have hh' : 1 ≤ (f1 k n u)^2 := by nlinarith [f1_ge_one hk n u,sq_nonneg (f1 k n u-1)]
  linarith [f_f2_nonneg hk n u,hh']
theorem hp_pos {k u : ℝ} (hk : 0 ≤ k) (hu : 0 < u) (n : ℕ) : 0 < hp k n u :=
  mul_pos (f_pos hu n) (f1_pos hk n u)

theorem curvature_lower {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (u : ℝ) :
    1 ≤ 2*h k n u*hpp k n u - (1+(hp k n u)^2) := by
  have hh' : 1 ≤ (f1 k n u)^2 := by nlinarith [f1_ge_one hk n u,sq_nonneg (f1 k n u-1)]
  have hz := mul_nonneg (h_pos k n u).le (f_f2_nonneg hk n u)
  unfold h at hz ⊢
  unfold hp hpp
  nlinarith [hh']

theorem h_ge_quadratic {k : ℝ} (n : ℕ) (u : ℝ) : 1+u^2/2 ≤ h k n u := by
  have hh : 1 ≤ (A k n u)^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (A_ge_one k n u) 2
  unfold h f
  nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh)]

theorem abs_le_h (k : ℝ) (n : ℕ) (u : ℝ) : |u| ≤ h k n u := by
  have hh := h_ge_quadratic (k:=k) n u
  nlinarith [sq_abs u,sq_nonneg (|u|-1)]

theorem f1_far_bound {k u : ℝ} (hk : 0 ≤ k) (hu : 1 ≤ u) (n : ℕ) :
    f1 k n u ≤ (1+(n:ℝ)*k)*f k n u := by
  have h0 : 0 ≤ u := by linarith
  have hh : A k n u ≤ f k n u := by
    exact le_mul_of_one_le_left (A_pos k n u).le hu
  unfold f1
  have hm := mul_le_mul_of_nonneg_left (A1_le hk h0 n) h0
  unfold f at hh ⊢
  nlinarith

theorem f2_far_bound {k u : ℝ} (hk : 0 ≤ k) (hu : 1 ≤ u) (n : ℕ) :
    f2 k n u ≤ (2*(n:ℝ)*k+((n:ℝ)*k)^2)*f k n u := by
  have h0 : 0 ≤ u := by linarith
  have hh : A k n u ≤ f k n u := le_mul_of_one_le_left (A_pos k n u).le hu
  unfold f2
  have hA := A1_le hk h0 n
  have hB := mul_le_mul_of_nonneg_left (A2_le hk h0 n) h0
  have hC := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(n:ℝ)*k by positivity)
  unfold f at * 
  linarith [show 2*A1 k n u ≤ 2*((n:ℝ)*k*A k n u) by linarith,
    show u*(((n:ℝ)*k)^2*A k n u) = ((n:ℝ)*k)^2*(u*A k n u) by ring,
    show (2*(n:ℝ)*k+((n:ℝ)*k)^2)*(u*A k n u) =
      (2*(n:ℝ)*k)*(u*A k n u)+((n:ℝ)*k)^2*(u*A k n u) by ring]

theorem hpp_far_bound {k u : ℝ} (hk : 0 ≤ k) (hu : 1 ≤ u) (n : ℕ) :
    hpp k n u ≤ 2*((1+(n:ℝ)*k)^2+(2*(n:ℝ)*k+((n:ℝ)*k)^2))*h k n u := by
  have h0 : 0 ≤ u := by linarith
  have h1 := pow_le_pow_left₀ (f1_pos hk n u).le (f1_far_bound hk hu n) 2
  have h2 := mul_le_mul_of_nonneg_left (f2_far_bound hk hu n) (f_nonneg (k:=k) h0 n)
  have hc : 0 ≤ (1+(n:ℝ)*k)^2+(2*(n:ℝ)*k+((n:ℝ)*k)^2) := by positivity
  unfold h hpp
  rw [mul_pow] at h1
  linarith [show
    f k n u*((2*(n:ℝ)*k+((n:ℝ)*k)^2)*f k n u) =
    (2*(n:ℝ)*k+((n:ℝ)*k)^2)*(f k n u)^2 by ring]

theorem hpp_relative_bound {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, hpp k n u ≤ C*h k n u := by
  obtain ⟨b,hb⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).bddAbove_image (hpp_cont k n).continuousOn
  let a := 2*((1+(n:ℝ)*k)^2+(2*(n:ℝ)*k+((n:ℝ)*k)^2))
  let C := max 1 (max a b)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hC,fun u => ?_⟩
  by_cases hu : u ∈ Icc (-1:ℝ) 1
  · have hh := hb (show hpp k n u ∈ hpp k n '' Icc (-1:ℝ) 1 from ⟨u,hu,rfl⟩)
    exact hh.trans ((le_max_right a b).trans ((le_max_right 1 (max a b)).trans
      (le_mul_of_one_le_right hC.le (h_ge_one k n u))))
  · have ha : a ≤ C := (le_max_left a b).trans (le_max_right 1 (max a b))
    have hh : 1 ≤ u ∨ 1 ≤ -u := by
      by_contra! hh
      exact hu ⟨by linarith [hh.2],hh.1.le⟩
    rcases hh with hh|hh
    · exact (hpp_far_bound hk hh n).trans (mul_le_mul_of_nonneg_right ha (h_pos k n u).le)
    · have hp := hpp_far_bound hk hh n
      rw [hpp_even,h_even] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right ha (h_pos k n u).le)

def scale (n : ℕ) : ℝ := 1/(2*Real.sqrt (n:ℝ))
theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity
theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  have : 0 < (n:ℝ) := by exact_mod_cast hn
  positivity

theorem normalized_formula (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : u ≠ 0) :
    h (scale n) n u = 1+u^2/2*(Real.sinh (u/(2*Real.sqrt (n:ℝ)))/(u/(2*Real.sqrt (n:ℝ))))^(2*n) := by
  have he : scale n*u = u/(2*Real.sqrt (n:ℝ)) := by unfold scale; ring
  have hnz := mul_ne_zero (scale_pos hn).ne' hu
  unfold h f A
  rw [B_formula _ _ hnz,he]
  rw [pow_mul']
  ring

end M15.Normalized
