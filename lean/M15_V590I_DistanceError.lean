import M15_V574H_RectangularContour

/-! Uniform control of the difference between the exact proper-distance
Jacobian and the derivative of the entire Eulerian radius. -/
noncomputable section
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry

theorem T_re_pos {k : ℝ} {n : ℕ} {z : ℂ} (hz : z ∈ outer k n) :
    0 < (T k n z).re := by
  have h1 : 1 < ‖H1 k n z‖ := hz
  have h : ‖(H1 k n z)⁻¹ ^ 2‖ < 1 := by
    rw [norm_pow,norm_inv]
    have hh : ‖H1 k n z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    nlinarith [inv_nonneg.mpr (norm_nonneg (H1 k n z))]
  unfold T
  rw [Complex.add_re,Complex.one_re]
  linarith [Complex.abs_re_le_norm ((H1 k n z)⁻¹ ^ 2),neg_abs_le ((H1 k n z)⁻¹ ^ 2).re]

theorem half_power_positive_real {w : ℂ} (hw : 0 < w.re) :
    0 < (w^(1/2:ℂ)).re := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have ha : |w.arg| < Real.pi/2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [Complex.cpow_def_of_ne_zero hw0,Complex.exp_re]
  have hi : (Complex.log w * (1/2:ℂ)).im = w.arg/2 := by
    simp [Complex.mul_im,Complex.log_im,Complex.div_re,Complex.div_im]
    ring
  rw [hi]
  have ha' := abs_lt.mp ha
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_,?_⟩)
  all_goals linarith [Real.pi_pos,ha'.1,ha'.2]

theorem T_half_sq {k : ℝ} {n : ℕ} {z : ℂ} (_hz : z ∈ outer k n) :
    (T k n z ^ (1/2:ℂ))^2 = T k n z := by
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem T_half_plus_one_lower {k : ℝ} {n : ℕ} {z : ℂ} (hz : z ∈ outer k n) :
    1 ≤ ‖T k n z ^ (1/2:ℂ)+1‖ := by
  have hp := half_power_positive_real (T_re_pos hz)
  have he := Complex.abs_re_le_norm (T k n z ^ (1/2:ℂ)+1)
  rw [Complex.add_re,Complex.one_re,abs_of_pos (by linarith)] at he
  linarith

theorem Jplus_correction_identity {k : ℝ} {n : ℕ} {z : ℂ} (hz : z ∈ outer k n) :
    (Jplus k n z - H1 k n z)*(T k n z^(1/2:ℂ)+1) = (H1 k n z)⁻¹ := by
  unfold Jplus
  rw [show (H1 k n z * T k n z ^ (1/2:ℂ) - H1 k n z) *
      (T k n z ^ (1/2:ℂ)+1) = H1 k n z*((T k n z ^ (1/2:ℂ))^2-1) by ring]
  rw [T_half_sq hz,T]
  ring_nf
  field_simp [outer_H1_ne hz]
  ring

theorem Jplus_correction_bound {k : ℝ} {n : ℕ} {z : ℂ} (hz : z ∈ outer k n) :
    ‖Jplus k n z - H1 k n z‖ ≤ ‖H1 k n z‖⁻¹ := by
  have h := congrArg norm (Jplus_correction_identity hz)
  rw [norm_mul,norm_inv] at h
  have h' := mul_le_mul_of_nonneg_left (T_half_plus_one_lower hz)
    (norm_nonneg (Jplus k n z-H1 k n z))
  linarith

theorem strip_Jplus_correction {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z : ℂ, R ≤ z.re → |z.im| ≤ B →
      z ∈ regular k n ∧ z ∈ outer k n ∧
      ‖Jplus k n z-H1 k n z‖ ≤ C/z.re^2 := by
  obtain ⟨R,hR,hs⟩ := strip_regular_right_estimates hk hn B
  let A := (n:ℝ)*k
  have hA : 0 < A := mul_pos (by exact_mod_cast hn) hk
  refine ⟨R,2/A,hR,by positivity,fun z hz hb => ?_⟩
  obtain ⟨hr,h1,hF,h4,hs1,hL,_⟩ := hs z hz hb
  have ho : z ∈ outer k n := lt_of_lt_of_le (by norm_num) h1
  have hzin : z.re ≤ ‖F k n z‖ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hF)
  have hz0 : z ≠ 0 := by intro h; simp [h] at h4; linarith
  have hs0 : Complex.sinh ((k:ℂ)*z) ≠ 0 := by intro h; simp [h] at hs1; linarith
  have hb1 : A/2*z.re^2 ≤ ‖H1 k n z‖ := by
    rw [H1_eq_log hk.ne' n hz0 hs0,norm_mul,norm_pow]
    calc
      _ ≤ (A/2)*‖F k n z‖^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) hzin _) (by positivity)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL (sq_nonneg _)
  refine ⟨hr,ho,(Jplus_correction_bound ho).trans ?_⟩
  have hv : 0 < A/2*z.re^2 := by positivity
  calc
    _ ≤ (A/2*z.re^2)⁻¹ := (inv_le_inv₀ (by linarith : 0 < ‖H1 k n z‖) hv).mpr hb1
    _ = (2/A)/z.re^2 := by field_simp [hA.ne',show z.re ≠ 0 by linarith]

theorem H_shift_increment (k : ℝ) (n : ℕ) (x y : ℝ) :
    H k n (shifted y x)-H k n x =
      I*(∫ t : ℝ in (0:ℝ)..y, H1 k n (shifted t x)) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => H k n (shifted t x))
      (I*H1 k n (shifted t x)) t := by
    have hh : HasDerivAt (fun t : ℝ => shifted t x) I t := by
      unfold shifted
      simpa [one_mul] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const I).const_add (x:ℂ)
    convert (H_entire k n (shifted t x)).hasDerivAt.scomp t hh using 1
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp [shifted]
  · exact (continuous_const.mul ((H1_entire k n).continuous.comp (by unfold shifted; fun_prop))).intervalIntegrable _ _

theorem shifted_distance_error {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x y : ℝ, R ≤ x → |y| ≤ B →
      ‖continuedDistance k hk.le n x y - (H k n (shifted y x) +
        (((scaledGenerator k hk.le n).distance x:ℂ)-H k n x))‖ ≤ |y| * (C/x^2) := by
  obtain ⟨R,C,hR,hC,h⟩ := strip_Jplus_correction hk hn B
  refine ⟨R,C,hR,hC,fun x y hx hy => ?_⟩
  have hb (t : ℝ) (ht : t ∈ [[(0:ℝ),y]]) : |t| ≤ B := by
    rw [Set.uIcc,Set.mem_Icc] at ht
    rw [abs_le] at hy ⊢
    constructor
    · exact (le_min (by linarith [hy.1,hy.2]) hy.1).trans ht.1
    · exact ht.2.trans (max_le (by linarith [hy.1,hy.2]) hy.2)
  have hJ : ContinuousOn (fun t : ℝ => Jplus k n (shifted t x)) [[(0:ℝ),y]] := by
    intro t ht
    have ho := (h (shifted t x) (by simpa [shifted_re] using hx)
      (by simpa [shifted_im] using hb t ht)).2.1
    have hh : ContinuousAt (fun v : ℝ => shifted v x) t := by unfold shifted; fun_prop
    have hj : ContinuousAt (fun v : ℝ => Jplus k n (shifted v x)) t := (Jplus_analytic k n ho).continuousAt.comp (f:=fun v : ℝ => shifted v x) hh
    exact hj.continuousWithinAt
  have hH : Continuous (fun t : ℝ => H1 k n (shifted t x)) :=
    (H1_entire k n).continuous.comp (by unfold shifted; fun_prop)
  have he : continuedDistance k hk.le n x y - (H k n (shifted y x) +
      (((scaledGenerator k hk.le n).distance x:ℂ)-H k n x)) =
       I*(∫ t : ℝ in (0:ℝ)..y, Jplus k n (shifted t x)-H1 k n (shifted t x)) := by
    rw [intervalIntegral.integral_sub (hJ.intervalIntegrable) (hH.intervalIntegrable _ _)]
    have hh := H_shift_increment k n x y
    unfold continuedDistance
    linear_combination -hh
  rw [he,norm_mul,Complex.norm_I,one_mul]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=y)
      (f:=fun t : ℝ => Jplus k n (shifted t x)-H1 k n (shifted t x)) (C:=C/x^2) (by
    intro t ht
    have ht' : t ∈ [[(0:ℝ),y]] := uIoc_subset_uIcc ht
    simpa [shifted_re,shifted_im] using (h (shifted t x) (by simpa [shifted_re] using hx)
      (by simpa [shifted_im] using hb t ht')).2.2)
  simpa [sub_zero,mul_comm] using hnorm

end M15.Normalized.ComplexGeometry
