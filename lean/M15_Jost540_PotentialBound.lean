import M15_Jost540_FullLineThreshold

/-! Global bounds on the actual normalized order-two potential.
Derived from its integral profile rather than an assumed boundedness hypothesis. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Interval
namespace M15.Jost522.Fredholm.Eulerian

theorem cosh_le_sinh_add_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x ≤ Real.sinh x + 1 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  linarith

theorem f2_le_half_f_nonneg {u : ℝ} (hu : 0 ≤ u) : f2 u ≤ f u / 2 := by
  unfold f2 f
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (F2_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact ((F_cont.comp (continuous_const.prodMk continuous_id)).div_const 2).intervalIntegrable _ _
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have hs : (t/s)^2 ≤ 1/2 := by
    rw [div_pow,s_sq]
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hz : 0 ≤ Real.sinh (u*t/s) :=
    Real.sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg hu ht0) s_pos.le)
  unfold F2 F
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hz]

theorem f1_le_scaled_f_add_one_nonneg {u : ℝ} (hu : 0 ≤ u) :
    f1 u ≤ (f u+1)/s := by
  have hpt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      F1 u t ≤ F u t / s + 2*(t/s) := by
    have harg : 0 ≤ u*t/s := div_nonneg (mul_nonneg hu ht.1) s_pos.le
    have hc := cosh_le_sinh_add_one_of_nonneg harg
    have hz := Real.sinh_nonneg_iff.mpr harg
    have ht' : 0 ≤ t/s := div_nonneg ht.1 s_pos.le
    have ht'' : t/s ≤ 1/s := div_le_div_of_nonneg_right ht.2 s_pos.le
    unfold F1 F
    calc
      2*(t/s)*Real.cosh (u*t/s) ≤ 2*(t/s)*(Real.sinh (u*t/s)+1) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 2*(t/s)*Real.sinh (u*t/s)+2*(t/s) := by ring
      _ ≤ 2*(1/s)*Real.sinh (u*t/s)+2*(t/s) :=
        add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht'' (by norm_num)) hz) _
      _ = _ := by ring
  have hI : (∫ t in (0:ℝ)..1, F1 u t) ≤
       ∫ t in (0:ℝ)..1, F u t / s + 2*(t/s) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (F1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (((F_cont.comp (continuous_const.prodMk continuous_id)).div_const s).add
        (by fun_prop : Continuous (fun t : ℝ => 2*(t/s)))).intervalIntegrable _ _
    · exact hpt
  have hA : (∫ t in (0:ℝ)..1, 2*(t/s)) = 1/s := by
    have hd (t : ℝ) : HasDerivAt (fun t => t^2/s) (2*(t/s)) t := by
      convert ((hasDerivAt_id t).pow 2).div_const s using 1
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
    · norm_num
    · exact (by fun_prop : Continuous (fun t : ℝ => 2*(t/s))).intervalIntegrable _ _
  have hcont : Continuous (fun t : ℝ => F u t / s) :=
    (F_cont.comp (continuous_const.prodMk continuous_id)).div_const s
  have hcont' : Continuous (fun t : ℝ => 2*(t/s)) := by fun_prop
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable 0 1)
    (hcont'.intervalIntegrable 0 1), intervalIntegral.integral_div,hA] at hI
  unfold f1 f
  rw [add_div]
  exact hI

theorem hpp_le_two_D_sq_nonneg {u : ℝ} (hu : 0 ≤ u) :
    hpp u ≤ 2*(1+hp u^2) := by
  have hf := f_nonneg hu
  have hf1 := f1_bound u
  have hupper := f1_le_scaled_f_add_one_nonneg hu
  have h2 := f2_le_half_f_nonneg hu
  have hsq := pow_le_pow_left₀ (f1_pos u).le hupper 2
  rw [div_pow,s_sq] at hsq
  have hlow := pow_le_pow_left₀ (one_div_nonneg.mpr s_pos.le) hf1 2
  rw [div_pow,s_sq] at hlow
  have hpbound : 2*(f u)^2 ≤ (hp u)^2 := by
    unfold hp
    nlinarith [mul_nonneg (show 0 ≤ (f1 u)^2-1/2 by linarith) (sq_nonneg (f u))]
  unfold hpp
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hf, sq_nonneg (f u-1)]

theorem hpp_le_two_D_sq (u : ℝ) : hpp u ≤ 2*D u^2 := by
  rw [D_sq]
  rcases le_total 0 u with hu|hu
  · exact hpp_le_two_D_sq_nonneg hu
  · have hh := hpp_le_two_D_sq_nonneg (neg_nonneg.mpr hu)
    rwa [hpp_even,hp_odd,neg_sq] at hh

theorem q_le_two_div_D_sq (x : ℝ) : q x ≤ 2/D (U x)^2 := by
  unfold q
  apply (div_le_div_iff₀ (pow_pos (D_pos _) _) (pow_pos (D_pos _) _)).mpr
  have hh := hpp_le_two_D_sq (U x)
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (D (U x)))]

theorem q_le_two (x : ℝ) : q x ≤ 2 :=
  (q_le_two_div_D_sq x).trans ((div_le_iff₀ (pow_pos (D_pos _) _)).mpr (by
    nlinarith [D_ge_one (U x),sq_nonneg (D (U x)-1)]))

theorem v_le_two (x : ℝ) : v x ≤ 2 := by
  unfold v radialV
  exact (div_le_iff₀ (r_pos x)).mpr (by linarith [q_le_two x,r_ge_one x])

theorem W_le_eight (x : ℝ) : W x ≤ 8 := by linarith [W_le x,v_le_two x]

theorem potential_uniform_bound (c : ℝ) (x : ℝ) :
    |v x-c*W x| ≤ 2+8*|c| := by
  calc
    |v x-c*W x| ≤ |v x|+|c*W x| := abs_sub _ _
    _ = v x + |c| * W x := by rw [abs_mul,abs_of_pos (v_pos x),abs_of_pos (W_pos x)]
    _ ≤ 2+|c| * 8 := add_le_add (v_le_two x)
      (mul_le_mul_of_nonneg_left (W_le_eight x) (abs_nonneg _))
    _ = _ := by ring

end M15.Jost522.Fredholm.Eulerian
