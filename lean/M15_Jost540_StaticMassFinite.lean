import M15_Jost540_StaticTrace

/-! Finiteness of the actual static mass measure for the order-two
Eulerian profile. A global analytic bound controls the slope deficit,
then an integration-by-parts estimate controls the weighted curvature. -/
noncomputable section
set_option maxHeartbeats 300000
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval
namespace M15.Jost522.Fredholm.Eulerian

theorem f1_ge_f_scaled (u : ℝ) (hu : 0 ≤ u) : f u/(4*s) ≤ f1 u := by
  let F₀ : ℝ → ℝ := F u
  let F₁ : ℝ → ℝ := F1 u
  have h0 : Continuous F₀ := by change Continuous (fun t : ℝ => 2 * Real.sinh (u*t/s)); fun_prop
  have h1 : Continuous F₁ := by change Continuous (fun t : ℝ => 2*(t/s)*Real.cosh (u*t/s)); fun_prop
  have hshift : (∫ t in (0:ℝ)..(1/2), F₀ (t+1/2)) = ∫ t in (1/2:ℝ)..1, F₀ t := by
    convert intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := (1/2:ℝ)) F₀ (1/2) using 1; norm_num
  have htail : (∫ t in (0:ℝ)..(1/2), F₀ t) ≤ ∫ t in (1/2:ℝ)..1, F₀ t := by
    rw [← hshift]
    apply intervalIntegral.integral_mono_on (by norm_num) (h0.intervalIntegrable _ _)
      ((h0.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    intro t ht
    unfold F₀ F
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sinh_strictMono.monotone
    apply (div_le_div_iff_of_pos_right s_pos).2
    exact mul_le_mul_of_nonneg_left (by change t ≤ t+1/2; linarith) hu
  have hF1tail : (1/(2*s))*(∫ t in (1/2:ℝ)..1, F₀ t) ≤ ∫ t in (1/2:ℝ)..1, F₁ t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num) ((continuous_const.mul h0).intervalIntegrable _ _)
      (h1.intervalIntegrable _ _)
    intro t ht
    unfold F₀ F₁ F F1
    have hsn : 0 ≤ Real.sinh (u*t/s) := Real.sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg hu (by linarith [ht.1])) s_pos.le)
    have hc := Real.cosh_pos (u*t/s)
    have hsc : Real.sinh (u*t/s) ≤ Real.cosh (u*t/s) := (Real.sinh_lt_cosh _).le
    have ht' : 1/(2*s) ≤ t/s := by
      have he : 1/(2*s) = (1/2)/s := by ring
      rw [he]; exact (div_le_div_iff_of_pos_right s_pos).2 ht.1
    calc
      _ = (2*(1/(2*s)))*Real.sinh (u*t/s) := by ring
      _ ≤ (2*(1/(2*s)))*Real.cosh (u*t/s) := mul_le_mul_of_nonneg_left hsc (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by norm_num)) hc.le
  have hnon : 0 ≤ ∫ t in (0:ℝ)..(1/2), F₁ t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    unfold F₁ F1
    exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg ht.1 s_pos.le)) (Real.cosh_pos _).le
  have hf : f u = (∫ t in (0:ℝ)..(1/2), F₀ t)+(∫ t in (1/2:ℝ)..1, F₀ t) :=
    (intervalIntegral.integral_add_adjacent_intervals (h0.intervalIntegrable _ _) (h0.intervalIntegrable _ _)).symm
  have hf1 : f1 u = (∫ t in (0:ℝ)..(1/2), F₁ t)+(∫ t in (1/2:ℝ)..1, F₁ t) :=
    (intervalIntegral.integral_add_adjacent_intervals (h1.intervalIntegrable _ _) (h1.intervalIntegrable _ _)).symm
  calc
    _ ≤ (2*(∫ t in (1/2:ℝ)..1, F₀ t))/(4*s) := by
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < 4*s)).2
      linarith
    _ = (1/(2*s))*(∫ t in (1/2:ℝ)..1, F₀ t) := by ring
    _ ≤ f1 u := by linarith

theorem profile_h_le_slope (u : ℝ) (hu : 0 ≤ u) : h u ≤ 1+2*s*hp u := by
  have hh := (div_le_iff₀ (by positivity : 0 < 4*s)).mp (f1_ge_f_scaled u hu)
  have hm := mul_le_mul_of_nonneg_left hh (f_nonneg hu)
  unfold h hp
  nlinarith

theorem profile_h_sq_bound (u : ℝ) (hu : 0 ≤ u) : h u^2 ≤ 16*D u^2 := by
  have hp0 : 0 ≤ hp u := mul_nonneg (mul_nonneg (by norm_num) (f_nonneg hu)) (f1_pos u).le
  have hs := pow_le_pow_left₀ (zero_le_one.trans (h_ge_one u)) (profile_h_le_slope u hu) 2
  rw [D_sq]
  calc
    _ ≤ (1+2*s*hp u)^2 := hs
    _ ≤ 16*(1+hp u^2) := by
      nlinarith [sq_nonneg (1-2*s*hp u),congrArg (fun t => t*hp u^2) s_sq]

theorem slope_deficit_bound (x : ℝ) (hx : 0 ≤ x) :
    1-p x ≤ 16*staticDensity x := by
  have hu : 0 ≤ U x := by rw [← U_zero]; exact U_strictMono.monotone hx
  have hp0 : 0 ≤ p x := by rw [← p_zero]; exact p_strictMono.monotone hx
  have hp1 := (abs_lt.mp (p_abs_lt_one x)).2.le
  have h1 : 1-p x ≤ 1-p x^2 := by nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  have he : 1-p x^2 = (D (U x)^2)⁻¹ := by
    unfold p
    have hd := D_sq (U x)
    field_simp [(D_pos (U x)).ne']
    linarith
  rw [he] at h1
  apply h1.trans
  unfold staticDensity r
  have hb := profile_h_sq_bound (U x) hu
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (h_ge_one _)) _)).2
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (pow_pos (D_pos _) _)).2 hb

theorem weighted_curvature_integrable : IntegrableOn (fun x => r x*q x) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (μ := volume) (l := atTop) (b := fun x : ℝ => x)
    (1+16*∫ y in Ici (0:ℝ), staticDensity y) 0
  · intro x
    exact ((r_cont.mul q_cont).intervalIntegrable 0 x).1
  · exact tendsto_id
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have he (y : ℝ) : HasDerivAt (fun x => r x*(p x-1))
        (r y*q y+p y*(p y-1)) y := by
      convert (r_deriv y).mul ((p_deriv y).sub_const 1) using 1
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => he y)
      (((r_cont.mul q_cont).add (p_cont.mul (p_cont.sub continuous_const))).intervalIntegrable 0 x)
    rw [intervalIntegral.integral_add ((r_cont.mul q_cont).intervalIntegrable _ _) ((p_cont.mul (p_cont.sub continuous_const)).intervalIntegrable _ _),r_zero,p_zero] at hi
    have hB : (∫ y in (0:ℝ)..x, p y*(1-p y)) ≤ ∫ y in (0:ℝ)..x, 16*staticDensity y := by
      apply intervalIntegral.integral_mono_on hx ((p_cont.mul (continuous_const.sub p_cont)).intervalIntegrable _ _)
        ((continuous_const.mul staticDensity_cont).intervalIntegrable _ _)
      intro y hy
      have hp := (abs_lt.mp (p_abs_lt_one y)).2.le
      have h0 := sub_nonneg.mpr hp
      exact (mul_le_of_le_one_left h0 hp).trans (slope_deficit_bound y hy.1)
    have hC : (∫ y in (0:ℝ)..x, 16*staticDensity y) ≤ 16*∫ y in Ici (0:ℝ), staticDensity y := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hx]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_mono_set (staticDensity_integrableOn 0 le_rfl) (ae_of_all _ staticDensity_nonneg)
        (ae_of_all _ fun y hy => hy.1.le)
    have hn : (∫ y in (0:ℝ)..x, p y*(p y-1)) = -(∫ y in (0:ℝ)..x, p y*(1-p y)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro y hy
      ring
    have hp := (abs_lt.mp (p_abs_lt_one x)).2.le
    have hneg := mul_nonpos_of_nonneg_of_nonpos (r_pos x).le (sub_nonpos.mpr hp)
    rw [hn] at hi
    simp_rw [Real.norm_of_nonneg (mul_nonneg (r_pos _).le (q_pos _).le)]
    linarith

theorem staticMass_integrable : IntegrableOn staticMassDensity (Ici 0) :=
  (weighted_curvature_integrable.const_mul 4).mono' staticMassDensity_cont.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (staticMassDensity_nonneg x)]; simpa only [mul_assoc] using staticMassDensity_bound x)

instance staticMass_finite : IsFiniteMeasure staticMassMeasure :=
  isFiniteMeasure_withDensity_ofReal (staticMass_integrable).2

end M15.Jost522.Fredholm.Eulerian
