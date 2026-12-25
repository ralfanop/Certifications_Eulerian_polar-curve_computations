import M15_Jost540_ConcreteNodeInequality

/-! A non-numerical strict bound for the node moment in (1312).
The proof uses the two levels h'=1/2 and h'=1 instead of the pointwise
radius comparison in the manuscript. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.Jost522.Fredholm.Eulerian

theorem hp_strict_mono : StrictMono hp :=
  strictMono_of_deriv_pos fun u => by rw [(hp_deriv u).deriv]; linarith [hpp_ge_one u]

theorem hp_level {k : ℝ} (hk : 0 ≤ k) : ∃ u ∈ Icc 0 k, hp u=k := by
  apply intermediate_value_Icc hk hp_cont.continuousOn
  exact ⟨by rw [hp_zero]; exact hk,hp_ge_coord k hk⟩

theorem D_upper_linear {u : ℝ} (hu : 0 ≤ u) : D u ≤ 1+hp u := by
  have h : 0 ≤ hp u := hu.trans (hp_ge_coord u hu)
  nlinarith [D_sq u,D_pos u]

theorem distance_upper_profile {u : ℝ} (hu : 0 ≤ u) :
    distance u ≤ u+h u-1 := by
  have hh := intervalIntegral.integral_mono_on (μ := volume) hu
    (D_cont.intervalIntegrable 0 u) ((continuous_const.add hp_cont).intervalIntegrable 0 u)
    (fun t ht => D_upper_linear ht.1)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hp_cont.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h_deriv t)
      (hp_cont.intervalIntegrable 0 u),h_zero] at hh
  unfold distance
  linarith

theorem profile_upper_tangent {u : ℝ} (hu : 0 ≤ u) : h u ≤ 1+u*hp u := by
  have hm := intervalIntegral.integral_mono_on (μ:=volume) hu
    (hp_cont.intervalIntegrable 0 u) (continuous_const.intervalIntegrable 0 u)
    (fun t ht => hp_strict_mono.monotone ht.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h_deriv t)
    (hp_cont.intervalIntegrable 0 u),h_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
  linarith

theorem distance_ratio_low {u : ℝ} (hu : 0 ≤ u) (hp0 : hp u ≤ 1/2) :
    distance u/h u ≤ 3/5 := by
  have hu1 : u ≤ 1/2 := (hp_ge_coord u hu).trans hp0
  have hh := profile_upper_tangent hu
  have hh1 : h u ≤ 5/4 := by
    have hm := mul_le_mul hu1 hp0 (hu.trans (hp_ge_coord u hu)) (by norm_num : (0:ℝ)≤1/2)
    linarith
  apply (div_le_iff₀ (zero_lt_one.trans_le (h_ge_one u))).mpr
  linarith [distance_upper_profile hu]

theorem distance_ratio_middle {u : ℝ} (hu : 0 ≤ u) (hp0 : hp u ≤ 1) :
    distance u/h u ≤ 1 := by
  apply (div_le_iff₀ (zero_lt_one.trans_le (h_ge_one u))).mpr
  linarith [distance_upper_profile hu,hp_ge_coord u hu]

theorem distance_ratio_global {u : ℝ} (hu : 0 ≤ u) :
    distance u/h u ≤ 3/2 := by
  apply (div_le_iff₀ (zero_lt_one.trans_le (h_ge_one u))).mpr
  have hh := h_ge_quadratic u hu
  have he := distance_upper_profile hu
  nlinarith [sq_nonneg (u-2)]

theorem radius_ratio_low (a x : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a)
    (ha : hp (U a)=1/2) : x/r x ≤ 3/5 := by
  have hu0 : 0 ≤ U x := by rw [← U_zero]; exact U_strictMono.monotone hx
  have h := distance_ratio_low hu0
    ((hp_strict_mono.monotone (U_strictMono.monotone hxa)).trans_eq ha)
  simpa [distance_U,r] using h

theorem radius_ratio_middle (b x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b)
    (hb : hp (U b)=1) : x/r x ≤ 1 := by
  have hu0 : 0 ≤ U x := by rw [← U_zero]; exact U_strictMono.monotone hx
  have h := distance_ratio_middle hu0
    ((hp_strict_mono.monotone (U_strictMono.monotone hxb)).trans_eq hb)
  simpa [distance_U,r] using h

theorem radius_ratio_global (x : ℝ) (hx : 0 ≤ x) : x/r x ≤ 3/2 := by
  have hu0 : 0 ≤ U x := by rw [← U_zero]; exact U_strictMono.monotone hx
  simpa [distance_U,r] using distance_ratio_global hu0

theorem momentum_level_low (a : ℝ) (ha : hp (U a)=1/2) : 2/5 ≤ p a := by
  have hd := D_sq (U a)
  rw [ha] at hd
  have hdp := D_pos (U a)
  have hb : D (U a) ≤ 5/4 := by nlinarith
  unfold p
  rw [ha]
  apply (le_div_iff₀ hdp).mpr
  linarith

theorem momentum_level_high (b : ℝ) (hb : hp (U b)=1) : 7/10 ≤ p b := by
  have hd := D_sq (U b)
  rw [hb] at hd
  have hdp := D_pos (U b)
  have hc : D (U b) ≤ 10/7 := by nlinarith
  unfold p
  rw [hb]
  apply (le_div_iff₀ hdp).mpr
  linarith

theorem q_interval_exact (a b : ℝ) : (∫ x in a..b, q x)=p b-p a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p_deriv x)
    (q_cont.intervalIntegrable a b)

theorem moment_interval_bound (a b c : ℝ) (hab : a ≤ b)
    (hc : ∀ x ∈ Icc a b, x/r x ≤ c) :
    (∫ x in a..b, x*v x) ≤ c*(p b-p a) := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab
    ((continuous_id.mul v_cont).intervalIntegrable a b)
    ((continuous_const.mul q_cont).intervalIntegrable a b) (fun x hx => by
      have he : x*v x = (x/r x)*q x := by simp [v,radialV]; ring
      change x*v x ≤ c*q x
      rw [he]
      exact mul_le_mul_of_nonneg_right (hc x hx) (q_pos x).le)
  rw [intervalIntegral.integral_const_mul,q_interval_exact] at h
  exact h

theorem nodeMoment_zero_bound :
    (∫ x in Ioi (0:ℝ), x*v x) ≤ 99/100 := by
  obtain ⟨u,hu,hul⟩ := hp_level (k:=1/2) (by norm_num)
  obtain ⟨w,hw,hwl⟩ := hp_level (k:=1) (by norm_num)
  let a := distance u
  let b := distance w
  have hua : hp (U a)=1/2 := by simpa [a,U_distance] using hul
  have hwb : hp (U b)=1 := by simpa [b,U_distance] using hwl
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [← distance_zero]
    exact distance_strictMono.monotone hu.1
  have hab : a ≤ b := by
    apply distance_strictMono.monotone
    apply hp_strict_mono.le_iff_le.mp
    rw [hul,hwl]; norm_num
  have hpa := momentum_level_low a hua
  have hpb := momentum_level_high b hwb
  have hi : IntegrableOn (fun x => x*v x) (Ioi (0:ℝ)) := by
    simpa using nodeMoment_integrable 0 le_rfl
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop b] with z hz
  have h1 := moment_interval_bound 0 a (3/5) ha
    (fun x hx => radius_ratio_low a x hx.1 hx.2 hua)
  have h2 := moment_interval_bound a b 1 hab
    (fun x hx => radius_ratio_middle b x (ha.trans hx.1) hx.2 hwb)
  have h3 := moment_interval_bound b z (3/2) hz
    (fun x hx => radius_ratio_global x (ha.trans (hab.trans hx.1)))
  have he1 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((continuous_id.mul v_cont).intervalIntegrable 0 a)
    ((continuous_id.mul v_cont).intervalIntegrable a b)
  have he2 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((continuous_id.mul v_cont).intervalIntegrable 0 b)
    ((continuous_id.mul v_cont).intervalIntegrable b z)
  rw [p_zero,sub_zero] at h1
  simp only [id_eq] at he1 he2
  have hpz := (abs_lt.mp (p_abs_lt_one z)).2
  change (∫ x in (0:ℝ)..z, x*v x) ≤ 99/100
  linarith

theorem nodeMoment_strict (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in Ioi a, (x-a)*v x) < 1 := by
  have hi := nodeMoment_integrable a ha
  have h0 : IntegrableOn (fun x => x*v x) (Ioi (0:ℝ)) := by
    simpa using nodeMoment_integrable 0 le_rfl
  have hsub : Ioi a ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi ha
  have h1 : (∫ x in Ioi a, (x-a)*v x) ≤ ∫ x in Ioi a, x*v x :=
    integral_mono_ae hi (h0.mono_set hsub) (ae_of_all _ fun x =>
      mul_le_mul_of_nonneg_right (sub_le_self _ ha) (v_pos x).le)
  have h2 : (∫ x in Ioi a, x*v x) ≤ ∫ x in Ioi (0:ℝ), x*v x := by
    apply setIntegral_mono_set h0 _ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hx.le (v_pos x).le
  exact (h1.trans (h2.trans nodeMoment_zero_bound)).trans_lt (by norm_num)

end M15.Jost522.Fredholm.Eulerian
