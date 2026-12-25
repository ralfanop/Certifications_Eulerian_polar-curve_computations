import M15_Jost540_StaticSharpBound

/-! The exact trace mass is at most eight. Uses the monotone radial slope
and a tangent-line majorant, with no interval arithmetic assumptions. -/
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Topology
open scoped Interval ENNReal
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm

theorem r_tangent_bound (x y : ℝ) (hxy : x ≤ y) :
    r x+p x*(y-x) ≤ r y := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => r_deriv t)
    (p_cont.intervalIntegrable x y)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hxy
    (continuous_const.intervalIntegrable x y) (p_cont.intervalIntegrable x y)
    (fun t ht => p_strictMono.monotone ht.1)
  rw [he] at hm
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hm
  linarith

theorem staticJ_tangent_bound (x : ℝ) (hx : 0 < x) :
    staticJ x ≤ (r x*p x)⁻¹ := by
  let c := p x
  let a := r x
  have hc : 0 < c := (p_range x hx).1
  have ha : 0 < a := r_pos x
  let F := fun y : ℝ => -(c*(a+c*(y-x)))⁻¹
  let G := fun y : ℝ => ((a+c*(y-x))^2)⁻¹
  have hpos (y : ℝ) (hy : x ≤ y) : 0 < a+c*(y-x) :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hc.le (sub_nonneg.mpr hy))
  have hd (y : ℝ) (hy : x ≤ y) : HasDerivAt F (G y) y := by
    have h := ((((hasDerivAt_id y).sub_const x).const_mul c).const_add a).const_mul c
    have hne : c*(a+c*(y-x)) ≠ 0 := mul_ne_zero hc.ne' (hpos y hy).ne'
    convert (h.inv hne).neg using 1
    dsimp [G]
    field_simp [hc.ne',(hpos y hy).ne']
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun y : ℝ => a+c*(y-x)) atTop atTop := by
      have ht0 : Tendsto (fun y : ℝ => y-x) atTop atTop := by
        simpa [sub_eq_add_neg,add_comm] using (tendsto_atTop_add_const_left _ (-x) tendsto_id)
      exact tendsto_atTop_add_const_left _ a ((tendsto_const_mul_atTop_of_pos hc).2 ht0)
    have ht2 : Tendsto (fun y : ℝ => c*(a+c*(y-x))) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hc).2 ht1
    simpa only [F,neg_zero] using (tendsto_inv_atTop_zero.comp ht2).neg
  have hi : IntegrableOn G (Ici x) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' (fun y hy => hd y hy)
      (fun y _ => inv_nonneg.mpr (sq_nonneg _)) ht
  have he : (∫ y in Ici x, G y) = (r x*p x)⁻¹ := by
    rw [integral_Ici_eq_integral_Ioi]
    have h := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun y hy => hd y hy) (fun y _ => inv_nonneg.mpr (sq_nonneg _)) ht
    simpa [F,c,a,mul_comm] using h
  rw [staticJ_integral x hx.le,← he]
  apply integral_mono_ae (staticDensity_integrableOn x hx.le) hi
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  unfold staticDensity G
  exact (inv_le_inv₀ (pow_pos (r_pos y) 2) (pow_pos (hpos y hy) 2)).2
    (pow_le_pow_left₀ (hpos y hy).le (r_tangent_bound x y hy) 2)

theorem staticJ_sub_interval (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    staticJ x-staticJ y = ∫ z in x..y, staticDensity z := by
  have hi (z : ℝ) (hz : 0 ≤ z) : IntegrableOn staticDensity (Ioi z) :=
    (staticDensity_integrableOn z hz).mono_set Ioi_subset_Ici_self
  have ht (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun b : ℝ => ∫ t in z..b, staticDensity t) atTop (𝓝 (staticJ z)) := by
    rw [staticJ_integral z hz,integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi z (hi z hz) tendsto_id
  have hlim := (ht x hx).sub (ht y (hx.trans hy))
  have he : (fun b : ℝ => (∫ t in x..b, staticDensity t)-(∫ t in y..b, staticDensity t)) =
      fun _ : ℝ => ∫ t in x..y, staticDensity t := by
    funext b
    have h := intervalIntegral.integral_add_adjacent_intervals
      (staticDensity_cont.intervalIntegrable (μ := volume) x y) (staticDensity_cont.intervalIntegrable y b)
    linarith
  change Tendsto (fun b : ℝ => (∫ t in x..b, staticDensity t)-(∫ t in y..b, staticDensity t))
    atTop (𝓝 (staticJ x-staticJ y)) at hlim
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem staticJ_radius_antitone : AntitoneOn (fun x => r x*staticJ x) (Ici 0) := by
  intro x hx y hy hxy
  by_cases he : x = y
  · simp [he]
  have hypos : 0 < y := lt_of_le_of_lt hx (lt_of_le_of_ne hxy he)
  have hp := (p_range y hypos).1
  have hJ := staticJ_tangent_bound y hypos
  have hΔ : 0 ≤ r y-r x := by
    have h := r_tangent_bound x y hxy
    have hp0 : 0 ≤ p x := by rw [← p_zero]; exact p_strictMono.monotone hx
    linarith [mul_nonneg hp0 (sub_nonneg.mpr hxy)]
  have hi : (r x)⁻¹-(r y)⁻¹ ≤ p y*(staticJ x-staticJ y) := by
    have hf (z : ℝ) : HasDerivAt (fun z => -(r z)⁻¹) (p z*staticDensity z) z := by
      convert ((r_deriv z).inv (r_pos z).ne').neg using 1
      simp [staticDensity,div_eq_mul_inv]
    have hc : Continuous (fun z => p z*staticDensity z) := p_cont.mul staticDensity_cont
    have hm := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hc.intervalIntegrable x y) ((continuous_const.mul staticDensity_cont).intervalIntegrable x y)
      (fun t ht => mul_le_mul_of_nonneg_right (p_strictMono.monotone ht.2) (staticDensity_nonneg t))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hf z) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,← staticJ_sub_interval x y hx hxy] at hm
    linarith
  have hj' : (r y-r x)*staticJ y ≤ r x*(staticJ x-staticJ y) := by
    calc
      _ ≤ (r y-r x)*(r y*p y)⁻¹ := mul_le_mul_of_nonneg_left hJ hΔ
      _ = (r x/p y)*((r x)⁻¹-(r y)⁻¹) := by
        field_simp [(r_pos x).ne',(r_pos y).ne',hp.ne']
        ring
      _ ≤ (r x/p y)*(p y*(staticJ x-staticJ y)) :=
        mul_le_mul_of_nonneg_left hi (div_nonneg (r_pos x).le hp.le)
      _ = _ := by field_simp [hp.ne']; ring
  change r y*staticJ y ≤ r x*staticJ x
  linarith only [hj',show (r y-r x)*staticJ y = r y*staticJ y-r x*staticJ y by ring,
    show r x*(staticJ x-staticJ y) = r x*staticJ x-r x*staticJ y by ring]

theorem staticJ_radius_le_two (x : ℝ) (hx : 0 ≤ x) :
    r x*staticJ x ≤ 2 := by
  have h := staticJ_radius_antitone (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hx hx
  change r x*staticJ x ≤ r 0*staticJ 0 at h
  rw [r_zero,one_mul] at h
  exact h.trans staticJ_zero_le_two

theorem staticDiagonal_sharp_bound (x : ℝ) (hx : 0 ≤ x) :
    staticJ x*staticMassDensity x ≤ 8*q x := by
  calc
    _ ≤ staticJ x*(4*r x*q x) :=
      mul_le_mul_of_nonneg_left (staticMassDensity_bound x) (staticJ_nonneg x)
    _ = 4*(r x*staticJ x)*q x := by ring
    _ ≤ 8*q x := by
      have h := mul_le_mul_of_nonneg_right (staticJ_radius_le_two x hx) (q_pos x).le
      linarith

theorem q_half_mass_le_one : (∫ x in Ici (0:ℝ), q x) ≤ 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  have ht := intervalIntegral_tendsto_integral_Ioi 0 q_integrable.integrableOn tendsto_id
  apply le_of_tendsto ht
  filter_upwards with b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => p_deriv t)
    (q_cont.intervalIntegrable _ _),p_zero,sub_zero]
  exact (abs_lt.mp (p_abs_lt_one b)).2.le

theorem staticTraceMass_le_eight : staticTraceMass ≤ 8 := by
  unfold staticTraceMass staticMassMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (staticMassDensity_cont.measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (staticMassDensity_nonneg _),smul_eq_mul]
  change (∫ x in Ici (0:ℝ), staticMassDensity x*staticJ x) ≤ 8
  simp_rw [mul_comm (staticMassDensity _) (staticJ _)]
  calc
    _ ≤ ∫ x in Ici (0:ℝ), 8*q x := by
      apply integral_mono_ae staticDiagonal_density_integrable (q_integrable.const_mul 8).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      exact staticDiagonal_sharp_bound x hx
    _ = 8*(∫ x in Ici (0:ℝ), q x) := by rw [integral_const_mul]
    _ ≤ _ := by linarith [q_half_mass_le_one]

theorem staticTrace_le_eight {ι : Type*} (e : HilbertBasis ι ℂ (Ltwo staticMassMeasure)) :
    (tr e staticOp).re ≤ 8 := by
  rw [staticOp_trace,Complex.ofReal_re]
  exact staticTraceMass_le_eight

end M15.Jost522.Fredholm.Eulerian
