import M15_Jost540_StaticThreshold

/-! Analytic, non-numerical majorants for the normalized order-two
static trace mass. -/
noncomputable section
set_option maxHeartbeats 2200000
open MeasureTheory Set Filter Topology
open scoped Interval ENNReal
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm

theorem hp_ge_coord (u : ℝ) (hu : 0 ≤ u) : u ≤ hp u := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) hu (continuous_const.intervalIntegrable 0 u)
    (hpp_cont.intervalIntegrable 0 u) (fun t _ => hpp_ge_one t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp_deriv t)
    (hpp_cont.intervalIntegrable _ _),hp_zero,sub_zero,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,mul_one] at hm
  exact hm

theorem h_ge_quadratic (u : ℝ) (hu : 0 ≤ u) : 1+u^2/2 ≤ h u := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) hu
    (continuous_id.intervalIntegrable 0 u) (hp_cont.intervalIntegrable 0 u)
    (fun t ht => hp_ge_coord t ht.1)
  have he (t : ℝ) : HasDerivAt (fun t => t^2/2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
    simp
  change (∫ t in (0:ℝ)..u, t) ≤ ∫ t in (0:ℝ)..u, hp t at hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h_deriv t)
    (hp_cont.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      (continuous_id.intervalIntegrable _ _),h_zero] at hm
  norm_num at hm
  linarith

theorem D_sub_hp_nonneg (u : ℝ) : 0 ≤ D u-hp u := by
  nlinarith [D_sq u,D_pos u, sq_nonneg (D u - hp u)]

theorem D_sub_hp_identity (u : ℝ) : D u-hp u = (D u+hp u)⁻¹ := by
  have hp : (D u-hp u)*(D u+hp u) = 1 := by nlinarith [D_sq u]
  exact eq_inv_of_mul_eq_one_left hp

theorem D_sub_hp_bound (u : ℝ) (hu : 0 ≤ u) :
    D u-hp u ≤ (1+u)⁻¹ := by
  rw [D_sub_hp_identity]
  apply (inv_le_inv₀ (by linarith [D_ge_one u,hp_ge_coord u hu] : 0 < D u+hp u) (by linarith : 0 < 1+u)).2
  linarith [D_ge_one u,hp_ge_coord u hu]

def excess (u : ℝ) : ℝ := (D u-hp u)/h u^2

theorem excess_cont : Continuous excess :=
  (D_cont.sub hp_cont).div (h_cont.pow 2)
    (fun u => pow_ne_zero _ (zero_lt_one.trans_le (h_ge_one u)).ne')

theorem excess_nonneg (u : ℝ) : 0 ≤ excess u :=
  div_nonneg (D_sub_hp_nonneg u) (sq_nonneg _)

theorem excess_bound_near (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    excess u ≤ 1-u/2 := by
  have h1 : 1 ≤ h u^2 := by nlinarith [h_ge_one u]
  have h2 : (1+u)⁻¹ ≤ 1-u/2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1+u)).2
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]
  exact (div_le_self (D_sub_hp_nonneg u) h1).trans ((D_sub_hp_bound u hu).trans h2)

theorem excess_bound_far (u : ℝ) (hu : 1 ≤ u) :
    excess u ≤ (4*u^2)⁻¹ := by
  have hp0 : 0 < u := zero_lt_one.trans_le hu
  have hd : D u-hp u ≤ 1/2 := by
    exact (D_sub_hp_bound u hp0.le).trans
      (by rw [one_div]; exact (inv_le_inv₀ (by linarith : 0 < 1+u) (by norm_num : 0<(2:ℝ))).2 (by linarith))
  have hh : 2*u^2 ≤ h u^2 := by
    have hs := h_ge_quadratic u hp0.le
    have hn := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ h u+(1+u^2/2) by nlinarith [h_ge_one u,sq_nonneg u])
    nlinarith [sq_nonneg (u^2/2-1)]
  unfold excess
  calc
    _ ≤ (1/2)/h u^2 := div_le_div_of_nonneg_right hd (sq_nonneg _)
    _ ≤ (1/2)/(2*u^2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hh
    _ = _ := by ring

theorem excess_integral_near (b : ℝ) (hb : 0 ≤ b) (h1 : b ≤ 1) :
    (∫ u in (0:ℝ)..b, excess u) ≤ 3/4 := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) hb (excess_cont.intervalIntegrable 0 b)
    ((continuous_const.sub (continuous_id.div_const 2)).intervalIntegrable 0 b)
    (fun u hu => excess_bound_near u hu.1 (hu.2.trans h1))
  have he (u : ℝ) : HasDerivAt (fun u => u-u^2/4) (1-u/2) u := by
    convert (hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).div_const 4) using 1
    simp
    ring
  simp only [id_eq] at hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => he u)
    ((continuous_const.sub (continuous_id.div_const 2)).intervalIntegrable _ _)] at hm
  norm_num at hm
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 3-b by linarith)]

theorem excess_integral_far (b : ℝ) (hb : 1 ≤ b) :
    (∫ u in (1:ℝ)..b, excess u) ≤ 1/4 := by
  have hc : ContinuousOn (fun u : ℝ => (4*u^2)⁻¹) (uIcc 1 b) := by
    apply ((continuous_const.mul (continuous_id.pow 2)).continuousOn).inv₀
    intro u hu
    rw [uIcc_of_le hb] at hu
    have hp : 0 < u := zero_lt_one.trans_le hu.1
    positivity
  have hi := hc.intervalIntegrable (μ := volume)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hb (excess_cont.intervalIntegrable 1 b) hi
    (fun u hu => excess_bound_far u hu.1)
  have he (u : ℝ) (hu : 1 ≤ u) : HasDerivAt (fun u => -(4*u)⁻¹) ((4*u^2)⁻¹) u := by
    have hpos : 0 < u := zero_lt_one.trans_le hu
    convert (((hasDerivAt_id u).const_mul 4).inv (by positivity)).neg using 1
    simp
    field_simp [hpos.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => he u (by rw [uIcc_of_le hb] at hu; exact hu.1)) hi] at hm
  norm_num at hm
  have hpos : 0 < b := zero_lt_one.trans_le hb
  linarith [inv_nonneg.mpr hpos.le]

theorem excess_integral_le_one (b : ℝ) (hb : 0 ≤ b) :
    (∫ u in (0:ℝ)..b, excess u) ≤ 1 := by
  by_cases h1 : b ≤ 1
  · exact (excess_integral_near b hb h1).trans (by norm_num)
  · have h1 := le_of_not_ge h1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (excess_cont.intervalIntegrable 0 1) (excess_cont.intervalIntegrable 1 b)]
    linarith [excess_integral_near 1 (by norm_num) le_rfl,excess_integral_far b h1]

theorem jacobian_density_integral (b : ℝ) (hb : 0 ≤ b) :
    (∫ u in (0:ℝ)..b, D u/h u^2) ≤ 2 := by
  have hc : Continuous (fun u => hp u/h u^2) := hp_cont.div (h_cont.pow 2)
    (fun u => pow_ne_zero _ (zero_lt_one.trans_le (h_ge_one u)).ne')
  have he (u : ℝ) : HasDerivAt (fun u => -(h u)⁻¹) (hp u/h u^2) u := by
    convert ((h_deriv u).inv (zero_lt_one.trans_le (h_ge_one u)).ne').neg using 1
    ring
  rw [show (fun u => D u/h u^2) = fun u => hp u/h u^2+excess u by
    funext u; unfold excess; ring,
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) (excess_cont.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => he u) (hc.intervalIntegrable _ _),h_zero]
  norm_num
  linarith [excess_integral_le_one b hb, inv_nonneg.mpr (zero_le_one.trans (h_ge_one b))]

theorem staticDensity_integral_le_two (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..x, staticDensity y) ≤ 2 := by
  have hu : 0 ≤ U x := by rw [← U_zero]; exact U_strictMono.monotone hx
  have he := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := U x) (fun u _ => distance_deriv u) D_cont.continuousOn staticDensity_cont
  rw [distance_zero,distance_U] at he
  rw [← he]
  have hh : (fun u => (staticDensity ∘ distance) u*D u) = fun u => D u/h u^2 := by
    funext u
    simp [Function.comp_def,staticDensity,r,U_distance,div_eq_mul_inv,mul_comm]
  rw [hh]
  exact jacobian_density_integral (U x) hu

theorem staticJ_zero_le_two : staticJ 0 ≤ 2 := by
  rw [staticJ_integral 0 le_rfl,integral_Ici_eq_integral_Ioi]
  have hi := (staticDensity_integrableOn 0 le_rfl).mono_set Ioi_subset_Ici_self
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact staticDensity_integral_le_two b hb

end M15.Jost522.Fredholm.Eulerian
