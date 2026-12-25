import M15_V574B_StaticGeneral

/-! Analytic finiteness of the static mass for every strictly positive normalized
Eulerian order. No finiteness assumption is made for an arbitrary Generator. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval
namespace M15.Normalized

theorem B1_identity {k u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    B k u + u * B1 k u = Real.cosh (k*u) := by
  have he : (fun y : ℝ => y * B k y) =ᶠ[𝓝 u] fun y => Real.sinh (k*y)/k := by
    filter_upwards [Ioi_mem_nhds hu] with y hy
    have hy' : 0 < y := hy
    rw [B_formula k y (mul_ne_zero hk.ne' hy'.ne')]
    field_simp [hk.ne',hy'.ne']
    ring
  have hd0 : HasDerivAt (fun y : ℝ => y * B k y) (B k u+u*B1 k u) u := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id u).mul (B_deriv k u))
  have hd := hd0.congr_of_eventuallyEq he.symm
  have hd' := (((hasDerivAt_id u).const_mul k).sinh).div_const k
  have hh := hd.unique hd'
  dsimp at hh
  field_simp [hk.ne'] at hh
  nlinarith

theorem B1_lower_far {k u : ℝ} (hk : 0 < k) (hu : 2/k ≤ u) :
    (k/2)*B k u ≤ B1 k u := by
  have hu' : 0 < u := (div_pos (by norm_num) hk).trans_le hu
  have hh := B1_identity hk hu'
  have hs : Real.sinh (k*u) = k*u*B k u := by
    rw [B_formula k u (mul_ne_zero hk.ne' hu'.ne')]
    field_simp [hk.ne',hu'.ne']
  have hb : 2 ≤ u*k := (div_le_iff₀ hk).mp hu
  have hsc := (Real.sinh_lt_cosh (k*u)).le
  rw [hs,← hh] at hsc
  have hm := mul_nonneg (sub_nonneg.mpr hb) (B_pos k u).le
  by_contra! hbad
  have hh' := mul_lt_mul_of_pos_left hbad hu'
  nlinarith

theorem A1_lower_far {k u : ℝ} (hk : 0 < k) (hu : 2/k ≤ u) (n : ℕ) :
    (k/2)*A k (n+1) u ≤ A1 k (n+1) u := by
  have hu' : 0 ≤ u := (div_pos (by norm_num) hk).le.trans hu
  rw [A_succ,A1]
  have h := mul_le_mul_of_nonneg_left (B1_lower_far hk hu) (A_pos k n u).le
  have h0 := mul_nonneg (A1_nonneg hk.le hu' n) (B_pos k u).le
  nlinarith

theorem f1_lower_far {k u : ℝ} (hk : 0 < k) (hu : 2/k ≤ u) (n : ℕ) :
    (k/2)*f k (n+1) u ≤ f1 k (n+1) u := by
  have hu' : 0 ≤ u := (div_pos (by norm_num) hk).le.trans hu
  have hh := mul_le_mul_of_nonneg_left (A1_lower_far hk hu n) hu'
  unfold f f1
  nlinarith [A_pos k (n+1) u]

theorem h_upper_far {k u : ℝ} (hk : 0 < k) (hu : 2/k ≤ u) (n : ℕ) :
    h k (n+1) u ≤ 1 + hp k (n+1) u/k := by
  have hu' : 0 ≤ u := (div_pos (by norm_num) hk).le.trans hu
  have hh := mul_le_mul_of_nonneg_left (f1_lower_far hk hu n)
    (f_nonneg (k := k) hu' (n+1))
  unfold h
  apply (add_le_add_left _ 1)
  apply (le_div_iff₀ hk).2
  unfold hp
  nlinarith

namespace Generator
variable (gen : Generator)

theorem hp_le_D (u : ℝ) : gen.hp u ≤ gen.D u := by
  have hd := gen.D_sq u
  have hh := gen.D_pos u
  by_contra! hs
  have hmul := mul_pos (sub_pos.mpr hs) (show 0 < gen.hp u + gen.D u by linarith)
  nlinarith

theorem normalized_profile_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, 0 ≤ u → (normalizedGenerator n).h u^2 ≤ C*(normalizedGenerator n).D u^2 := by
  let g := normalizedGenerator n
  let k := scale n
  have hk : 0 < k := scale_pos hn
  have hfar (u : ℝ) (hu : 2/k ≤ u) : g.h u ≤ (1+1/k)*g.D u := by
    have hh : g.h u ≤ 1+g.hp u/k := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have he := h_upper_far hk hu m
      change M15.Normalized.h k n u ≤ 1+M15.Normalized.hp k n u/k
      rw [hm]
      exact he
    calc
      _ ≤ 1+g.hp u/k := hh
      _ ≤ g.D u+g.D u/k := add_le_add (g.D_ge_one u) ((div_le_div_iff_of_pos_right hk).2 (g.hp_le_D u))
      _ = _ := by ring
  obtain ⟨b,hb⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) (2/k))).bddAbove_image g.h_cont.continuousOn
  let c := max (1+1/k) (max 1 b)
  have hc : 0 < c := zero_lt_one.trans_le ((le_max_left 1 b).trans (le_max_right _ _))
  refine ⟨c^2, pow_pos hc _, ?_⟩
  intro u hu
  have hh : g.h u ≤ c*g.D u := by
    by_cases hsmall : u ≤ 2/k
    · have hbu : g.h u ≤ b := hb ⟨u,⟨hu,hsmall⟩,rfl⟩
      have hbc : b ≤ c := (le_max_right 1 b).trans (le_max_right _ _)
      exact hbu.trans (hbc.trans (le_mul_of_one_le_right hc.le (g.D_ge_one u)))
    · exact (hfar u (le_of_not_ge hsmall)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (g.D_pos u).le)
  calc
    _ ≤ (c*g.D u)^2 := pow_le_pow_left₀ (zero_le_one.trans (g.h_ge_one u)) hh 2
    _ = _ := by ring

variable (C : ℝ) (hC : 0 < C)
variable (hb : ∀ u, 0 ≤ u → gen.h u^2 ≤ C*gen.D u^2)

include hb in
theorem slope_deficit_bound (x : ℝ) (hx : 0 ≤ x) :
    1-gen.p x ≤ C*gen.staticDensity x := by
  have hu : 0 ≤ gen.U x := by rw [← gen.U_zero]; exact gen.U_strictMono.monotone hx
  have hp0 : 0 ≤ gen.p x := by rw [← gen.p_zero]; exact gen.p_strictMono.monotone hx
  have hp1 := (abs_lt.mp (gen.p_abs_lt_one x)).2.le
  have h1 : 1-gen.p x ≤ 1-gen.p x^2 := by nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  have he : 1-gen.p x^2 = (gen.D (gen.U x)^2)⁻¹ := by
    unfold p
    have hd := gen.D_sq (gen.U x)
    field_simp [(gen.D_pos (gen.U x)).ne']
    linarith
  rw [he] at h1
  apply h1.trans
  unfold staticDensity r
  have hb' := hb (gen.U x) hu
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (gen.h_ge_one _)) _)).2
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (pow_pos (gen.D_pos _) _)).2 hb'

include hC hb

theorem weighted_curvature_integrable : IntegrableOn (fun x => gen.r x*gen.q x) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (μ := volume) (l := atTop) (b := fun x : ℝ => x)
    (1+C*∫ y in Ici (0:ℝ), gen.staticDensity y) 0
  · intro x
    exact ((gen.r_cont.mul gen.q_cont).intervalIntegrable 0 x).1
  · exact tendsto_id
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have he (y : ℝ) : HasDerivAt (fun x => gen.r x*(gen.p x-1))
        (gen.r y*gen.q y+gen.p y*(gen.p y-1)) y := by
      convert (gen.r_deriv y).mul ((gen.p_deriv y).sub_const 1) using 1
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => he y)
      (((gen.r_cont.mul gen.q_cont).add (gen.p_cont.mul (gen.p_cont.sub continuous_const))).intervalIntegrable 0 x)
    rw [intervalIntegral.integral_add ((gen.r_cont.mul gen.q_cont).intervalIntegrable _ _) ((gen.p_cont.mul (gen.p_cont.sub continuous_const)).intervalIntegrable _ _),gen.r_zero,gen.p_zero] at hi
    have hB : (∫ y in (0:ℝ)..x, gen.p y*(1-gen.p y)) ≤ ∫ y in (0:ℝ)..x, C*gen.staticDensity y := by
      apply intervalIntegral.integral_mono_on hx ((gen.p_cont.mul (continuous_const.sub gen.p_cont)).intervalIntegrable _ _)
        ((continuous_const.mul gen.staticDensity_cont).intervalIntegrable _ _)
      intro y hy
      have hp := (abs_lt.mp (gen.p_abs_lt_one y)).2.le
      have h0 := sub_nonneg.mpr hp
      exact (mul_le_of_le_one_left h0 hp).trans (gen.slope_deficit_bound C hb y hy.1)
    have hCint : (∫ y in (0:ℝ)..x, C*gen.staticDensity y) ≤ C*∫ y in Ici (0:ℝ), gen.staticDensity y := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hx]
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact setIntegral_mono_set (gen.staticDensity_integrableOn 0 le_rfl) (ae_of_all _ gen.staticDensity_nonneg)
        (ae_of_all _ fun y hy => hy.1.le)
    have hn : (∫ y in (0:ℝ)..x, gen.p y*(gen.p y-1)) = -(∫ y in (0:ℝ)..x, gen.p y*(1-gen.p y)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro y hy
      ring
    have hp := (abs_lt.mp (gen.p_abs_lt_one x)).2.le
    have hneg := mul_nonpos_of_nonneg_of_nonpos (gen.r_pos x).le (sub_nonpos.mpr hp)
    rw [hn] at hi
    simp_rw [Real.norm_of_nonneg (mul_nonneg (gen.r_pos _).le (gen.q_pos _).le)]
    linarith

theorem staticMass_integrable : IntegrableOn gen.staticMassDensity (Ici 0) :=
  ((gen.weighted_curvature_integrable C hC hb).const_mul 4).mono' gen.staticMassDensity_cont.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (gen.staticMassDensity_nonneg x)]; simpa only [mul_assoc] using gen.staticMassDensity_bound x)

theorem staticMass_finite_of_bound : IsFiniteMeasure gen.staticMassMeasure :=
  isFiniteMeasure_withDensity_ofReal (gen.staticMass_integrable C hC hb).2


end Generator

theorem normalized_staticMass_finite (n : ℕ) (hn : 0 < n) :
    IsFiniteMeasure (normalizedGenerator n).staticMassMeasure := by
  obtain ⟨C,hC,hb⟩ := Generator.normalized_profile_bound n hn
  exact (normalizedGenerator n).staticMass_finite_of_bound C hC hb

end M15.Normalized
