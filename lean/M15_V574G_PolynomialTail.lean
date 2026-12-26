import M15_V574G_Incoming
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual normalized Eulerian generator has a polynomial lower bound.
The density has no strictly positive exponential moment, so lower-half-plane
growth cannot be controlled by the original weighted measure. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave
variable (g : Generator)

theorem tail_radius_upper (x : ℝ) (hx : 0 ≤ x) : g.r x ≤ 1+x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => g.r_deriv t) (g.p_cont.intervalIntegrable 0 x)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hx (g.p_cont.intervalIntegrable 0 x)
    (continuous_const.intervalIntegrable 0 x) (fun t _ => (abs_lt.mp (g.p_abs_lt_one t)).2.le)
  rw [he,g.r_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hm
  linarith

theorem slope_sq_bound (C : ℝ) (hC : 0 < C) (hb : ∀ u, g.hpp u ≤ C*g.h u)
    (u : ℝ) (hu : 0 ≤ u) : g.hp u^2 ≤ C*g.h u^2 := by
  let F := fun t : ℝ => C*g.h t^2-g.hp t^2
  have hd (t : ℝ) : HasDerivAt F (2*g.hp t*(C*g.h t-g.hpp t)) t := by
    convert (((g.h_deriv t).pow 2).const_mul C).sub ((g.hp_deriv t).pow 2) using 1 <;> ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_const.mul (g.h_cont.pow 2) |>.sub (g.hp_cont.pow 2)).continuousOn
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (g.hp_nonneg (interior_subset ht))) (sub_nonneg.mpr (hb t))
  have h := hm (show (0:ℝ) ∈ Ici 0 from (show (0:ℝ) ≤ 0 from le_rfl)) (show u ∈ Ici 0 from hu) hu
  dsimp [F] at h
  rw [g.h_zero,g.hp_zero] at h
  nlinarith

theorem metric_slope_sq_bound (C : ℝ) (hC : 0 < C) (hb : ∀ u, g.hpp u ≤ C*g.h u)
    (u : ℝ) (hu : 0 ≤ u) : g.D u^2 ≤ (1+C)*g.h u^2 := by
  rw [g.D_sq]
  have h := g.slope_sq_bound C hC hb u hu
  have h1 := g.h_ge_one u
  nlinarith

theorem potential_poly_lower : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
    c/(1+x)^4 ≤ g.v x := by
  obtain ⟨C,hC,hb⟩ := g.relative_bound
  refine ⟨1/(2*(1+C)),by positivity,fun x hx => ?_⟩
  let u := g.U x
  have hu : 0 ≤ u := g.U_nonneg hx
  have hh : 0 < g.h u := lt_of_lt_of_le zero_lt_one (g.h_ge_one u)
  have hd := g.D_pos u
  have hD := g.metric_slope_sq_bound C hC hb u hu
  have hc : g.D u^2 ≤ 2*g.h u*g.hpp u := by
    rw [g.D_sq]
    linarith [g.curvature_lower u]
  have hv : 1/(2*g.h u^2*g.D u^2) ≤ g.v x := by
    rw [g.v_geometry]
    change _ ≤ g.hpp u/(g.h u*g.D u^4)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ g.h u*g.D u^2 by positivity)]
  have hb' : 1/(2*(1+C)*g.h u^4) ≤ 1/(2*g.h u^2*g.D u^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*g.h u^2 by positivity)]
  have hr : g.h u ≤ 1+x := g.tail_radius_upper x hx
  have hp := pow_le_pow_left₀ hh.le hr 4
  have he : (1/(2*(1+C)))/(1+x)^4 = 1/(2*(1+C)*(1+x)^4) := by field_simp
  rw [he]
  apply le_trans ?_ (hb'.trans hv)
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*(1+C) by positivity)])

theorem density_poly_lower : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
    c/(1+x)^4 ≤ g.scatteringProfile.density x := by
  obtain ⟨c,hc,h⟩ := g.potential_poly_lower
  exact ⟨c,hc,fun x hx => (h x hx).trans (le_add_of_nonneg_right (g.W_pos x).le)⟩

theorem exponential_density_eventually_ge (b : ℝ) (hb : 0 < b) :
    ∃ R : ℝ, ∀ x ≥ R, 1 ≤ Real.exp (b*x)*g.scatteringProfile.density x := by
  obtain ⟨c,hc,hc'⟩ := g.density_poly_lower
  let A := c*b^5/1920
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨max 1 (1/A),fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hp := Real.pow_div_factorial_le_exp (b*x) (show 0 ≤ b*x by positivity) 5
  norm_num [Nat.factorial] at hp
  have h1 := mul_le_mul hp (hc' x hx0.le) (by positivity) (Real.exp_nonneg _)
  have hd : (1+x)^4 ≤ 16*x^4 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1+x by positivity) (show 1+x ≤ 2*x by linarith) 4
    nlinarith
  have h2 : A*x ≤ (b*x)^5/120*(c/(1+x)^4) := by
    have he : (b*x)^5/120*(c/(1+x)^4) = ((b*x)^5*c)/(120*(1+x)^4) := by field_simp
    rw [he]
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ A*x*120 by positivity)
    dsimp [A] at hh ⊢
    nlinarith
  have h3 : 1 ≤ A*x := by
    have he := mul_le_mul_of_nonneg_left ((le_max_right 1 (1/A)).trans hx) hA.le
    rwa [mul_one_div_cancel hA.ne'] at he
  exact h3.trans (h2.trans h1)

theorem no_exponential_density_integrableOn (b : ℝ) (hb : 0 < b) (L : ℝ) :
    ¬ IntegrableOn (fun x : ℝ => Real.exp (b*x)*g.scatteringProfile.density x) (Ici L) := by
  intro hi
  obtain ⟨R,hR⟩ := g.exponential_density_eventually_ge b hb
  have h := hi.mono_set (Ici_subset_Ici.mpr (le_max_left L R))
  have hn : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ici (max L R)) := by
    apply h.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [norm_one]
    exact hR x ((le_max_right _ _).trans hx)
  rw [integrableOn_const] at hn
  simp at hn

theorem no_exponential_moment (b : ℝ) (hb : 0 < b) :
    ¬ Integrable (fun x : ℝ => Real.exp (b*x)) g.scatteringProfile.measure := by
  intro hi
  rw [Profile.measure,integrable_withDensity_iff_integrable_smul'
    g.scatteringProfile.density_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  have he : (fun x : ℝ => (ENNReal.ofReal (g.scatteringProfile.density x)).toReal • Real.exp (b*x)) =
      fun x => Real.exp (b*x)*g.scatteringProfile.density x := by
    funext x
    have h : 0 ≤ g.scatteringProfile.density x := (g.scatteringProfile.density_pos x).le
    rw [ENNReal.toReal_ofReal h,smul_eq_mul,mul_comm]
  rw [he] at hi
  exact g.no_exponential_density_integrableOn b hb 0 hi.integrableOn

theorem no_absolute_exponential_moment (b : ℝ) (hb : 0 < b) :
    ¬ Integrable (fun x : ℝ => Real.exp (b*|x|)) g.scatteringProfile.measure := by
  intro hi
  apply g.no_exponential_moment b hb
  apply hi.mono' (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖Real.exp (b*x)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le)

end M15.Normalized.Generator
