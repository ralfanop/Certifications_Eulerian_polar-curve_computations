import M15_V590O_ThresholdObstruction

/-! The tail hypothesis of the preceding positive Volterra obstruction
is a consequence of the concrete generator axioms, not an assumption. -/
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology
namespace M15.Normalized.Generator
variable (g : Generator)

theorem hp_le_D (u : ℝ) : g.hp u ≤ g.D u := by
  nlinarith [g.D_sq u,g.D_pos u]

theorem height_le_one_distance {u : ℝ} (hu : 0 ≤ u) :
    g.h u ≤ 1+g.distance u := by
  let f := fun t => g.distance t-g.h t
  have hder (t : ℝ) : HasDerivAt f (g.D t-g.hp t) t :=
    (g.distance_deriv t).sub (g.h_deriv t)
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun t => (hder t).differentiableAt)
    (fun t => by rw [(hder t).deriv]; exact sub_nonneg.mpr (g.hp_le_D t))
  have h := hm hu
  dsimp [f] at h
  rw [g.distance_zero,g.h_zero] at h
  linarith

theorem radius_le_one_distance {x : ℝ} (hx : 0 ≤ x) :
    g.r x ≤ 1+x := by
  have h := g.height_le_one_distance (g.U_nonneg hx)
  rwa [g.distance_U] at h

theorem slope_relative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → g.hp u^2 ≤ C*g.h u^2 := by
  obtain ⟨C,hC,hb⟩ := g.relative_bound
  let f := fun u => C*g.h u^2-g.hp u^2
  have hd (u : ℝ) : HasDerivAt f (C*(2*g.h u*g.hp u)-2*g.hp u*g.hpp u) u := by
    convert (((g.h_deriv u).pow 2).const_mul C).sub ((g.hp_deriv u).pow 2) using 1 <;> ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)).continuousOn
    · exact fun u _ => (hd u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd u).deriv]
      have hu0 : 0 ≤ u := interior_subset hu
      have h := mul_nonneg (g.hp_nonneg hu0) (sub_nonneg.mpr (hb u))
      nlinarith
  refine ⟨C,hC,fun u hu => ?_⟩
  have h := hm (show (0:ℝ) ∈ Ici 0 from by simp) hu hu
  dsimp [f] at h
  rw [g.h_zero,g.hp_zero] at h
  nlinarith

theorem jacobian_relative_square :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → g.D u^2 ≤ C*g.h u^2 := by
  obtain ⟨C,hC,h⟩ := g.slope_relative_bound
  refine ⟨1+C,by positivity,fun u hu => ?_⟩
  rw [g.D_sq]
  have hh := g.h_ge_one u
  nlinarith [h u hu,sq_nonneg (g.h u-1)]

theorem v_ge_half_kappa (x : ℝ) : g.kappa x/2 ≤ g.v x := by
  rw [g.v_geometry,g.kappa_geometry]
  let u := g.U x
  have hh : 0 < g.h u := lt_of_lt_of_le zero_lt_one (g.h_ge_one u)
  have hd := g.D_pos u
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hc := g.curvature_lower u
  rw [← g.D_sq] at hc
  have he : g.D u^2 ≤ 2*g.h u*g.hpp u := by linarith
  -- Both positive powers can be cancelled without losing the inequality.
  change 1*(g.h u*g.D u^4) ≤ g.hpp u*(g.h u^2*g.D u^2*2)
  have h := mul_le_mul_of_nonneg_right he (show 0 ≤ g.h u*g.D u^2 by positivity)
  convert h using 1 <;> ring

theorem potential_poly_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → c/(1+x)^4 ≤ g.v x := by
  obtain ⟨C,hC,hD⟩ := g.jacobian_relative_square
  refine ⟨1/(2*C),by positivity,fun x hx => ?_⟩
  have hu := g.U_nonneg hx
  have hh : 0 < g.h (g.U x) := lt_of_lt_of_le zero_lt_one (g.h_ge_one _)
  have hv : g.h (g.U x) ≤ 1+x := g.radius_le_one_distance hx
  have hd := g.D_pos (g.U x)
  have hden : g.h (g.U x)^2*g.D (g.U x)^2 ≤ C*(1+x)^4 := by
    calc
      _ ≤ g.h (g.U x)^2*(C*g.h (g.U x)^2) := mul_le_mul_of_nonneg_left (hD _ hu) (by positivity)
      _ = C*g.h (g.U x)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hv 4) hC.le
  apply (le_trans ?_ (g.v_ge_half_kappa x))
  rw [g.kappa_geometry]
  rw [div_div,div_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

end M15.Normalized.Generator

namespace M15.Threshold

theorem actual_uncoupled_second_difference (g : M15.Normalized.Generator) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, ∀ hs : 0 < s, s ≤ 1/2 →
      C*s^2*Real.log (1/(2*s)) ≤ centerSecond g s hs.le :=
  eulerian_full_second_difference g g.potential_poly_lower

theorem actual_uncoupled_no_quadratic_bound (g : M15.Normalized.Generator) :
    ¬ ∃ M δ : ℝ, 0 < δ ∧ ∀ s : ℝ, ∀ hs : 0 < s, s < δ →
      centerSecond g s hs.le ≤ M*s^2 :=
  eulerian_no_quadratic_bound g g.potential_poly_lower

end M15.Threshold
