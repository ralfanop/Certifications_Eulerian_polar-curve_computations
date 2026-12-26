import M15_V590P_ProjectiveGreen

noncomputable section
set_option maxHeartbeats 950000
set_option linter.unnecessarySeqFocus false
open Set Complex MeasureTheory Filter Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem actual_tail_upper_pos :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ x : ℝ, R ≤ x →
      ‖Parametric.physicalPotential g.generator.scatteringProfile 1 c x‖ ≤ C/(1+x)^4 := by
  obtain ⟨R₁,C,hR₁,hC,hdec⟩ := strip_potential_decay_param g.hk g.hn 0 c
  obtain ⟨R₂,hR₂,hreg⟩ := strip_regular_right_estimates g.hk g.hn 0
  let T := max R₁ R₂
  have hT : 0 < T := hR₁.trans_le (le_max_left _ _)
  let R := g.generator.distance T
  have hR : 0 < R := hT.trans_le (g.generator.distance_ge hT.le)
  refine ⟨R,16*C,hR,by positivity,fun x hx => ?_⟩
  let u := g.generator.U x
  have hu : T ≤ u := g.generator.distance_strictMono.le_iff_le.mp (by simpa [R,u,g.generator.distance_U] using hx)
  have hu1 : R₁ ≤ u := (le_max_left _ _).trans hu
  have hu2 : R₂ ≤ u := (le_max_right _ _).trans hu
  have hdec' := (hdec (u:ℂ) (by simpa using hu1) (by simp)).1
  have hreg' := hreg (u:ℂ) (by simpa using hu2) (by simp)
  let f := ‖F k n (u:ℂ)‖
  have hf4 : 4 ≤ f := hreg'.2.2.2.1.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hreg'.2.2.1))
  have hf : 0 < f := by linarith
  have hheight : g.generator.h u ≤ 1+f^2/2 := by
    have h := norm_add_le (1:ℂ) (F k n (u:ℂ)^2/2)
    rw [← H_eq_F,norm_one,norm_div,norm_pow,show ‖(2:ℂ)‖=2 by norm_num,H_real,Complex.norm_real] at h
    change |g.generator.h u| ≤ 1+f^2/2 at h
    exact (le_abs_self _).trans h
  have hdist := g.generator.radius_controls_distance x
  change |x| ≤ 2*g.generator.h u at hdist
  have hbound : 1+x ≤ 2*f^2 := by
    have hx0 := hR.le.trans hx
    rw [abs_of_nonneg hx0] at hdist
    nlinarith [sq_nonneg (f-4)]
  have hden : (1+x)^4 ≤ 16*f^8 := by
    have h := pow_le_pow_left₀ (by linarith [hR.le.trans hx] : 0 ≤ 1+x) hbound 4
    convert h using 1 <;> ring
  have hv := g.basis_potential_real c u
  rw [g.generator.distance_U] at hv
  rw [← hv]
  refine hdec'.trans ?_
  have ha : 0 < 1+x := by linarith [hR.le.trans hx]
  apply (div_le_div_iff₀ (pow_pos hf 8) (pow_pos ha 4)).mpr
  exact (mul_le_mul_of_nonneg_left hden hC).trans_eq (by ring)

theorem potential_even_norm (x : ℝ) :
    ‖Parametric.physicalPotential g.generator.scatteringProfile 1 c (-x)‖ =
      ‖Parametric.physicalPotential g.generator.scatteringProfile 1 c x‖ := by
  rw [Parametric.physicalPotential_even]

theorem actual_tail_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      ‖Parametric.physicalPotential g.generator.scatteringProfile 1 c x‖ ≤ C/(1+|x|)^4 := by
  obtain ⟨R,C,hR,hC,h⟩ := g.actual_tail_upper_pos c
  let D := g.generator.C*(1+4*‖c‖)*(1+R)^4
  have hD : 0 ≤ D := by dsimp [D]; have := g.generator.C_pos; positivity
  refine ⟨max C D, hC.trans (le_max_left _ _),fun x => ?_⟩
  have hp (y : ℝ) (hy : 0 ≤ y) :
      ‖Parametric.physicalPotential g.generator.scatteringProfile 1 c y‖ ≤ max C D/(1+y)^4 := by
    by_cases ht : R ≤ y
    · exact (h y ht).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hb := g.potential_bound_complex c y
      apply hb.trans
      apply (le_div_iff₀ (by positivity : 0 < (1+y)^4)).mpr
      have he := pow_le_pow_left₀ (show 0 ≤ 1+y by linarith) (show 1+y ≤ 1+R by linarith) 4
      exact (mul_le_mul_of_nonneg_left he (by have := g.generator.C_pos; positivity)).trans (le_max_right _ _)
  rcases le_total 0 x with hx|hx
  · simpa [abs_of_nonneg hx] using hp x hx
  · simpa [abs_of_nonpos hx,g.potential_even_norm] using hp (-x) (neg_nonneg.mpr hx)

end M15.Normalized.ComplexGeometry.LogGeometry
