import M15_Jost522_RadiusMass

/-! Reduction of the weighted analytic certificate to geometric properties
of the proper-distance radius. The concrete equations for v, κ and W are
definitions, not independently supplied potential functions. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace M15.Jost522.Fredholm

def radialKappa (r p : ℝ → ℝ) (x : ℝ) := (1-p x^2)/r x^2
def radialW (r p q : ℝ → ℝ) (x : ℝ) := 4*radialV r q x-2*radialKappa r p x

structure RadiusGeometry where
  r : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  r_pos : ∀ x, 0 < r x
  r_deriv : ∀ x, HasDerivAt r (p x) x
  p_deriv : ∀ x, HasDerivAt p (q x) x
  q_meas : StronglyMeasurable q
  r_zero : r 0 = 1
  p_zero : p 0 = 0
  p_range : ∀ x > 0, 0 < p x ∧ p x < 1
  kappa_pos : ∀ x, 0 < radialKappa r p x
  curvature_order : ∀ x, radialKappa r p x ≤ radialV r q x
  v_even : ∀ x, radialV r q |x| = radialV r q x
  flux_limit : Tendsto (radialFlux r p) atTop (𝓝 0)
  v_integrable : Integrable (radialV r q)
  v_moment : Integrable (fun x => radialV r q x*|x|)

namespace RadiusGeometry
variable (g : RadiusGeometry)
theorem v_pos (x : ℝ) : 0 < radialV g.r g.q x :=
  (g.kappa_pos x).trans_le (g.curvature_order x)

theorem W_bounds (x : ℝ) : 2*radialV g.r g.q x ≤ radialW g.r g.p g.q x ∧
    radialW g.r g.p g.q x ≤ 4*radialV g.r g.q x := by
  have h := g.curvature_order x
  have h' := g.kappa_pos x
  unfold radialW
  constructor <;> linarith

theorem v_meas : StronglyMeasurable (radialV g.r g.q) :=
  (g.q_meas.measurable.div (continuous_iff_continuousAt.mpr fun x => (g.r_deriv x).continuousAt).measurable).stronglyMeasurable

theorem kappa_meas : StronglyMeasurable (radialKappa g.r g.p) := by
  have hr : Measurable g.r := (continuous_iff_continuousAt.mpr fun x => (g.r_deriv x).continuousAt).measurable
  have hp : Measurable g.p := (continuous_iff_continuousAt.mpr fun x => (g.p_deriv x).continuousAt).measurable
  exact ((measurable_const.sub (hp.pow_const 2)).div (hr.pow_const 2)).stronglyMeasurable

theorem W_meas : StronglyMeasurable (radialW g.r g.p g.q) :=
  (g.v_meas.const_mul 4).sub (g.kappa_meas.const_mul 2)

theorem density_integrable : Integrable (fun x => radialV g.r g.q x+radialW g.r g.p g.q x) := by
  apply (g.v_integrable.const_mul 5).mono' (g.v_meas.add g.W_meas).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖radialV g.r g.q x+radialW g.r g.p g.q x‖ ≤ 5*radialV g.r g.q x
    rw [Real.norm_of_nonneg (by linarith [g.v_pos x,(g.W_bounds x).1])]
    linarith [(g.W_bounds x).2]

theorem density_moment : Integrable (fun x => (radialV g.r g.q x+radialW g.r g.p g.q x)*|x|) := by
  apply (g.v_moment.const_mul 5).mono'
    ((g.v_meas.add g.W_meas).mul continuous_abs.stronglyMeasurable).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖(radialV g.r g.q x+radialW g.r g.p g.q x)*|x|‖ ≤ 5*(radialV g.r g.q x*|x|)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [g.v_pos x,(g.W_bounds x).1]) (abs_nonneg x))]
    have h : radialV g.r g.q x+radialW g.r g.p g.q x ≤ 5*radialV g.r g.q x := by
      linarith [(g.W_bounds x).2]
    calc
      _ ≤ (5*radialV g.r g.q x)*|x| := mul_le_mul_of_nonneg_right h (abs_nonneg x)
      _ = _ := by ring

theorem v_mass_small : (∫ x, radialV g.r g.q x) < 2 := by
  apply even_radius_mass_lt_two g.r g.p g.q
  · exact fun x _ => g.r_deriv x
  · exact fun x _ => g.p_deriv x
  · exact fun x _ => g.r_pos x
  · intro x hx
    have h : 0 < g.q x/g.r x := g.v_pos x
    exact ((div_pos_iff.mp h).resolve_right (fun hh => (not_lt_of_gt (g.r_pos x)) hh.2)).1.le
  · exact g.p_zero
  · exact g.r_zero
  · exact g.p_range
  · exact g.flux_limit
  · exact g.v_integrable.integrableOn
  · exact g.v_even

def potential : PotentialData where
  v := radialV g.r g.q
  W := radialW g.r g.p g.q
  v_meas := g.v_meas
  W_meas := g.W_meas
  v_nonneg := fun x => (g.v_pos x).le
  W_nonneg := fun x => by linarith [g.v_pos x,(g.W_bounds x).1]
  density_pos := fun x => by linarith [g.v_pos x,(g.W_bounds x).1]
  density_integrable := g.density_integrable
  firstMoment := g.density_moment
  mass_small := g.v_mass_small

end RadiusGeometry
end M15.Jost522.Fredholm
