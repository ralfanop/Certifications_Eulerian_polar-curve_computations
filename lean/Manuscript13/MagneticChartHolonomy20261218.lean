import Manuscript13.GlobalHolonomy20261124

/-! M13 Proposition 4.9: actual integration of an exact one-form in a
normed chart along a differentiable curve. The classical global
path-integral gluing theorem and Poincaré lemma are not reproved.
The local differential phase relation is derived by the chain rule. -/
namespace Manuscript13.MagneticChartHolonomy20261218
noncomputable section
open MeasureTheory
open Manuscript13.GlobalHolonomy20261124
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chartPullback (χ : E → ℝ) (γ : ℝ → E) (t : ℝ) : ℝ :=
  fderiv ℝ χ (γ t) (deriv γ t)

def chartIntegral (χ : E → ℝ) (γ : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, chartPullback χ γ t

theorem chart_pullback_derivative (χ : E → ℝ) (γ : ℝ → E)
    (hχ : Differentiable ℝ χ) (hγ : Differentiable ℝ γ) (t : ℝ) :
    HasDerivAt (χ ∘ γ) (chartPullback χ γ t) t :=
  (hχ (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt

theorem chart_integral_exact (χ : E → ℝ) (γ : ℝ → E) (a b : ℝ)
    (hχ : Differentiable ℝ χ) (hγ : Differentiable ℝ γ)
    (hi : IntervalIntegrable (chartPullback χ γ) volume a b) :
    chartIntegral χ γ a b = χ (γ b) - χ (γ a) := by
  unfold chartIntegral
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => chart_pullback_derivative χ γ hχ hγ t) hi

theorem chart_closed_loop (χ : E → ℝ) (γ : ℝ → E) (a b : ℝ)
    (hχ : Differentiable ℝ χ) (hγ : Differentiable ℝ γ)
    (hi : IntervalIntegrable (chartPullback χ γ) volume a b)
    (hl : γ b = γ a) :
    chartIntegral χ γ a b = 0 := by
  rw [chart_integral_exact χ γ a b hχ hγ hi, hl, sub_self]

theorem chart_charged_loop (χ : E → ℝ) (γ : ℝ → E) (a b ω : ℝ)
    (hχ : Differentiable ℝ χ) (hγ : Differentiable ℝ γ)
    (hi : IntervalIntegrable (chartPullback χ γ) volume a b)
    (hl : γ b = γ a) :
    chargedPhase ω (chartIntegral χ γ a b) = 1 := by
  rw [chart_closed_loop χ γ a b hχ hγ hi hl, chargedPhase_zero]

def chartPhase (χ : E → ℝ) (ω : ℝ) (x : E) : ℂ :=
  chargedPhase ω (χ x)

theorem chart_phase_transport (χ : E → ℝ) (γ : ℝ → E) (a b ω : ℝ)
    (hχ : Differentiable ℝ χ) (hγ : Differentiable ℝ γ)
    (hi : IntervalIntegrable (chartPullback χ γ) volume a b) :
    chargedPhase ω (chartIntegral χ γ a b) * chartPhase χ ω (γ a) =
      chartPhase χ ω (γ b) := by
  rw [chart_integral_exact χ γ a b hχ hγ hi]
  unfold chartPhase
  rw [← chargedPhase_add, sub_add_cancel]

theorem chart_phase_derivative (χ : E → ℝ) (γ : ℝ → E) (ω t : ℝ)
    (hχ : Differentiable ℝ χ) (hγ : Differentiable ℝ γ) :
    HasDerivAt (fun v => chartPhase χ ω (γ v))
      (Complex.I * ((ω * chartPullback χ γ t : ℝ) : ℂ) *
        chartPhase χ ω (γ t)) t := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((chart_pullback_derivative χ γ hχ hγ t).const_mul ω)
  have hd := hc.const_mul Complex.I
  convert hd.cexp using 1 <;>
    first | (funext x; simp [chartPhase,chargedPhase,Complex.ofRealCLM_apply,Function.comp_def] <;> ring) |
      (simp [chartPhase,chargedPhase,Complex.ofRealCLM_apply,Function.comp_def,mul_comm] <;> ring)

/-- The logarithmic derivative of the phase along the curve. -/
theorem chart_log_derivative (χ : E → ℝ) (γ : ℝ → E) (ω t : ℝ)
    (hχ : Differentiable ℝ χ) (hγ : Differentiable ℝ γ) :
    (chartPhase χ ω (γ t))⁻¹ *
      deriv (fun v => chartPhase χ ω (γ v)) t =
        Complex.I * ((ω * chartPullback χ γ t : ℝ) : ℂ) := by
  have hn : chartPhase χ ω (γ t) ≠ 0 := by
    unfold chartPhase chargedPhase
    exact Complex.exp_ne_zero _
  rw [(chart_phase_derivative χ γ ω t hχ hγ).deriv]
  field_simp [hn] <;> ring

/-- Local chart formula for a global phase obtained by path transport.
The input is the path-transport relation from the prior holonomy module;
the conclusion explicitly expresses the restriction in the exact gauge. -/
theorem chart_phase_local_form (χ : E → ℝ) (ω : ℝ) (h : E → ℂ)
    (x₀ : E) (γ : E → ℝ → E)
    (hχ : Differentiable ℝ χ)
    (hγ : ∀ x, Differentiable ℝ (γ x))
    (hstart : ∀ x, γ x 0 = x₀) (hend : ∀ x, γ x 1 = x)
    (hi : ∀ x, IntervalIntegrable (chartPullback χ (γ x)) volume 0 1)
    (htransport : ∀ x, h x = chargedPhase ω (chartIntegral χ (γ x) 0 1) * h x₀)
    (x : E) :
    h x = chargedPhase ω (χ x - χ x₀) * h x₀ := by
  rw [htransport x, chart_integral_exact χ (γ x) 0 1 hχ (hγ x) (hi x),
    hstart x, hend x]

end
end Manuscript13.MagneticChartHolonomy20261218

#print axioms Manuscript13.MagneticChartHolonomy20261218.chartPullback
#print axioms Manuscript13.MagneticChartHolonomy20261218.chartIntegral
#print axioms Manuscript13.MagneticChartHolonomy20261218.chart_pullback_derivative
#print axioms Manuscript13.MagneticChartHolonomy20261218.chart_integral_exact
#print axioms Manuscript13.MagneticChartHolonomy20261218.chart_closed_loop
#print axioms Manuscript13.MagneticChartHolonomy20261218.chart_charged_loop
#print axioms Manuscript13.MagneticChartHolonomy20261218.chartPhase
#print axioms Manuscript13.MagneticChartHolonomy20261218.chart_phase_transport
#print axioms Manuscript13.MagneticChartHolonomy20261218.chart_phase_derivative
#print axioms Manuscript13.MagneticChartHolonomy20261218.chart_log_derivative
#print axioms Manuscript13.MagneticChartHolonomy20261218.chart_phase_local_form
