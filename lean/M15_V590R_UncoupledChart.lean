import M15_V590R_ActualCubic

noncomputable section
set_option maxHeartbeats 600000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm

theorem uncoupled_sol_sigma (base : Profile) (σ : ℝ) (q : ℂ) (hq : 0 ≤ q.im) :
    sol 0 base σ 0 q hq = sol 0 base 0 0 q hq := by
  have he : Parametric.couplingWeight base σ 0 = Parametric.couplingWeight base 0 0 := by
    funext y
    simp [Parametric.couplingWeight]
  unfold sol
  rw [he]

theorem uncoupled_potential_sigma (base : Profile) (σ : ℝ) :
    Parametric.physicalPotential base σ 0 = Parametric.physicalPotential base 0 0 := by
  funext x
  simp [Parametric.physicalPotential]

theorem uncoupled_laplaceA_sigma (base : Profile) (σ : ℝ) (r : ℝ) :
    laplaceA base σ 0 r = laplaceA base 0 0 r := by
  simp only [laplaceA,rightData,uncoupled_sol_sigma]

theorem uncoupled_laplaceB_sigma (base : Profile) (σ : ℝ) (r : ℝ) :
    laplaceB base σ 0 r = laplaceB base 0 0 r := by
  simp only [laplaceB,momentumData,modulated,uncoupled_sol_sigma,uncoupled_potential_sigma]

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem uncoupled_chart_impedance {r : ℝ} (hr : 0 < r) :
    g.impedance 0 (thresholdChart r) = laplaceImpedance g.generator.scatteringProfile 0 0 r := by
  rw [impedance,g.chart_centerA 0 hr,g.chart_centerB 0 hr,uncoupled_laplaceA_sigma,uncoupled_laplaceB_sigma]
  rfl

def uncoupledA₀ := (laplaceA g.generator.scatteringProfile 0 0 0).re
def uncoupledI₀ := (thresholdI g.generator.scatteringProfile 0 0).re
def uncoupledA₁ : ℝ :=
  letI := moment2_finite _ g.profile_secondMoment
  (solutionDerivative g.generator.scatteringProfile 0 0 0).re

theorem uncoupled_chart_no_cubic_bound :
    ¬ ∃ M δ : ℝ, 0 < δ ∧ ∀ r > 0, r < δ →
      ((g.impedance 0 (thresholdChart r)-laplaceImpedance g.generator.scatteringProfile 0 0 0).re+
        r/(g.uncoupledA₀)^2-(-g.uncoupledI₀/(g.uncoupledA₀)^2+g.uncoupledA₁/(g.uncoupledA₀)^3)*r^2)/r^3 ≤ M := by
  obtain ⟨C,hC,hv⟩ := g.actual_tail_upper 0
  rw [uncoupled_potential_sigma] at hv
  intro h
  apply actual_uncoupled_impedance_no_cubic_bound g.generator g.profile_secondMoment C hC hv
  obtain ⟨M,δ,hδ,hM⟩ := h
  refine ⟨M,δ,hδ,fun r hr hrδ => ?_⟩
  have hh := hM r hr hrδ
  rw [g.uncoupled_chart_impedance hr] at hh
  exact hh

theorem uncoupled_chart_no_cubic_norm_bound :
    ¬ ∃ M δ : ℝ, 0 < δ ∧ ∀ r > 0, r < δ →
      ‖g.impedance 0 (thresholdChart r)-laplaceImpedance g.generator.scatteringProfile 0 0 0+
        (r:ℂ)/(g.uncoupledA₀:ℂ)^2-
        ((-g.uncoupledI₀/(g.uncoupledA₀)^2+g.uncoupledA₁/(g.uncoupledA₀)^3:ℝ):ℂ)*(r:ℂ)^2‖ ≤ M*r^3 := by
  rintro ⟨M,δ,hδ,h⟩
  apply g.uncoupled_chart_no_cubic_bound
  refine ⟨M,δ,hδ,fun r hr hrδ => ?_⟩
  apply (div_le_iff₀ (pow_pos hr 3)).mpr
  have h' := (Complex.re_le_norm _).trans (h r hr hrδ)
  simpa [Complex.add_re,Complex.sub_re,Complex.div_ofReal_re,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] using h'

end M15.Normalized.ComplexGeometry.LogGeometry
