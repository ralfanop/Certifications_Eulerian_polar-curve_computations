import M15_Jost540_ParamPais

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


theorem concrete_solution_bounded (σ : ℝ) (z : ℂ) (x : ℝ) :
    ‖(concreteVolterraSolution potential) σ z x‖ ≤
      ∑' n : ℕ, ((1+‖(σ:ℂ)*z‖)*potential.measure.real univ)^n/(n.factorial : ℝ) :=
  volterraSolution_bound potential.measure _ ((couplingWeight_cont potential) σ z) _ ((couplingWeight_norm potential) σ z) x

theorem concrete_solution_meas (σ : ℝ) (z : ℂ) :
    StronglyMeasurable ((concreteVolterraSolution potential) σ z) :=
  volterraSolution_meas potential.measure _ ((couplingWeight_cont potential) σ z) _ ((couplingWeight_norm potential) σ z)

theorem concrete_solution_normalized (σ : ℝ) (z : ℂ) :
    Tendsto ((concreteVolterraSolution potential) σ z) atTop (𝓝 1) :=
  volterraSolution_normalized potential.measure _ ((couplingWeight_cont potential) σ z) _ ((couplingWeight_norm potential) σ z)

theorem concrete_solution_unique (σ : ℝ) (z : ℂ) (g : ℝ → ℂ)
    (hg : StronglyMeasurable g) (K : ℝ) (hK : ∀ y, ‖g y‖ ≤ K)
    (he : ∀ x, g x = 1 + ∫ y, gapKernel x y *
      ((potential.v y : ℂ)-(σ:ℂ)*z*(potential.W y:ℂ))*g y) : g = (concreteVolterraSolution potential) σ z := by
  apply solution_unique potential.measure _ ((couplingWeight_cont potential) σ z) _ ((couplingWeight_norm potential) σ z) g hg K hK
  intro x
  rw [he x]
  congr 1
  calc
    _ = ∫ y, ((potential.v y : ℂ)-(σ:ℂ)*z*(potential.W y:ℂ))*(gapKernel x y*g y) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = ∫ y, (couplingWeight potential) σ z y * (gapKernel x y*g y) ∂potential.measure :=
      ((coupling_integral_density potential) σ z _).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring


end M15.Jost522.Fredholm.Parametric
