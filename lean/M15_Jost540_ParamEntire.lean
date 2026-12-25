import M15_Jost540_ParamFirstTrace

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


theorem concrete_minor_det_entire (σ : ℝ) : Differentiable ℂ ((concreteMinorDet potential) σ) := by
  have he (z : ℂ) : (couplingWeight potential) σ z = fun y => (potential.mv y:ℂ) +
      (-((σ:ℂ)*(potential.mw y:ℂ)))*z := by
    funext y
    unfold couplingWeight
    ring
  rw [show (concreteMinorDet potential) σ = fun z => minorDet potential.measure
      (fun y => (potential.mv y:ℂ) + (-((σ:ℂ)*(potential.mw y:ℂ)))*z) from
    funext fun z => by unfold concreteMinorDet; rw [he] ]
  have hmv : Continuous potential.mv :=
    potential.v_cont.div (potential.v_cont.add potential.W_cont) (fun x => (potential.density_pos x).ne')
  have hmw : Continuous potential.mw :=
    potential.W_cont.div (potential.v_cont.add potential.W_cont) (fun x => (potential.density_pos x).ne')
  refine affine_minor_det_entire potential.measure _ _ (Complex.continuous_ofReal.comp hmv)
    ((continuous_const.mul (Complex.continuous_ofReal.comp hmw)).neg)
    1 ‖(σ:ℂ)‖ ?_ ?_
  · intro x
    rw [Complex.norm_real,Real.norm_of_nonneg (potential.mv_nonneg x)]
    exact potential.mv_le_one x
  · intro x
    rw [norm_neg,norm_mul,Complex.norm_real (potential.mw x),Real.norm_of_nonneg (potential.mw_nonneg x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (potential.mw_le_one x)

theorem concrete_incoming_amplitude_entire (σ : ℝ) :
    Differentiable ℂ ((concreteAmplitude potential) σ) := by
  rw [← show (concreteMinorDet potential) σ = (concreteAmplitude potential) σ from
    funext ((concrete_integral_minor_jost_pais potential) σ)]
  exact (concrete_minor_det_entire potential) σ


end M15.Jost522.Fredholm.Parametric
