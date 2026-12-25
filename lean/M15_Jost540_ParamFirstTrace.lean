import M15_Jost540_ParamSolution

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


theorem concrete_weighted_first_trace {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) :
    (∑' j, ⟪e j,(potential.G * (couplingOp potential) σ z) (e j)⟫_ℂ) =
      ∫ x, freeGreen x x * (couplingWeight potential) σ z x ∂potential.measure :=
  weighted_outgoing_trace potential.measure potential.measure_firstMoment ((couplingWeight potential) σ z)
    ((couplingWeight_cont potential) σ z).stronglyMeasurable (1+‖(σ:ℂ)*z‖) ((couplingWeight_norm potential) σ z) e

theorem concrete_first_minor_trace {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) :
    (∑' j, ⟪e j,(potential.G * (couplingOp potential) σ z) (e j)⟫_ℂ) =
      fullFredholmTerm 0 potential.measure ((couplingWeight potential) σ z) := by
  rw [concrete_weighted_first_trace, fullFredholmTerm_first]

theorem concrete_first_trace_lebesgue {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) :
    (∑' j, ⟪e j,(potential.G * (couplingOp potential) σ z) (e j)⟫_ℂ) =
      ∫ x, (Complex.I/2)*((potential.v x:ℂ)-(σ:ℂ)*z*(potential.W x:ℂ)) := by
  rw [concrete_weighted_first_trace, Profile.measure, integral_withDensity_eq_integral_toReal_smul
    potential.density_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (show 0 ≤ potential.density x from (potential.density_pos x).le),
    Complex.real_smul,freeGreen,waveKernel_diag,mul_one]
  calc
    _ = (Complex.I/2)*((couplingWeight potential) σ z x*(potential.density x:ℂ)) := by ring
    _ = _ := by rw [couplingWeight_density]


end M15.Jost522.Fredholm.Parametric
