import M15_Jost540_ParamPhase

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


local notation "H" => Ltwo potential.measure

def solutionVector (σ : ℝ) (z : ℂ) : H :=
  (MemLp.of_bound ((concrete_solution_meas potential) σ z).aestronglyMeasurable _
    (ae_of_all _ ((concrete_solution_bounded potential) σ z))).toLp ((concreteVolterraSolution potential) σ z)

theorem solutionVector_ae (σ : ℝ) (z : ℂ) :
    (fun x => (solutionVector potential) σ z x) =ᵐ[potential.measure] (concreteVolterraSolution potential) σ z :=
  MemLp.coeFn_toLp _

theorem solutionVector_equation (σ : ℝ) (z : ℂ) :
    (solutionVector potential) σ z = (constantVector potential) +
      ((concreteVolterraKernel potential) σ z).op potential.measure ((solutionVector potential) σ z) := by
  apply Lp.ext
  filter_upwards [(solutionVector_ae potential) σ z,
    (((concreteVolterraKernel potential) σ z).toL2 potential.measure).operator_ae ((solutionVector potential) σ z),
    Lp.coeFn_add (constantVector potential) (((concreteVolterraKernel potential) σ z).op potential.measure ((solutionVector potential) σ z)),
    (show (fun x => (constantVector potential) x) =ᵐ[potential.measure] fun _ => 1 from MemLp.coeFn_toLp _)] with x hx hv ha hc
  rw [hx,ha]
  simp only [Pi.add_apply,hc]
  change (concreteVolterraSolution potential) σ z x = 1 + ((concreteVolterraKernel potential) σ z).op potential.measure ((solutionVector potential) σ z) x
  rw [hv]
  unfold concreteVolterraSolution
  rw [volterraSolution_equation potential.measure _ ((couplingWeight_cont potential) σ z) _
    ((couplingWeight_norm potential) σ z) x]
  congr 1
  apply integral_congr_ae
  filter_upwards [(solutionVector_ae potential) σ z] with y hy
  change _ = gapKernel x y * (couplingWeight potential) σ z y * (solutionVector potential) σ z y
  rw [hy]
  rfl

theorem solutionVector_resolvent_equation (σ : ℝ) (z : ℂ) :
    (1 - ((concreteVolterraKernel potential) σ z).op potential.measure) ((solutionVector potential) σ z) =
      (constantVector potential) := by
  simp only [sub_apply,one_apply]
  conv_lhs => lhs; rw [(solutionVector_equation potential) σ z]
  abel

theorem rankKernel_solution (σ : ℝ) (z : ℂ) :
    ((rankKernel potential) σ z).op potential.measure ((solutionVector potential) σ z) =
      ((concreteAmplitude potential) σ z - 1) • (constantVector potential) := by
  apply Lp.ext
  filter_upwards [(((rankKernel potential) σ z).toL2 potential.measure).operator_ae ((solutionVector potential) σ z),
    Lp.coeFn_smul ((concreteAmplitude potential) σ z - 1) (constantVector potential),
    (show (fun x => (constantVector potential) x) =ᵐ[potential.measure] fun _ => 1 from MemLp.coeFn_toLp _)]
    with x hx h1 h2
  rw [hx,h1]
  simp only [Pi.smul_apply,smul_eq_mul,h2,mul_one]
  change (∫ y, (Complex.I/2)*(couplingWeight potential) σ z y*(solutionVector potential) σ z y ∂potential.measure) =
    (concreteAmplitude potential) σ z - 1
  unfold concreteAmplitude incomingAmplitude
  rw [add_sub_cancel_left]
  apply integral_congr_ae
  filter_upwards [(solutionVector_ae potential) σ z] with y hy
  rw [hy]
  rfl

theorem conjugated_pencil_solution (σ : ℝ) (z : ℂ) :
    (1 + (phaseOp potential) false * (potential.G * (couplingOp potential) σ z) * (phaseOp potential) true) ((solutionVector potential) σ z) =
      (concreteAmplitude potential) σ z • (constantVector potential) := by
  rw [phase_operator_decomposition]
  simp only [add_apply,one_apply,sub_apply,rankKernel_solution]
  have h := (solutionVector_resolvent_equation potential) σ z
  simp only [sub_apply,one_apply] at h
  rw [show (solutionVector potential) σ z + (((concreteAmplitude potential) σ z - 1) • (constantVector potential) -
    ((concreteVolterraKernel potential) σ z).op potential.measure ((solutionVector potential) σ z)) =
    ((solutionVector potential) σ z - ((concreteVolterraKernel potential) σ z).op potential.measure ((solutionVector potential) σ z)) +
      ((concreteAmplitude potential) σ z - 1) • (constantVector potential) by abel]
  rw [h,sub_smul,one_smul]
  abel


end M15.Jost522.Fredholm.Parametric
