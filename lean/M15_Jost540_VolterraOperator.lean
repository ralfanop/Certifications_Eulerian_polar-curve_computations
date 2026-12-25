import M15_Jost540_PhaseOperator

/-! The already constructed bounded Volterra solution is an actual L²
vector solving the operator equation, and its incoming amplitude is the
rank-one correction. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Eulerian

local notation "H" => Ltwo potential.measure

def solutionVector (σ : ℝ) (z : ℂ) : H :=
  (MemLp.of_bound (concrete_solution_meas σ z).aestronglyMeasurable _
    (ae_of_all _ (concrete_solution_bounded σ z))).toLp (concreteVolterraSolution σ z)

theorem solutionVector_ae (σ : ℝ) (z : ℂ) :
    (fun x => solutionVector σ z x) =ᵐ[potential.measure] concreteVolterraSolution σ z :=
  MemLp.coeFn_toLp _

theorem solutionVector_equation (σ : ℝ) (z : ℂ) :
    solutionVector σ z = constantVector +
      (concreteVolterraKernel σ z).op potential.measure (solutionVector σ z) := by
  apply Lp.ext
  filter_upwards [solutionVector_ae σ z,
    ((concreteVolterraKernel σ z).toL2 potential.measure).operator_ae (solutionVector σ z),
    Lp.coeFn_add constantVector ((concreteVolterraKernel σ z).op potential.measure (solutionVector σ z)),
    (show (fun x => constantVector x) =ᵐ[potential.measure] fun _ => 1 from MemLp.coeFn_toLp _)] with x hx hv ha hc
  rw [hx,ha]
  simp only [Pi.add_apply,hc]
  change concreteVolterraSolution σ z x = 1 + (concreteVolterraKernel σ z).op potential.measure (solutionVector σ z) x
  rw [hv]
  unfold concreteVolterraSolution
  rw [volterraSolution_equation potential.measure _ (couplingWeight_cont σ z) _
    (couplingWeight_norm σ z) x]
  congr 1
  apply integral_congr_ae
  filter_upwards [solutionVector_ae σ z] with y hy
  change _ = gapKernel x y * couplingWeight σ z y * solutionVector σ z y
  rw [hy]
  rfl

theorem solutionVector_resolvent_equation (σ : ℝ) (z : ℂ) :
    (1 - (concreteVolterraKernel σ z).op potential.measure) (solutionVector σ z) =
      constantVector := by
  simp only [sub_apply,one_apply]
  conv_lhs => lhs; rw [solutionVector_equation σ z]
  abel

theorem rankKernel_solution (σ : ℝ) (z : ℂ) :
    (rankKernel σ z).op potential.measure (solutionVector σ z) =
      (concreteAmplitude σ z - 1) • constantVector := by
  apply Lp.ext
  filter_upwards [((rankKernel σ z).toL2 potential.measure).operator_ae (solutionVector σ z),
    Lp.coeFn_smul (concreteAmplitude σ z - 1) constantVector,
    (show (fun x => constantVector x) =ᵐ[potential.measure] fun _ => 1 from MemLp.coeFn_toLp _)]
    with x hx h1 h2
  rw [hx,h1]
  simp only [Pi.smul_apply,smul_eq_mul,h2,mul_one]
  change (∫ y, (Complex.I/2)*couplingWeight σ z y*solutionVector σ z y ∂potential.measure) =
    concreteAmplitude σ z - 1
  unfold concreteAmplitude incomingAmplitude
  rw [add_sub_cancel_left]
  apply integral_congr_ae
  filter_upwards [solutionVector_ae σ z] with y hy
  rw [hy]
  rfl

theorem conjugated_pencil_solution (σ : ℝ) (z : ℂ) :
    (1 + phaseOp false * (potential.G * couplingOp σ z) * phaseOp true) (solutionVector σ z) =
      concreteAmplitude σ z • constantVector := by
  rw [phase_operator_decomposition]
  simp only [add_apply,one_apply,sub_apply,rankKernel_solution]
  have h := solutionVector_resolvent_equation σ z
  simp only [sub_apply,one_apply] at h
  rw [show solutionVector σ z + ((concreteAmplitude σ z - 1) • constantVector -
    (concreteVolterraKernel σ z).op potential.measure (solutionVector σ z)) =
    (solutionVector σ z - (concreteVolterraKernel σ z).op potential.measure (solutionVector σ z)) +
      (concreteAmplitude σ z - 1) • constantVector by abel]
  rw [h,sub_smul,one_smul]
  abel

end M15.Jost522.Fredholm.Eulerian
