import M15_Jost540_ParamVector

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


def physicalPotential (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (potential.v x:ℂ)-(σ:ℂ)*z*(potential.W x:ℂ)

def solutionSource (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (physicalPotential potential) σ z x * (concreteVolterraSolution potential) σ z x

theorem physicalPotential_cont (σ : ℝ) (z : ℂ) : Continuous ((physicalPotential potential) σ z) :=
  (Complex.continuous_ofReal.comp potential.v_cont).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp potential.W_cont))

theorem solutionSource_integrable (σ : ℝ) (z : ℂ) : Integrable ((solutionSource potential) σ z) := by
  let C := 1+‖(σ:ℂ)*z‖
  let B := ∑' n : ℕ, (C*potential.measure.real univ)^n/(n.factorial:ℝ)
  apply (potential.density_integrable.const_mul (C*B)).mono'
  · exact (((physicalPotential_cont potential) σ z).stronglyMeasurable.mul
      ((concrete_solution_meas potential) σ z)).aestronglyMeasurable
  · filter_upwards [] with x
    have hd : 0 ≤ potential.v x+potential.W x := add_nonneg (potential.v_nonneg x) (potential.W_nonneg x)
    have hb : ‖(concreteVolterraSolution potential) σ z x‖ ≤ B := (concrete_solution_bounded potential) σ z x
    have hu : ‖(physicalPotential potential) σ z x‖ ≤ C*(potential.v x+potential.W x) := by
      change ‖(physicalPotential potential) σ z x‖ ≤ C*potential.density x
      rw [show (physicalPotential potential) σ z x = (couplingWeight potential) σ z x*(potential.density x:ℂ) from
        ((couplingWeight_density potential) σ z x).symm,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ potential.density x from (potential.density_pos x).le)]
      exact mul_le_mul_of_nonneg_right ((couplingWeight_norm potential) σ z x) (potential.density_pos x).le
    rw [solutionSource,norm_mul]
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ ≤ (C*(potential.v x+potential.W x))*B := mul_le_mul hu hb (norm_nonneg _) (mul_nonneg hC0 hd)
      _ = _ := by ring

theorem concrete_solution_tails (σ : ℝ) (z : ℂ) (x : ℝ) :
    (concreteVolterraSolution potential) σ z x = 1 + (Complex.I/2) *
      (rightTail ((solutionSource potential) σ z) x - rightModulated ((solutionSource potential) σ z) x) := by
  rw [concrete_volterra_equation]
  congr 1
  rw [← gap_integral_tails _ ((solutionSource_integrable potential) σ z)]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold solutionSource physicalPotential
  ring

theorem concrete_solution_cont (σ : ℝ) (z : ℂ) :
    Continuous ((concreteVolterraSolution potential) σ z) := by
  have he := funext ((concrete_solution_tails potential) σ z)
  rw [he]
  exact continuous_const.add (continuous_const.mul
    ((rightTail_cont _ ((solutionSource_integrable potential) σ z)).sub
      (rightModulated_cont _ ((solutionSource_integrable potential) σ z))))

theorem solutionSource_cont (σ : ℝ) (z : ℂ) : Continuous ((solutionSource potential) σ z) :=
  ((physicalPotential_cont potential) σ z).mul ((concrete_solution_cont potential) σ z)

theorem concrete_solution_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt ((concreteVolterraSolution potential) σ z) (-rightModulated ((solutionSource potential) σ z) x) x := by
  rw [funext ((concrete_solution_tails potential) σ z)]
  have hA := rightTail_deriv _ ((solutionSource_integrable potential) σ z) ((solutionSource_cont potential) σ z) x
  have hB := rightModulated_deriv _ ((solutionSource_integrable potential) σ z) ((solutionSource_cont potential) σ z) x
  convert (hasDerivAt_const x (1:ℂ)).add ((hA.sub hB).const_mul (Complex.I/2)) using 1
  ring_nf
  rw [Complex.I_sq]
  ring

theorem concrete_solution_second_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv ((concreteVolterraSolution potential) σ z))
      ((solutionSource potential) σ z x - 2*Complex.I*deriv ((concreteVolterraSolution potential) σ z) x) x := by
  have he : deriv ((concreteVolterraSolution potential) σ z) = fun y => -rightModulated ((solutionSource potential) σ z) y :=
    funext fun y => ((concrete_solution_deriv potential) σ z y).deriv
  rw [he]
  convert (rightModulated_deriv _ ((solutionSource_integrable potential) σ z) ((solutionSource_cont potential) σ z) x).neg using 1
  ring

def rightJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  expPhase Complex.I x * (concreteVolterraSolution potential) σ z x

theorem rightJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt ((rightJost potential) σ z) (expPhase Complex.I x *
      (Complex.I*(concreteVolterraSolution potential) σ z x + deriv ((concreteVolterraSolution potential) σ z) x)) x := by
  have hm := (concrete_solution_deriv potential) σ z x
  rw [← hm.deriv] at hm
  convert (expPhase_deriv Complex.I x).mul hm using 1
  ring

theorem rightJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv ((rightJost potential) σ z))
      (((physicalPotential potential) σ z x - 1)*(rightJost potential) σ z x) x := by
  rw [show deriv ((rightJost potential) σ z) = fun y => expPhase Complex.I y *
    (Complex.I*(concreteVolterraSolution potential) σ z y+deriv ((concreteVolterraSolution potential) σ z) y) from
    funext fun y => ((rightJost_deriv potential) σ z y).deriv]
  have hm := (concrete_solution_deriv potential) σ z x
  rw [← hm.deriv] at hm
  have h2 := (concrete_solution_second_deriv potential) σ z x
  convert (expPhase_deriv Complex.I x).mul ((hm.const_mul Complex.I).add h2) using 1
  unfold rightJost solutionSource
  linear_combination (-expPhase Complex.I x * (concreteVolterraSolution potential) σ z x) * Complex.I_mul_I


end M15.Jost522.Fredholm.Parametric
