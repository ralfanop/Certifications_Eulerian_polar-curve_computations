import M15_Jost540_ParamODE

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


theorem physicalPotential_even (σ : ℝ) (z : ℂ) (x : ℝ) :
    (physicalPotential potential) σ z (-x) = (physicalPotential potential) σ z x := by
  rw [physicalPotential,physicalPotential,potential.v_even,potential.W_even]

def leftJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := (rightJost potential) σ z (-x)

theorem leftJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt ((leftJost potential) σ z) (-deriv ((rightJost potential) σ z) (-x)) x := by
  have h := (rightJost_deriv potential) σ z (-x)
  rw [← h.deriv] at h
  convert h.scomp x (hasDerivAt_neg x) using 1
  simp

theorem leftJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv ((leftJost potential) σ z))
      (((physicalPotential potential) σ z x-1)*(leftJost potential) σ z x) x := by
  rw [show deriv ((leftJost potential) σ z) = fun y => -deriv ((rightJost potential) σ z) (-y) from
    funext fun y => ((leftJost_deriv potential) σ z y).deriv]
  convert (((rightJost_ode potential) σ z (-x)).scomp x (hasDerivAt_neg x)).neg using 1
  rw [physicalPotential_even]
  simp [leftJost]

def physicalWronskian (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (leftJost potential) σ z x * deriv ((rightJost potential) σ z) x -
    deriv ((leftJost potential) σ z) x * (rightJost potential) σ z x

theorem physicalWronskian_deriv_zero (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt ((physicalWronskian potential) σ z) 0 x := by
  have hr := (rightJost_deriv potential) σ z x
  rw [← hr.deriv] at hr
  have hl := (leftJost_deriv potential) σ z x
  rw [← hl.deriv] at hl
  convert (hl.mul ((rightJost_ode potential) σ z x)).sub (((leftJost_ode potential) σ z x).mul hr) using 1
  ring

theorem physicalWronskian_constant (σ : ℝ) (z : ℂ) :
    (physicalWronskian potential) σ z = fun _ => (physicalWronskian potential) σ z 0 := by
  refine eq_of_fderiv_eq (g := fun _ => (physicalWronskian potential) σ z 0)
    (fun x => ((physicalWronskian_deriv_zero potential) σ z x).differentiableAt)
    (differentiable_const _) ?_ (0:ℝ) rfl
  intro x
  rw [((physicalWronskian_deriv_zero potential) σ z x).hasFDerivAt.fderiv, fderiv_const]
  ext
  simp

theorem rightJost_modulated_deriv_top (σ : ℝ) (z : ℂ) :
    Tendsto (deriv ((concreteVolterraSolution potential) σ z)) atTop (𝓝 0) := by
  have he : deriv ((concreteVolterraSolution potential) σ z) =
      fun y => -rightModulated ((solutionSource potential) σ z) y :=
    funext fun y => ((concrete_solution_deriv potential) σ z y).deriv
  rw [he]
  simpa using (rightModulated_top _ ((solutionSource_integrable potential) σ z)).neg

theorem solution_incoming_combination (σ : ℝ) (z : ℂ) (x : ℝ) :
    2*Complex.I*(concreteVolterraSolution potential) σ z x + deriv ((concreteVolterraSolution potential) σ z) x =
      2*Complex.I - rightTail ((solutionSource potential) σ z) x := by
  rw [(concrete_solution_tails potential) σ z x,((concrete_solution_deriv potential) σ z x).deriv]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem concreteAmplitude_source (σ : ℝ) (z : ℂ) :
    (concreteAmplitude potential) σ z = 1 + (Complex.I/2)*(∫ y, (solutionSource potential) σ z y) := by
  rw [concrete_incoming_amplitude,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  unfold solutionSource physicalPotential
  ring

theorem physicalWronskian_incoming (σ : ℝ) (z : ℂ) (x : ℝ) :
    (physicalWronskian potential) σ z x =
      (concreteVolterraSolution potential) σ z x *
        (2*Complex.I - rightTail ((solutionSource potential) σ z) (-x)) +
      (concreteVolterraSolution potential) σ z (-x)*deriv ((concreteVolterraSolution potential) σ z) x := by
  unfold physicalWronskian
  rw [((leftJost_deriv potential) σ z x).deriv,((rightJost_deriv potential) σ z x).deriv,
    ((rightJost_deriv potential) σ z (-x)).deriv]
  unfold leftJost rightJost
  rw [← (solution_incoming_combination potential) σ z (-x)]
  calc
    _ = (expPhase Complex.I (-x)*expPhase Complex.I x)*
      ((concreteVolterraSolution potential) σ z x*(2*Complex.I*(concreteVolterraSolution potential) σ z (-x)+
       deriv ((concreteVolterraSolution potential) σ z) (-x)) +
       (concreteVolterraSolution potential) σ z (-x)*deriv ((concreteVolterraSolution potential) σ z) x) := by ring
    _ = _ := by rw [expPhase_opposite,one_mul]

theorem physicalWronskian_limit (σ : ℝ) (z : ℂ) :
    Tendsto ((physicalWronskian potential) σ z) atTop (𝓝 (2*Complex.I*(concreteAmplitude potential) σ z)) := by
  have h1 := ((concrete_solution_normalized potential) σ z).mul
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℂ)*Complex.I) atTop (𝓝 (2*Complex.I))).sub
      (rightTail_neg_top _ ((solutionSource_integrable potential) σ z)))
  have h2 : Tendsto (fun x => (concreteVolterraSolution potential) σ z (-x) *
      deriv ((concreteVolterraSolution potential) σ z) x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B := ∑' n : ℕ, ((1+‖(σ:ℂ)*z‖)*potential.measure.real univ)^n/(n.factorial:ℝ)
    have ht := (tendsto_zero_iff_norm_tendsto_zero.mp ((rightJost_modulated_deriv_top potential) σ z)).const_mul B
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun x => B*‖deriv ((concreteVolterraSolution potential) σ z) x‖) ?_ ?_
    · intro x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((concrete_solution_bounded potential) σ z (-x)) (norm_nonneg _)
    · simpa only [mul_zero] using ht
  have ht := h1.add h2
  simp only [one_mul,add_zero] at ht
  rw [concreteAmplitude_source]
  have he : 2*Complex.I*(1+(Complex.I/2)*(∫ y, (solutionSource potential) σ z y)) =
      2*Complex.I - ∫ y, (solutionSource potential) σ z y := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he]
  exact ht.congr fun x => ((physicalWronskian_incoming potential) σ z x).symm

theorem physicalWronskian_eq_amplitude (σ : ℝ) (z : ℂ) (x : ℝ) :
    (physicalWronskian potential) σ z x = 2*Complex.I*(concreteAmplitude potential) σ z := by
  have h := (physicalWronskian_limit potential) σ z
  rw [physicalWronskian_constant] at h ⊢
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem concrete_minor_eq_jost_data (σ : ℝ) (z : ℂ) :
    (concreteMinorDet potential) σ z = (rightJost potential) σ z 0 * deriv ((rightJost potential) σ z) 0 / Complex.I := by
  rw [concrete_integral_minor_jost_pais]
  have h := (physicalWronskian_eq_amplitude potential) σ z 0
  unfold physicalWronskian at h
  rw [((leftJost_deriv potential) σ z 0).deriv] at h
  simp only [leftJost,neg_zero] at h
  apply (eq_div_iff Complex.I_ne_zero).mpr
  linear_combination -h/2


end M15.Jost522.Fredholm.Parametric
