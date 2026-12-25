import M15_Jost540_ParamWronskian

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


def localIncoming (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  1 + (Complex.I/2)*rightTail ((solutionSource potential) σ z) x

def localReflected (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  -(Complex.I/2)*rightTail (fun y => expPhase (2*Complex.I) y*(solutionSource potential) σ z y) x

def reflectedAmplitude (σ : ℝ) (z : ℂ) : ℂ :=
  -(Complex.I/2)*(∫ y, expPhase (2*Complex.I) y * (solutionSource potential) σ z y)

theorem localIncoming_left (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => (localIncoming potential) σ z (-x)) atTop (𝓝 ((concreteAmplitude potential) σ z)) := by
  rw [concreteAmplitude_source]
  exact tendsto_const_nhds.add ((rightTail_neg_top _ ((solutionSource_integrable potential) σ z)).const_mul _)

theorem localReflected_left (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => (localReflected potential) σ z (-x)) atTop (𝓝 ((reflectedAmplitude potential) σ z)) :=
  (rightTail_neg_top _ (modulated_integrable _ ((solutionSource_integrable potential) σ z))).const_mul _

theorem localIncoming_right (σ : ℝ) (z : ℂ) :
    Tendsto ((localIncoming potential) σ z) atTop (𝓝 1) := by
  simpa only [mul_zero,add_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℂ)) atTop (𝓝 1)).add
    ((rightTail_top _ ((solutionSource_integrable potential) σ z)).const_mul (Complex.I/2))

theorem localReflected_right (σ : ℝ) (z : ℂ) :
    Tendsto ((localReflected potential) σ z) atTop (𝓝 0) := by
  simpa only [mul_zero] using (rightTail_top _ (modulated_integrable _ ((solutionSource_integrable potential) σ z))).const_mul (-(Complex.I/2))

theorem expPhase_product (a b : ℂ) (x : ℝ) :
    expPhase a x * expPhase b x = expPhase (a+b) x := by
  unfold expPhase
  rw [← Complex.exp_add,add_mul]

theorem rightJost_plane_decomposition (σ : ℝ) (z : ℂ) (x : ℝ) :
    (rightJost potential) σ z x =
      expPhase Complex.I x * (localIncoming potential) σ z x + expPhase (-Complex.I) x * (localReflected potential) σ z x := by
  unfold rightJost localIncoming localReflected
  rw [(concrete_solution_tails potential) σ z x]
  unfold rightModulated
  have he : expPhase Complex.I x * expPhase (-2*Complex.I) x = expPhase (-Complex.I) x := by
    rw [expPhase_product,show Complex.I + -2*Complex.I = -Complex.I by ring]
  calc
    _ = expPhase Complex.I x*(1+(Complex.I/2)*rightTail ((solutionSource potential) σ z) x) +
      (expPhase Complex.I x*expPhase (-2*Complex.I) x)*(-(Complex.I/2)*
        rightTail (fun y => expPhase (2*Complex.I) y*(solutionSource potential) σ z y) x) := by ring
    _ = _ := by rw [he]

theorem rightJost_deriv_plane_decomposition (σ : ℝ) (z : ℂ) (x : ℝ) :
    deriv ((rightJost potential) σ z) x = Complex.I *
      (expPhase Complex.I x * (localIncoming potential) σ z x - expPhase (-Complex.I) x * (localReflected potential) σ z x) := by
  rw [((rightJost_deriv potential) σ z x).deriv,((concrete_solution_deriv potential) σ z x).deriv,
    (concrete_solution_tails potential) σ z x]
  unfold localIncoming localReflected rightModulated
  have he : expPhase Complex.I x * expPhase (-2*Complex.I) x = expPhase (-Complex.I) x := by
    rw [expPhase_product,show Complex.I + -2*Complex.I = -Complex.I by ring]
  rw [← he]
  ring_nf
  rw [Complex.I_sq]
  ring

def baseCurrent (σ : ℝ) (z : ℂ) (x : ℝ) : ℝ :=
  (conj ((rightJost potential) σ z x) * deriv ((rightJost potential) σ z) x).im

theorem physicalPotential_real (σ d x : ℝ) :
    ((physicalPotential potential) σ (d:ℂ) x).im = 0 := by
  simp [physicalPotential,Complex.mul_im]

theorem baseCurrent_deriv_zero (σ d x : ℝ) :
    HasDerivAt ((baseCurrent potential) σ (d:ℂ)) 0 x := by
  have h := (rightJost_deriv potential) σ (d:ℂ) x
  rw [← h.deriv] at h
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x h
  have hp := hc.mul ((rightJost_ode potential) σ (d:ℂ) x)
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hp
  convert hi using 1
  change 0 = (conj (deriv ((rightJost potential) σ (d:ℂ)) x) * deriv ((rightJost potential) σ (d:ℂ)) x + conj ((rightJost potential) σ (d:ℂ) x) * (((physicalPotential potential) σ (d:ℂ) x - 1) * (rightJost potential) σ (d:ℂ) x)).im
  rw [Complex.add_im]
  have hu := (physicalPotential_real potential) σ d x
  simp only [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,hu]
  ring

theorem baseCurrent_const (σ d : ℝ) :
    (baseCurrent potential) σ (d:ℂ) = fun _ => (baseCurrent potential) σ (d:ℂ) 0 := by
  refine eq_of_fderiv_eq (g := fun _ => (baseCurrent potential) σ (d:ℂ) 0)
    (fun x => ((baseCurrent_deriv_zero potential) σ d x).differentiableAt)
    (differentiable_const _) ?_ (0:ℝ) rfl
  intro x
  rw [((baseCurrent_deriv_zero potential) σ d x).hasFDerivAt.fderiv,fderiv_const]
  ext
  simp

theorem plane_current_algebra (a b : ℂ) :
    (conj (a+b)*(Complex.I*(a-b))).im = Complex.normSq a - Complex.normSq b := by
  simp only [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.I_re,Complex.I_im,Complex.normSq_apply]
  ring

theorem expPhase_unit_normSq (x : ℝ) :
    Complex.normSq (expPhase Complex.I x) = 1 ∧ Complex.normSq (expPhase (-Complex.I) x) = 1 := by
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have h1 := expPhase_imag_norm 1 x
  have h2 := expPhase_imag_norm (-1) x
  simp only [Complex.ofReal_one,one_mul] at h1
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] at h2
  rw [h1,h2]
  norm_num

theorem baseCurrent_coefficients (σ : ℝ) (z : ℂ) (x : ℝ) :
    (baseCurrent potential) σ z x = Complex.normSq ((localIncoming potential) σ z x) - Complex.normSq ((localReflected potential) σ z x) := by
  unfold baseCurrent
  rw [rightJost_plane_decomposition,rightJost_deriv_plane_decomposition,plane_current_algebra,
    Complex.normSq_mul,Complex.normSq_mul,(expPhase_unit_normSq x).1,(expPhase_unit_normSq x).2,
    one_mul,one_mul]

theorem baseCurrent_right_limit (σ : ℝ) (z : ℂ) :
    Tendsto ((baseCurrent potential) σ z) atTop (𝓝 1) := by
  have hn : Continuous (Complex.normSq : ℂ → ℝ) := by
    rw [show (Complex.normSq : ℂ → ℝ) = (fun z : ℂ => ‖z‖^2) from funext Complex.normSq_eq_norm_sq]
    fun_prop
  have h1 := (hn.continuousAt.tendsto.comp ((localIncoming_right potential) σ z)).sub
    (hn.continuousAt.tendsto.comp ((localReflected_right potential) σ z))
  simpa only [Complex.normSq_one,Complex.normSq_zero,sub_zero] using
    h1.congr fun x => ((baseCurrent_coefficients potential) σ z x).symm

theorem baseCurrent_left_limit (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => (baseCurrent potential) σ z (-x)) atTop
      (𝓝 (Complex.normSq ((concreteAmplitude potential) σ z) - Complex.normSq ((reflectedAmplitude potential) σ z))) := by
  have hn : Continuous (Complex.normSq : ℂ → ℝ) := by
    rw [show (Complex.normSq : ℂ → ℝ) = (fun z : ℂ => ‖z‖^2) from funext Complex.normSq_eq_norm_sq]
    fun_prop
  exact ((hn.continuousAt.tendsto.comp ((localIncoming_left potential) σ z)).sub
    (hn.continuousAt.tendsto.comp ((localReflected_left potential) σ z))).congr
      fun x => ((baseCurrent_coefficients potential) σ z (-x)).symm

theorem real_flux_identity (σ d : ℝ) :
    Complex.normSq ((concreteAmplitude potential) σ (d:ℂ)) -
      Complex.normSq ((reflectedAmplitude potential) σ (d:ℂ)) = 1 := by
  have h1 := (baseCurrent_right_limit potential) σ (d:ℂ)
  have h2 := (baseCurrent_left_limit potential) σ (d:ℂ)
  rw [(baseCurrent_const potential) σ d] at h1 h2
  exact tendsto_nhds_unique h2 h1

theorem real_incoming_nonzero (σ d : ℝ) : (concreteAmplitude potential) σ (d:ℂ) ≠ 0 := by
  intro h
  have hflux := (real_flux_identity potential) σ d
  rw [h,Complex.normSq_zero] at hflux
  linarith [Complex.normSq_nonneg ((reflectedAmplitude potential) σ (d:ℂ))]

def transmissionAmplitude (σ d : ℝ) : ℂ := ((concreteAmplitude potential) σ (d:ℂ))⁻¹

def transmissionFlux (σ d : ℝ) : ℝ := Complex.normSq ((transmissionAmplitude potential) σ d)

theorem transmission_normalizes_incoming (σ d : ℝ) :
    (transmissionAmplitude potential) σ d * (concreteAmplitude potential) σ (d:ℂ) = 1 :=
  inv_mul_cancel₀ ((real_incoming_nonzero potential) σ d)

theorem transmission_Wronskian (σ d x : ℝ) :
    (transmissionAmplitude potential) σ d = 2*Complex.I / (physicalWronskian potential) σ (d:ℂ) x := by
  unfold transmissionAmplitude
  rw [physicalWronskian_eq_amplitude]
  have h := (real_incoming_nonzero potential) σ d
  field_simp [h,Complex.I_ne_zero]

theorem transmission_minor_flux (σ d : ℝ) :
    (transmissionFlux potential) σ d = (Complex.normSq ((concreteMinorDet potential) σ (d:ℂ)))⁻¹ := by
  rw [concrete_integral_minor_jost_pais]
  unfold transmissionFlux transmissionAmplitude
  exact Complex.normSq_inv _


end M15.Jost522.Fredholm.Parametric
