import M15_Jost540_ParamDet
import M15_Jost540_ParamFrequencyProfile

/-! The complete determinant and scattering bridge for every positive real
wave number. The profile at s=q*x is rescaled by q^(-2). The q-dependent
kernel and Volterra equation below are in the original physical coordinate. -/
noncomputable section
set_option maxHeartbeats 250000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric

variable (q : ℝ) (hq : 0 < q)

local notation "P" => frequencyProfile q hq
local notation "H" => Ltwo (Profile.measure P)

def freeGreenQ (x y : ℝ) : ℂ := freeGreen (q*x) (q*y)/(q:ℂ)
def gapKernelQ (x y : ℝ) : ℂ := gapKernel (q*x) (q*y)/(q:ℂ)

include hq in
theorem freeGreenQ_exact (x y : ℝ) :
    freeGreenQ q x y = Complex.I / (2*(q:ℂ)) *
      Complex.exp (Complex.I*(q:ℂ)*((|x-y|:ℝ):ℂ)) := by
  unfold freeGreenQ freeGreen waveKernel
  rw [← mul_sub,abs_mul,abs_of_pos hq]
  push_cast
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show Complex.I / (2*(q:ℂ)) = (Complex.I/2)/(q:ℂ) by field_simp]
  ring

include hq in
theorem gapKernelQ_below (x y : ℝ) (h : y ≤ x) :
    gapKernelQ q x y = 0 := by
  rw [gapKernelQ,gapKernel_below (mul_le_mul_of_nonneg_left h hq.le),zero_div]

include hq in
theorem gapKernelQ_above (x y : ℝ) (h : x ≤ y) :
    gapKernelQ q x y = Complex.I/(2*(q:ℂ)) *
      (1-Complex.exp (2*Complex.I*(q:ℂ)*((y-x:ℝ):ℂ))) := by
  rw [gapKernelQ,gapKernel_above (mul_le_mul_of_nonneg_left h hq.le),← mul_sub]
  push_cast
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show Complex.I / (2*(q:ℂ)) = (Complex.I/2)/(q:ℂ) by field_simp]
  ring

theorem scaled_physicalPotential_at (σ : ℝ) (z : ℂ) (x : ℝ) :
    physicalPotential P σ z (q*x) = Eulerian.physicalPotential σ z x/(q:ℂ)^2 := by
  unfold physicalPotential Eulerian.physicalPotential
  rw [frequencyProfile_v_at,frequencyProfile_W_at]
  push_cast
  ring

def frequencySolution (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  concreteVolterraSolution P σ z (q*x)

def frequencyRightJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := rightJost P σ z (q*x)

def frequencyLeftJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := leftJost P σ z (q*x)

def frequencyDet (σ : ℝ) (z : ℂ) : ℂ := concreteMinorDet P σ z

def frequencyAmplitude (σ : ℝ) (z : ℂ) : ℂ := concreteAmplitude P σ z

def frequencyReflected (σ : ℝ) (z : ℂ) : ℂ := reflectedAmplitude P σ z

def frequencyTransmission (σ d : ℝ) : ℂ := transmissionAmplitude P σ d

def frequencyFlux (σ d : ℝ) : ℝ := transmissionFlux P σ d

def frequencyOperator (σ : ℝ) (z : ℂ) : H →L[ℂ] H := (frequencyProfile q hq).G * couplingOp P σ z

theorem frequencyOperator_nuclear (σ : ℝ) (z : ℂ) :
    M15.Fredholm.Nuclear (frequencyOperator q hq σ z) := (frequencyProfile q hq).G_astra_nuclear.right _

theorem frequencyDet_entire (σ : ℝ) :
    Differentiable ℂ (frequencyDet q hq σ) := concrete_minor_det_entire P σ

theorem frequencyDet_amplitude (σ : ℝ) (z : ℂ) :
    frequencyDet q hq σ z = frequencyAmplitude q hq σ z :=
  concrete_integral_minor_jost_pais P σ z

theorem frequencyDet_full_minors (σ : ℝ) (z : ℂ) :
    frequencyDet q hq σ z = 1 + ∑' n : ℕ,
      fullFredholmTerm n (frequencyProfile q hq).measure (couplingWeight P σ z) := rfl

theorem frequencyDet_norm_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖fullFredholmTerm n (frequencyProfile q hq).measure (couplingWeight P σ z)‖) :=
  concreteMinor_norm_summable P σ z

theorem frequencyDet_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) :
    (fun t : ℂ => M15.Fredholm.absoluteDet e (-(t • frequencyOperator q hq σ z))) =ᶠ[𝓝 0]
      scaledMinorDet P σ z := concrete_det_germ_eq_scaled_minor P e σ z

theorem frequencyDet_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ)
    (D : ℂ → ℂ) (hD : Differentiable ℂ D)
    (hg : D =ᶠ[𝓝 0] (fun t : ℂ => M15.Fredholm.absoluteDet e (-(t • frequencyOperator q hq σ z)))) :
    D 1 = frequencyDet q hq σ z := by
  rw [concrete_determinant_unique_entire P e σ z D hD hg, scaledMinorDet_one]
  rfl

theorem frequencySolution_volterra (σ : ℝ) (z : ℂ) (x : ℝ) :
    frequencySolution q hq σ z x = 1 + ∫ y, gapKernelQ q x y *
      Eulerian.physicalPotential σ z y * frequencySolution q hq σ z y := by
  unfold frequencySolution
  rw [concrete_volterra_equation P]
  congr 1
  let g : ℝ → ℂ := fun s => gapKernel (q*x) s * physicalPotential P σ z s *
    concreteVolterraSolution P σ z s
  have he : (∫ s, g s) = (q:ℂ)*(∫ y, g (q*y)) := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hq),Complex.real_smul]
    push_cast
    have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hn]
  calc
    _ = ∫ s, g s := rfl
    _ = _ := he
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      unfold g gapKernelQ
      rw [scaled_physicalPotential_at q hq]
      have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring

theorem frequencyAmplitude_integral (σ : ℝ) (z : ℂ) :
    frequencyAmplitude q hq σ z = 1 + ∫ y,
      (Complex.I/(2*(q:ℂ)))*Eulerian.physicalPotential σ z y * frequencySolution q hq σ z y := by
  unfold frequencyAmplitude
  rw [concrete_incoming_amplitude P]
  congr 1
  let g : ℝ → ℂ := fun s => (Complex.I/2)*physicalPotential P σ z s*
    concreteVolterraSolution P σ z s
  have he : (∫ s, g s) = (q:ℂ)*(∫ y, g (q*y)) := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hq),Complex.real_smul]
    push_cast
    have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hn]
  calc
    _ = ∫ s, g s := rfl
    _ = _ := he
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      unfold g frequencySolution
      rw [scaled_physicalPotential_at q hq]
      have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring

theorem frequencyRightJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (frequencyRightJost q hq σ z) ((q:ℂ)*deriv (rightJost P σ z) (q*x)) x := by
  have h := rightJost_deriv P σ z (q*x)
  rw [← h.deriv] at h
  convert h.scomp x ((hasDerivAt_id x).const_mul q) using 1
  simp [frequencyRightJost,Complex.real_smul,mul_comm]

theorem frequencyLeftJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (frequencyLeftJost q hq σ z) ((q:ℂ)*deriv (leftJost P σ z) (q*x)) x := by
  have h := leftJost_deriv P σ z (q*x)
  rw [← h.deriv] at h
  convert h.scomp x ((hasDerivAt_id x).const_mul q) using 1
  simp [frequencyLeftJost,Complex.real_smul,mul_comm]

theorem frequencyRightJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (frequencyRightJost q hq σ z))
      ((Eulerian.physicalPotential σ z x - (q:ℂ)^2)*frequencyRightJost q hq σ z x) x := by
  rw [show deriv (frequencyRightJost q hq σ z) = fun y => (q:ℂ)*deriv (rightJost P σ z) (q*y) from
    funext fun y => (frequencyRightJost_deriv q hq σ z y).deriv]
  have h := ((rightJost_ode P σ z (q*x)).scomp x ((hasDerivAt_id x).const_mul q)).const_mul (q:ℂ)
  convert h using 1
  simp only [mul_one,Complex.real_smul]
  rw [scaled_physicalPotential_at q hq]
  unfold frequencyRightJost
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

theorem frequencyLeftJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (frequencyLeftJost q hq σ z))
      ((Eulerian.physicalPotential σ z x - (q:ℂ)^2)*frequencyLeftJost q hq σ z x) x := by
  rw [show deriv (frequencyLeftJost q hq σ z) = fun y => (q:ℂ)*deriv (leftJost P σ z) (q*y) from
    funext fun y => (frequencyLeftJost_deriv q hq σ z y).deriv]
  have h := ((leftJost_ode P σ z (q*x)).scomp x ((hasDerivAt_id x).const_mul q)).const_mul (q:ℂ)
  convert h using 1
  simp only [mul_one,Complex.real_smul]
  rw [scaled_physicalPotential_at q hq]
  unfold frequencyLeftJost
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

def frequencyWronskian (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  frequencyLeftJost q hq σ z x*deriv (frequencyRightJost q hq σ z) x -
    deriv (frequencyLeftJost q hq σ z) x*frequencyRightJost q hq σ z x

theorem frequencyWronskian_scale (σ : ℝ) (z : ℂ) (x : ℝ) :
    frequencyWronskian q hq σ z x = (q:ℂ)*physicalWronskian P σ z (q*x) := by
  unfold frequencyWronskian physicalWronskian
  rw [(frequencyRightJost_deriv q hq σ z x).deriv,(frequencyLeftJost_deriv q hq σ z x).deriv]
  unfold frequencyLeftJost frequencyRightJost
  ring

theorem frequencyWronskian_identity (σ : ℝ) (z : ℂ) (x : ℝ) :
    frequencyWronskian q hq σ z x = 2*Complex.I*(q:ℂ)*frequencyDet q hq σ z := by
  rw [frequencyWronskian_scale,physicalWronskian_eq_amplitude,frequencyDet_amplitude]
  unfold frequencyAmplitude
  ring

theorem frequency_flux_conservation (σ d : ℝ) :
    Complex.normSq (frequencyAmplitude q hq σ (d:ℂ)) -
      Complex.normSq (frequencyReflected q hq σ (d:ℂ)) = 1 :=
  real_flux_identity P σ d

theorem frequencyDet_nonzero (σ d : ℝ) : frequencyDet q hq σ (d:ℂ) ≠ 0 := by
  rw [frequencyDet_amplitude]
  exact real_incoming_nonzero P σ d

theorem frequencyTransmission_det (σ d : ℝ) :
    frequencyTransmission q hq σ d = (frequencyDet q hq σ (d:ℂ))⁻¹ := by
  rw [frequencyDet_amplitude]
  rfl

theorem frequencyTransmission_wronskian (σ d x : ℝ) :
    frequencyTransmission q hq σ d = (2*Complex.I*(q:ℂ))/frequencyWronskian q hq σ (d:ℂ) x := by
  rw [frequencyWronskian_identity,frequencyTransmission_det]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [frequencyDet_nonzero q hq σ d,Complex.I_ne_zero]

theorem frequencyFlux_det (σ d : ℝ) :
    frequencyFlux q hq σ d = (Complex.normSq (frequencyDet q hq σ (d:ℂ)))⁻¹ :=
  transmission_minor_flux P σ d

end M15.Jost522.Fredholm.Parametric
