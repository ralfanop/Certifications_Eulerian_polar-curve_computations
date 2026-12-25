import M15_Jost574_DilatedProfile
import M15_Jost540_ParamFrequency

/-! Global Jost–Pais determinant, Wronskian, Volterra equation and scattering
flux for any admissible profile and every positive wave number. -/
noncomputable section
set_option maxHeartbeats 500000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General
variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq
local notation "H" => Ltwo (Profile.measure P)

theorem general_scaled_physicalPotential_at (σ : ℝ) (z : ℂ) (x : ℝ) :
    physicalPotential P σ z (q*x) = physicalPotential base σ z x/(q:ℂ)^2 := by
  unfold physicalPotential
  rw [dilated_v_at,dilated_W_at]
  push_cast
  ring

def generalFrequencySolution (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  concreteVolterraSolution P σ z (q*x)

def generalFrequencyRightJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := rightJost P σ z (q*x)

def generalFrequencyLeftJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := leftJost P σ z (q*x)

def generalFrequencyDet (σ : ℝ) (z : ℂ) : ℂ := concreteMinorDet P σ z

def generalFrequencyAmplitude (σ : ℝ) (z : ℂ) : ℂ := concreteAmplitude P σ z

def generalFrequencyReflected (σ : ℝ) (z : ℂ) : ℂ := reflectedAmplitude P σ z

def generalFrequencyTransmission (σ d : ℝ) : ℂ := transmissionAmplitude P σ d

def generalFrequencyFlux (σ d : ℝ) : ℝ := transmissionFlux P σ d

def generalFrequencyOperator (σ : ℝ) (z : ℂ) : H →L[ℂ] H := (dilatedProfile base q hq).G * couplingOp P σ z

theorem generalFrequencyOperator_nuclear (σ : ℝ) (z : ℂ) :
    M15.Fredholm.Nuclear (generalFrequencyOperator base q hq σ z) := (dilatedProfile base q hq).G_astra_nuclear.right _

theorem generalFrequencyDet_entire (σ : ℝ) :
    Differentiable ℂ (generalFrequencyDet base q hq σ) := concrete_minor_det_entire P σ

theorem generalFrequencyDet_amplitude (σ : ℝ) (z : ℂ) :
    generalFrequencyDet base q hq σ z = generalFrequencyAmplitude base q hq σ z :=
  concrete_integral_minor_jost_pais P σ z

theorem generalFrequencyDet_full_minors (σ : ℝ) (z : ℂ) :
    generalFrequencyDet base q hq σ z = 1 + ∑' n : ℕ,
      fullFredholmTerm n (dilatedProfile base q hq).measure (couplingWeight P σ z) := rfl

theorem generalFrequencyDet_norm_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖fullFredholmTerm n (dilatedProfile base q hq).measure (couplingWeight P σ z)‖) :=
  concreteMinor_norm_summable P σ z

theorem generalFrequencyDet_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) :
    (fun t : ℂ => M15.Fredholm.absoluteDet e (-(t • generalFrequencyOperator base q hq σ z))) =ᶠ[𝓝 0]
      scaledMinorDet P σ z := concrete_det_germ_eq_scaled_minor P e σ z

theorem generalFrequencyDet_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ)
    (D : ℂ → ℂ) (hD : Differentiable ℂ D)
    (hg : D =ᶠ[𝓝 0] (fun t : ℂ => M15.Fredholm.absoluteDet e (-(t • generalFrequencyOperator base q hq σ z)))) :
    D 1 = generalFrequencyDet base q hq σ z := by
  rw [concrete_determinant_unique_entire P e σ z D hD hg, scaledMinorDet_one]
  rfl

theorem generalFrequencySolution_volterra (σ : ℝ) (z : ℂ) (x : ℝ) :
    generalFrequencySolution base q hq σ z x = 1 + ∫ y, gapKernelQ q x y *
      physicalPotential base σ z y * generalFrequencySolution base q hq σ z y := by
  unfold generalFrequencySolution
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
      rw [general_scaled_physicalPotential_at base q hq]
      have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring

theorem generalFrequencyAmplitude_integral (σ : ℝ) (z : ℂ) :
    generalFrequencyAmplitude base q hq σ z = 1 + ∫ y,
      (Complex.I/(2*(q:ℂ)))*physicalPotential base σ z y * generalFrequencySolution base q hq σ z y := by
  unfold generalFrequencyAmplitude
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
      unfold g generalFrequencySolution
      rw [general_scaled_physicalPotential_at base q hq]
      have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring

theorem generalFrequencyRightJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (generalFrequencyRightJost base q hq σ z) ((q:ℂ)*deriv (rightJost P σ z) (q*x)) x := by
  have h := rightJost_deriv P σ z (q*x)
  rw [← h.deriv] at h
  convert h.scomp x ((hasDerivAt_id x).const_mul q) using 1
  simp [generalFrequencyRightJost,Complex.real_smul,mul_comm]

theorem generalFrequencyLeftJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (generalFrequencyLeftJost base q hq σ z) ((q:ℂ)*deriv (leftJost P σ z) (q*x)) x := by
  have h := leftJost_deriv P σ z (q*x)
  rw [← h.deriv] at h
  convert h.scomp x ((hasDerivAt_id x).const_mul q) using 1
  simp [generalFrequencyLeftJost,Complex.real_smul,mul_comm]

theorem generalFrequencyRightJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (generalFrequencyRightJost base q hq σ z))
      ((physicalPotential base σ z x - (q:ℂ)^2)*generalFrequencyRightJost base q hq σ z x) x := by
  rw [show deriv (generalFrequencyRightJost base q hq σ z) = fun y => (q:ℂ)*deriv (rightJost P σ z) (q*y) from
    funext fun y => (generalFrequencyRightJost_deriv base q hq σ z y).deriv]
  have h := ((rightJost_ode P σ z (q*x)).scomp x ((hasDerivAt_id x).const_mul q)).const_mul (q:ℂ)
  convert h using 1
  simp only [mul_one,Complex.real_smul]
  rw [general_scaled_physicalPotential_at base q hq]
  unfold generalFrequencyRightJost
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

theorem generalFrequencyLeftJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (generalFrequencyLeftJost base q hq σ z))
      ((physicalPotential base σ z x - (q:ℂ)^2)*generalFrequencyLeftJost base q hq σ z x) x := by
  rw [show deriv (generalFrequencyLeftJost base q hq σ z) = fun y => (q:ℂ)*deriv (leftJost P σ z) (q*y) from
    funext fun y => (generalFrequencyLeftJost_deriv base q hq σ z y).deriv]
  have h := ((leftJost_ode P σ z (q*x)).scomp x ((hasDerivAt_id x).const_mul q)).const_mul (q:ℂ)
  convert h using 1
  simp only [mul_one,Complex.real_smul]
  rw [general_scaled_physicalPotential_at base q hq]
  unfold generalFrequencyLeftJost
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

def generalFrequencyWronskian (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  generalFrequencyLeftJost base q hq σ z x*deriv (generalFrequencyRightJost base q hq σ z) x -
    deriv (generalFrequencyLeftJost base q hq σ z) x*generalFrequencyRightJost base q hq σ z x

theorem generalFrequencyWronskian_scale (σ : ℝ) (z : ℂ) (x : ℝ) :
    generalFrequencyWronskian base q hq σ z x = (q:ℂ)*physicalWronskian P σ z (q*x) := by
  unfold generalFrequencyWronskian physicalWronskian
  rw [(generalFrequencyRightJost_deriv base q hq σ z x).deriv,(generalFrequencyLeftJost_deriv base q hq σ z x).deriv]
  unfold generalFrequencyLeftJost generalFrequencyRightJost
  ring

theorem generalFrequencyWronskian_identity (σ : ℝ) (z : ℂ) (x : ℝ) :
    generalFrequencyWronskian base q hq σ z x = 2*Complex.I*(q:ℂ)*generalFrequencyDet base q hq σ z := by
  rw [generalFrequencyWronskian_scale,physicalWronskian_eq_amplitude,generalFrequencyDet_amplitude]
  unfold generalFrequencyAmplitude
  ring

theorem generalFrequency_flux_conservation (σ d : ℝ) :
    Complex.normSq (generalFrequencyAmplitude base q hq σ (d:ℂ)) -
      Complex.normSq (generalFrequencyReflected base q hq σ (d:ℂ)) = 1 :=
  real_flux_identity P σ d

theorem generalFrequencyDet_nonzero (σ d : ℝ) : generalFrequencyDet base q hq σ (d:ℂ) ≠ 0 := by
  rw [generalFrequencyDet_amplitude]
  exact real_incoming_nonzero P σ d

theorem generalFrequencyTransmission_det (σ d : ℝ) :
    generalFrequencyTransmission base q hq σ d = (generalFrequencyDet base q hq σ (d:ℂ))⁻¹ := by
  rw [generalFrequencyDet_amplitude]
  rfl

theorem generalFrequencyTransmission_wronskian (σ d x : ℝ) :
    generalFrequencyTransmission base q hq σ d = (2*Complex.I*(q:ℂ))/generalFrequencyWronskian base q hq σ (d:ℂ) x := by
  rw [generalFrequencyWronskian_identity,generalFrequencyTransmission_det]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [generalFrequencyDet_nonzero base q hq σ d,Complex.I_ne_zero]

theorem generalFrequencyFlux_det (σ d : ℝ) :
    generalFrequencyFlux base q hq σ d = (Complex.normSq (generalFrequencyDet base q hq σ (d:ℂ)))⁻¹ :=
  transmission_minor_flux P σ d


end M15.Jost522.Fredholm.Parametric.General
