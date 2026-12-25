import M15_Jost540_ParamMinor

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


def concreteVolterraSolution (σ : ℝ) (z : ℂ) :=
  volterraSolution potential.measure ((couplingWeight potential) σ z)

def concreteAmplitude (σ : ℝ) (z : ℂ) :=
  incomingAmplitude potential.measure ((couplingWeight potential) σ z)

theorem coupling_integral_density (σ : ℝ) (z : ℂ) (g : ℝ → ℂ) :
    (∫ y, (couplingWeight potential) σ z y * g y ∂potential.measure) =
      ∫ y, ((potential.v y : ℂ) - (σ : ℂ)*z*(potential.W y : ℂ))*g y := by
  rw [Profile.measure, integral_withDensity_eq_integral_toReal_smul
    potential.density_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (show 0 ≤ potential.density y from (potential.density_pos y).le),
    Complex.real_smul]
  calc
    (potential.density y : ℂ) * ((couplingWeight potential) σ z y * g y) =
      ((couplingWeight potential) σ z y * (potential.density y : ℂ)) * g y := by ring
    _ = _ := by rw [couplingWeight_density]

theorem concrete_volterra_equation (σ : ℝ) (z : ℂ) (x : ℝ) :
    (concreteVolterraSolution potential) σ z x = 1 + ∫ y,
      gapKernel x y * ((potential.v y : ℂ) - (σ : ℂ)*z*(potential.W y : ℂ)) *
        (concreteVolterraSolution potential) σ z y := by
  unfold concreteVolterraSolution
  rw [volterraSolution_equation potential.measure _ ((couplingWeight_cont potential) σ z) _
    ((couplingWeight_norm potential) σ z) x]
  congr 1
  calc
    _ = ∫ y, (couplingWeight potential) σ z y *
        (gapKernel x y * volterraSolution potential.measure ((couplingWeight potential) σ z) y)
        ∂potential.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = _ := by
      rw [coupling_integral_density]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring

theorem concrete_incoming_amplitude (σ : ℝ) (z : ℂ) :
    (concreteAmplitude potential) σ z = 1 + ∫ y,
      (Complex.I/2)*((potential.v y : ℂ) - (σ : ℂ)*z*(potential.W y : ℂ)) *
        (concreteVolterraSolution potential) σ z y := by
  unfold concreteAmplitude incomingAmplitude concreteVolterraSolution
  congr 1
  calc
    _ = ∫ y, (couplingWeight potential) σ z y *
      ((Complex.I/2) * volterraSolution potential.measure ((couplingWeight potential) σ z) y)
      ∂potential.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = _ := by
      rw [coupling_integral_density]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring

theorem concrete_integral_minor_jost_pais (σ : ℝ) (z : ℂ) :
    (concreteMinorDet potential) σ z = (concreteAmplitude potential) σ z :=
  integral_minor_jost_pais potential.measure _ ((couplingWeight_cont potential) σ z) _
    ((couplingWeight_norm potential) σ z)

theorem concrete_amplitude_eq_chain (σ : ℝ) (z : ℂ) :
    (concreteAmplitude potential) σ z = (concreteIncomingChain potential) σ z :=
  incomingAmplitude_eq_chain potential.measure _ ((couplingWeight_cont potential) σ z) _
    ((couplingWeight_norm potential) σ z)


end M15.Jost522.Fredholm.Parametric
