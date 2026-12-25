import M15_Jost522_WeightedGreenTrace
import M15_Jost522_ConcreteMinor

/-! First coefficient of the Fredholm minor series and the actual trace of
the weighted Eulerian pencil, at every complex coupling. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Matrix ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm

theorem fullFredholmTerm_first (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) :
    fullFredholmTerm 0 ν U = ∫ x, freeGreen x x * U x ∂ν := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hpres : MeasurePreserving e (productMeasure 1 ν) ν := measurePreserving_funUnique ν (Fin 1)
  have h := ((hpres.symm e).integral_comp' (weightedMinor (n:=1) U)).symm
  unfold fullFredholmTerm
  simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,div_one]
  rw [h]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by simp [weightedMinor, e, MeasurableEquiv.funUnique, Matrix.det_fin_one])

namespace Eulerian

theorem concrete_weighted_first_trace {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) :
    (∑' j, ⟪e j,(potential.G * couplingOp σ z) (e j)⟫_ℂ) =
      ∫ x, freeGreen x x * couplingWeight σ z x ∂potential.measure :=
  weighted_outgoing_trace potential.measure potential.measure_firstMoment (couplingWeight σ z)
    (couplingWeight_cont σ z).stronglyMeasurable (1+‖(σ:ℂ)*z‖) (couplingWeight_norm σ z) e

theorem concrete_first_minor_trace {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) :
    (∑' j, ⟪e j,(potential.G * couplingOp σ z) (e j)⟫_ℂ) =
      fullFredholmTerm 0 potential.measure (couplingWeight σ z) := by
  rw [concrete_weighted_first_trace, fullFredholmTerm_first]

theorem concrete_first_trace_lebesgue {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) :
    (∑' j, ⟪e j,(potential.G * couplingOp σ z) (e j)⟫_ℂ) =
      ∫ x, (Complex.I/2)*((v x:ℂ)-(σ:ℂ)*z*(W x:ℂ)) := by
  rw [concrete_weighted_first_trace, PotentialData.measure, integral_withDensity_eq_integral_toReal_smul
    potential.density_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (show 0 ≤ potential.density x from (potential.density_pos x).le),
    Complex.real_smul,freeGreen,waveKernel_diag,mul_one]
  calc
    _ = (Complex.I/2)*(couplingWeight σ z x*(potential.density x:ℂ)) := by ring
    _ = _ := by rw [couplingWeight_density]

end Eulerian
end M15.Jost522.Fredholm
