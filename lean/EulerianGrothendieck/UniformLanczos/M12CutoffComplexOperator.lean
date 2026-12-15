import UniformLanczos.M12CutoffOperatorPowerWalk

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open M12BilateralJacobi
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffOperatorPolynomial
open UniformLanczos.M12CutoffPolynomialPower
open UniformLanczos.M12CutoffOperatorPowerWalk

namespace UniformLanczos.M12CutoffComplexOperator

/-- Complex perturbation parameter for the same bounded spatial cutoff. -/
def cutoffComplexOperator (b : Profiles) (a : ℝ) (Q R : ℕ) (w : ℂ) : Op :=
  ∑ k ∈ range (Q+1), w^k • cutoffCoeffOp b a Q R k

theorem cutoff_complex_real (b : Profiles) (a h : ℝ) (Q R : ℕ) :
    cutoffComplexOperator b a Q R (h:ℂ) = cutoffOperator b a Q R h := rfl

theorem cutoff_complex_zero (b : Profiles) (a : ℝ) (Q R : ℕ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) :
    cutoffComplexOperator b a Q R 0 = J (frozenBonds (b 0 a) h0 h1) := by
  simpa only [Complex.ofReal_zero, cutoff_complex_real] using
    cutoff_operator_zero b a Q R h0 h1

theorem cutoff_complex_continuous (b : Profiles) (a : ℝ) (Q R : ℕ) :
    Continuous (cutoffComplexOperator b a Q R) := by
  unfold cutoffComplexOperator
  apply continuous_finset_sum
  intro k hk
  exact (continuous_id.pow k).smul continuous_const

theorem cutoff_complex_tendsto_frozen (b : Profiles) (a : ℝ) (Q R : ℕ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) :
    Tendsto (cutoffComplexOperator b a Q R) (𝓝 0)
      (𝓝 (J (frozenBonds (b 0 a) h0 h1))) := by
  rw [← cutoff_complex_zero b a Q R h0 h1]
  exact (cutoff_complex_continuous b a Q R).continuousAt

end UniformLanczos.M12CutoffComplexOperator
#print axioms UniformLanczos.M12CutoffComplexOperator.cutoff_complex_real
#print axioms UniformLanczos.M12CutoffComplexOperator.cutoff_complex_zero
#print axioms UniformLanczos.M12CutoffComplexOperator.cutoff_complex_continuous
#print axioms UniformLanczos.M12CutoffComplexOperator.cutoff_complex_tendsto_frozen
