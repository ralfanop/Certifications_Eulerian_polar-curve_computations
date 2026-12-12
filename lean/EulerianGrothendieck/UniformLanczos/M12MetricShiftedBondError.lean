import UniformLanczos.M12MetricProfileWindow
import UniformLanczos.Theorem516BondTaylor20261205

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricShiftedBondError

open UniformLanczos.M12MetricProfileWindow UniformLanczos.Theorem516BondTaylor20261205 UniformLanczos.ActualLocalizedRemainder20261205
/-- Combine the actual finite-rate input with a Taylor remainder at
the shifted bond, on the same enlarged compact window. -/
theorem shifted_bond_error (b : Profiles) (N : ℕ) (M j : ℕ) (hM : 0 < M)
    (m : ℤ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : |actualBond M ((j:ℤ)+m) -
      ∑ k ∈ range N, (1/(M:ℝ))^k*b k ((j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ)))|
      ≤ C*(1/(M:ℝ))^N)
    (ht : |(∑ k ∈ range N, (1/(M:ℝ))^k*b k ((j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ)))) -
      ∑ q ∈ range N, (1/(M:ℝ))^q*bondJet b ((j:ℝ)/(M:ℝ)) q m|
      ≤ D*(1/(M:ℝ))^N*W m^N) :
    |actualBond M ((j:ℤ)+m) -
      ∑ q ∈ range N, (1/(M:ℝ))^q*bondJet b ((j:ℝ)/(M:ℝ)) q m|
      ≤ (C+D)*(1/(M:ℝ))^N*W m^N := by
  let x := actualBond M ((j:ℤ)+m)
  let y := ∑ k ∈ range N, (1/(M:ℝ))^k*b k ((j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ)))
  let z := ∑ q ∈ range N, (1/(M:ℝ))^q*bondJet b ((j:ℝ)/(M:ℝ)) q m
  change |x-z| ≤ _
  have hw : 1 ≤ W m^N := one_le_pow₀ (W_ge_one m)
  calc
    _ = |(x-y)+(y-z)| := by congr 1; ring
    _ ≤ |x-y|+|y-z| := abs_add_le _ _
    _ ≤ C*(1/(M:ℝ))^N+D*(1/(M:ℝ))^N*W m^N := add_le_add hf ht
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ C*(1/(M:ℝ))^N by positivity)
      nlinarith only [h]

end UniformLanczos.M12MetricShiftedBondError
#print axioms UniformLanczos.M12MetricShiftedBondError.shifted_bond_error
