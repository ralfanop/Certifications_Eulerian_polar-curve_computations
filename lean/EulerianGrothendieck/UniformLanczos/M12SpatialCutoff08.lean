import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff07

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12JetPolynomialDegree
open UniformLanczos.M12FixedDegreeProductMajorant
open UniformLanczos.M12FollowupM1
open UniformLanczos.M12FollowupM3
open UniformLanczos.M12FactorialPolynomialTail
open UniformLanczos.M12WalkSeriesTruncationRate
namespace UniformLanczos.M12MetricSpatialCutoff

theorem cutoff_term_exponential_majorant (b : Profiles) (a t : ℝ)
    (q R l : ℕ) :
    |cutTerm b a t q R l| ≤ (envelope b a t q)^l/(l.factorial:ℝ) := by
  let A : ℝ := |2*t| * (metricJetConstant b a q*((q:ℝ)+1))
  have hC := metric_jet_constant_ge_one b a q
  have hA : 0≤A := by dsimp [A]; positivity
  have hf : (1:ℝ)≤(l.factorial:ℝ) := by
    exact_mod_cast (show 1≤l.factorial from Nat.factorial_pos l)
  have hp : 0<(l.factorial:ℝ) := by positivity
  have hpow : (((2*l:ℕ):ℝ)+1)^q ≤ (3:ℝ)^(q*l) := by
    calc
      _ ≤ ((3:ℝ)^l)^q := pow_le_pow_left₀ (by positivity) (metric_displacement_exponential l) q
      _ = _ := by rw [← pow_mul,Nat.mul_comm l q]
  change |cutTerm b a t q R l|≤(A^2*(3:ℝ)^q)^l/(l.factorial:ℝ)
  calc
    _ ≤ A^(2*l)*(((2*l:ℕ):ℝ)+1)^q/((l.factorial:ℝ)^2) :=
      cutoff_term_majorant b a t q R l
    _ ≤ A^(2*l)*(3:ℝ)^(q*l)/((l.factorial:ℝ)^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (A^2*(3:ℝ)^q)^l/((l.factorial:ℝ)^2) := by
      rw [pow_mul A 2 l,pow_mul (3:ℝ) q l]
      exact congrArg (fun x : ℝ => x/((l.factorial:ℝ)^2))
        (mul_pow (A^2) ((3:ℝ)^q) l).symm
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) hp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hf) hp.le]

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_term_exponential_majorant
