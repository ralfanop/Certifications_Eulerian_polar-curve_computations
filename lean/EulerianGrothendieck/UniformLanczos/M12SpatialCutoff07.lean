import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12SpatialCutoff06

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

theorem cutoff_term_majorant (b : Profiles) (a t : ℝ) (q R l : ℕ) :
    |cutTerm b a t q R l| ≤
      (|2*t| * (metricJetConstant b a q*((q:ℝ)+1)))^(2*l)*
        (((2*l:ℕ):ℝ)+1)^q/((l.factorial:ℝ)^2) := by
  classical
  let A := metricJetConstant b a q*((q:ℝ)+1)
  let L : ℝ := ((2*l:ℕ):ℝ)+1
  let P := fun w : Walk (2*l) 0 => (cutWalk b a q R w).coeff q
  have hs : |∑ w, P w| ≤ (((2*l).choose l:ℕ):ℝ)*(A^(2*l)*L^q) := by
    calc
      _ ≤ ∑ w, |P w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : Walk (2*l) 0, A^(2*l)*L^q := by
        apply Finset.sum_le_sum
        intro w _
        exact cutoff_walk_coefficient_bound w b a q R q
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,metric_closed_walk_count]
  unfold cutTerm
  change |(2*t)^(2*l)/((2*l).factorial:ℝ)*∑ w,P w|≤_
  rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤((2*l).factorial:ℝ))]
  calc
    _ ≤ (|2*t| ^ (2*l)/((2*l).factorial:ℝ))*
        ((((2*l).choose l:ℕ):ℝ)*(A^(2*l)*L^q)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (|2*t| * A)^(2*l)*L^q*
        ((((2*l).choose l:ℕ):ℝ)/((2*l).factorial:ℝ)) := by
      rw [mul_pow (|2*t|) A (2*l)]
      ring
    _ = _ := by rw [metric_central_factorial] <;> dsimp [A,L] <;> ring

end UniformLanczos.M12MetricSpatialCutoff
#print axioms UniformLanczos.M12MetricSpatialCutoff.cutoff_term_majorant
