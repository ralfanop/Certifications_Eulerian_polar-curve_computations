import UniformLanczos.M12FixedDegreeProductMajorant
import UniformLanczos.M12FollowupM1
import UniformLanczos.M12WalkSeriesTruncationRate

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


def cutBond (b : Profiles) (a : ℝ) (Q R : ℕ) (m : ℤ) : Polynomial ℝ :=
  if |(m:ℝ)| ≤ (R:ℝ) then truncatedBond b a Q m else Polynomial.C (b 0 a)

def cutWalk {n : ℕ} (b : Profiles) (a : ℝ) (Q R : ℕ) (w : Walk n 0) : Polynomial ℝ :=
  ∏ k : Fin n, cutBond b a Q R (walkBondIndex 0 w k)

def cutTerm (b : Profiles) (a t : ℝ) (q R l : ℕ) : ℝ :=
  (2*t)^(2*l)/((2*l).factorial:ℝ) *
    ∑ w : Walk (2*l) 0, (cutWalk b a q R w).coeff q

def envelope (b : Profiles) (a t : ℝ) (q : ℕ) : ℝ :=
  (|2*t| * (metricJetConstant b a q*((q:ℝ)+1)))^2*(3:ℝ)^q

end UniformLanczos.M12MetricSpatialCutoff
