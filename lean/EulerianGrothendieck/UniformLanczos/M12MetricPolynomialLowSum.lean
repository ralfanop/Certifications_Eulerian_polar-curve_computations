import UniformLanczos.M12FollowupM1

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricPolynomialLowSum

open UniformLanczos.M12FollowupM1 UniformLanczos.Theorem516WalkCoefficientTransfer20261208
/-- Reorder the finite sum over coefficients and lengths using the
same polynomial cutoff at every order. No infinite exchange is used. -/
theorem finite_walk_low_sum (b : Profiles) (a t h : ℝ) (N L Q : ℕ)
    (hQ : N ≤ Q+1) :
    (∑ q ∈ range N, h^q*∑ l ∈ range L, walkTerm b a t q l) =
      ∑ l ∈ range L, ((2*t)^(2*l)/((2*l).factorial:ℝ))*
        ∑ w : Walk (2*l) 0, ∑ q ∈ range N,
          h^q*(truncatedWalk b a 0 Q w).coeff q := by
  rw [show (∑ q ∈ range N, h^q*∑ l ∈ range L, walkTerm b a t q l) = (∑ q ∈ range N, ∑ l ∈ range L, h^q*walkTerm b a t q l) by simp_rw [Finset.mul_sum], Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  have he : (∑ q ∈ range N, h^q*walkTerm b a t q l) =
      ∑ q ∈ range N, h^q*(((2*t)^(2*l)/((2*l).factorial:ℝ))*
        ∑ w : Walk (2*l) 0, (truncatedWalk b a 0 Q w).coeff q) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [literal_walk_sum_common_cutoff b a t q Q l (by have := mem_range.mp hq; omega)]
  rw [he]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro q hq
  ring

end UniformLanczos.M12MetricPolynomialLowSum
#print axioms UniformLanczos.M12MetricPolynomialLowSum.finite_walk_low_sum
