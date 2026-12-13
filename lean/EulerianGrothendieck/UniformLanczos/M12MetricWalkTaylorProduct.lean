import UniformLanczos.M12WalkProductPerturbation
import UniformLanczos.M12MetricScaledJetBound

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricWalkTaylorProduct

open UniformLanczos.M12WalkProductPerturbation UniformLanczos.M12MetricScaledJetBound
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
/-- Replace all actual bonds on a closed walk by their finite Taylor
polynomials, using the pointwise remainder and a uniform factor bound. -/
theorem closed_walk_taylor_product {n : ℕ} (w : Walk n 0)
    (b : Profiles) (a h A D : ℝ) (Q : ℕ) (u : ℤ → ℝ)
    (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hu : ∀ k : Fin n, |u (walkBondIndex 0 w k)| ≤ A)
    (hv : ∀ k : Fin n, |∑ q ∈ range (Q+1), h^q*bondJet b a q (walkBondIndex 0 w k)| ≤ A)
    (hd : ∀ k : Fin n, |u (walkBondIndex 0 w k) -
        ∑ q ∈ range (Q+1), h^q*bondJet b a q (walkBondIndex 0 w k)| ≤ D) :
    |(∏ k : Fin n, u (walkBondIndex 0 w k)) -
       (truncatedWalk b a 0 Q w).eval h| ≤ (n:ℝ)*D*A^n := by
  rw [literal_walk_evaluation]
  simp_rw [mul_comm (bondJet b a _ _) (h^_)]
  exact literal_walk_product_perturbation w 0 u
    (fun m => ∑ q ∈ range (Q+1), h^q*bondJet b a q m) A D hA hD hu hv hd

end UniformLanczos.M12MetricWalkTaylorProduct
#print axioms UniformLanczos.M12MetricWalkTaylorProduct.closed_walk_taylor_product
