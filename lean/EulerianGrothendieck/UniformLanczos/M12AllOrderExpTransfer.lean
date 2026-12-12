import UniformLanczos.M12AllOrderPowerTransfer
import UniformLanczos.M12BilateralExpTransfer

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderBondBound UniformLanczos.M12AllOrderBilateral
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension UniformLanczos.M12BilateralSplit
open UniformLanczos.M12AllOrderPowerTransfer
open UniformLanczos.M12BilateralExpTransfer (restrictedEvaluation halfEvaluation zero_basis_restrict)
namespace UniformLanczos.M12AllOrderExpTransfer

theorem actual_exponential_restriction (M : ℕ) (hM : 0 < M) [Fact (0 < M)] (c : ℂ) (x : H) :
    halfRestrict (NormedSpace.exp ℂ (c • J (allOrderBonds M hM)) x) =
      NormedSpace.exp ℂ (c • complexJacobi M) (halfRestrict x) := by
  let A : Op := c • J (allOrderBonds M hM)
  let B : HalfOp := c • complexJacobi M
  let F := restrictedEvaluation x
  let G := halfEvaluation (halfRestrict x)
  have hF := (NormedSpace.expSeries_summable' (𝕂:=ℂ) A).hasSum.mapL F
  have hG := (NormedSpace.expSeries_summable' (𝕂:=ℂ) B).hasSum.mapL G
  have hterm : (fun n : ℕ => F ((n.factorial:ℂ)⁻¹ • A^n)) =
      (fun n : ℕ => G ((n.factorial:ℂ)⁻¹ • B^n)) := by
    funext n
    change halfRestrict ((n.factorial:ℂ)⁻¹ • (A^n) x) =
      (n.factorial:ℂ)⁻¹ • (B^n) (halfRestrict x)
    rw [map_smul]
    congr 1
    exact restrict_scaled_power M hM c n x
  rw [hterm] at hF
  have hs := hF.unique hG
  change halfRestrict ((∑' n : ℕ, (n.factorial:ℂ)⁻¹ • A^n) x) =
    (∑' n : ℕ, (n.factorial:ℂ)⁻¹ • B^n) (halfRestrict x) at hs
  rw [NormedSpace.exp_eq_tsum,NormedSpace.exp_eq_tsum]
  exact hs

/-- Exact diagonal entry is transferred before evaluating the weighted
Laplace transform. This is the required operator-level bridge for E2. -/
theorem actual_metric_half_entry (M : ℕ) (hM : 0 < M) [Fact (0 < M)] (t : ℝ) :
    entry (metric (allOrderBonds M hM) t) 0 0 =
      (NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • complexJacobi M)
        (lp.single 2 (0:ℕ) (1:ℂ))) 0 := by
  rw [contract_metric_diagonal_even]
  have h := actual_exponential_restriction M hM ((2*t:ℝ):ℂ)
    (lp.single 2 (0:ℤ) (1:ℂ))
  rw [zero_basis_restrict] at h
  exact congrArg (fun v : Half => v 0) h

end UniformLanczos.M12AllOrderExpTransfer
#print axioms UniformLanczos.M12AllOrderExpTransfer.actual_exponential_restriction
#print axioms UniformLanczos.M12AllOrderExpTransfer.actual_metric_half_entry
