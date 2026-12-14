import UniformLanczos.M12AllOrderWeightedPowers
import UniformLanczos.M12BilateralExpTransfer

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate)
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderWeightedPowers
open UniformLanczos.M12HalfRestriction
open UniformLanczos.M12BilateralExpTransfer (halfEvaluation)
namespace UniformLanczos.M12WeightedExpIntertwining

/-- Transport the convergent operator exponential through the actual
weighted basis equivalence. -/
theorem weighted_exp_intertwining (M : ℕ) [Fact (0<M)] (c : ℂ) (v : ComplexH M) :
    NormedSpace.exp ℂ (c • complexJacobi M) (complexUnitary M v) =
      complexUnitary M (NormedSpace.exp ℂ (c • complexCoordinate M) v) := by
  let E := (complexUnitary M).toLinearIsometry.toContinuousLinearMap
  let A : HalfOp := c • complexJacobi M
  let B : ComplexH M →L[ℂ] ComplexH M := c • complexCoordinate M
  let F := halfEvaluation (complexUnitary M v)
  let G : (ComplexH M →L[ℂ] ComplexH M) →L[ℂ] Half :=
    E.comp ((show (ComplexH M →L[ℂ] ComplexH M) →ₗ[ℂ] ComplexH M from
      { toFun := fun T => T v
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }).mkContinuous ‖v‖ (fun T => by
          rw [mul_comm]; exact T.le_opNorm v))
  have hF := (NormedSpace.expSeries_summable' (𝕂:=ℂ) A).hasSum.mapL F
  have hG := (NormedSpace.expSeries_summable' (𝕂:=ℂ) B).hasSum.mapL G
  have hterms : (fun n : ℕ => F ((n.factorial:ℂ)⁻¹ • A^n)) =
      (fun n : ℕ => G ((n.factorial:ℂ)⁻¹ • B^n)) := by
    funext n
    dsimp [A,B,F,G,E,halfEvaluation]
    change (n.factorial:ℂ)⁻¹ • ((c • complexJacobi M)^n) (complexUnitary M v) =
      complexUnitary M ((n.factorial:ℂ)⁻¹ • ((c • complexCoordinate M)^n) v)
    rw [smul_pow,smul_pow]
    change (n.factorial:ℂ)⁻¹ • (c^n • ((complexJacobi M)^n) (complexUnitary M v)) =
      complexUnitary M ((n.factorial:ℂ)⁻¹ • (c^n • ((complexCoordinate M)^n) v))
    rw [map_smul,map_smul,weighted_power_intertwining]
  rw [hterms] at hF
  have h := hF.unique hG
  change (∑' n : ℕ, (n.factorial:ℂ)⁻¹ • A^n) (complexUnitary M v) =
      complexUnitary M ((∑' n : ℕ, (n.factorial:ℂ)⁻¹ • B^n) v) at h
  rw [NormedSpace.exp_eq_tsum,NormedSpace.exp_eq_tsum]
  exact h

end UniformLanczos.M12WeightedExpIntertwining
#print axioms UniformLanczos.M12WeightedExpIntertwining.weighted_exp_intertwining
