import UniformLanczos.M12WeightedContinuousCalculus

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate)
open UniformLanczos.M12WeightedContinuousCalculus
namespace UniformLanczos.M12WeightedExponentialAction

local instance : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Operator exponential is transported through the continuous
algebra homomorphism, so no pointwise L² convergence is presumed. -/
theorem weighted_exp_action (M : ℕ) (c : ℂ) (v : ComplexH M) :
    NormedSpace.exp ℂ (c • complexCoordinate M) v =ᵐ[weightedMeasure M]
      (fun x : supportInterval => Complex.exp (c*((x:ℝ):ℂ))*v x) := by
  let f : C(supportInterval,ℂ) := c • coord
  have h := NormedSpace.map_exp ℂ (multHom M) (multHom_continuous M) f
  have hf : multHom M f = c • complexCoordinate M := by
    dsimp [f]
    rw [map_smul,multHom_coord]
  rw [hf] at h
  rw [← h]
  have hae := mult_ae M (NormedSpace.exp ℂ f) v
  filter_upwards [hae] with x hx
  change multHom M (NormedSpace.exp ℂ f) v x = _
  rw [show multHom M (NormedSpace.exp ℂ f) v x = (NormedSpace.exp ℂ f) x*v x from hx]
  congr 1
  have he := NormedSpace.map_exp ℂ (ContinuousMap.evalAlgHom ℂ ℂ x) (continuous_eval_const x) f
  change (NormedSpace.exp ℂ f) x=NormedSpace.exp ℂ (f x) at he
  rw [he]
  change NormedSpace.exp ℂ (c*((x:ℝ):ℂ))=Complex.exp (c*((x:ℝ):ℂ))
  rw [Complex.exp_eq_exp_ℂ]

end UniformLanczos.M12WeightedExponentialAction
#print axioms UniformLanczos.M12WeightedExponentialAction.weighted_exp_action
