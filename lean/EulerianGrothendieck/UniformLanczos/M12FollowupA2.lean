import UniformLanczos.KreinExactContract

noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open scoped ContinuousFunctionalCalculus
namespace UniformLanczos.M12FollowupA2

/-- Apply the existing exponential functoriality to the positive
polar modulus, rather than to the Jacobi generator. -/
theorem modulus_exp_cfc (u : Bonds) (t : ℝ) :
    exponential (polarModulus u) t =
      cfc (fun x : ℝ => Real.exp (t*x)) (polarModulus u) := by
  let D := polarModulus u
  have hD : IsSelfAdjoint D := (contract_polar_modulus u).1
  let f : C(spectrum ℝ D,ℝ) :=
    ⟨fun x => t*x.val,continuous_const.mul continuous_subtype_val⟩
  have hscale : cfcHom hD f = t • D := by
    have hf : f = t • (ContinuousMap.id ℝ).restrict (spectrum ℝ D) := by
      ext x
      rfl
    rw [hf,map_smul,cfcHom_id hD]
  have hm := NormedSpace.map_exp ℝ (cfcHom hD) (cfcHom_continuous hD) f
  rw [hscale] at hm
  have he : NormedSpace.exp ℝ f =
      (⟨fun x : spectrum ℝ D => Real.exp (t*x.val),
        Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)⟩ :
        C(spectrum ℝ D,ℝ)) := by
    ext x
    have h := NormedSpace.map_exp ℝ (ContinuousMap.evalAlgHom ℝ ℝ x)
      (continuous_eval_const x) f
    change (NormedSpace.exp ℝ f) x = NormedSpace.exp ℝ (t*x.val) at h
    simpa only [← Real.exp_eq_exp_ℝ] using h
  change NormedSpace.exp ℂ (t • D) = _
  rw [NormedSpace.exp_eq_exp ℂ ℝ Op,← hm,he]
  exact (cfc_apply (fun x : ℝ => Real.exp (t*x)) D hD
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).symm

/-- The exact sum of the two exponential factors of the angular
contract is invertible on the original Hilbert space. -/
theorem modulus_cosh_unit (u : Bonds) (t : ℝ) :
    IsUnit (exponential (polarModulus u) t + exponential (polarModulus u) (-t)) := by
  let D := polarModulus u
  have hD : IsSelfAdjoint D := (contract_polar_modulus u).1
  have hp : Continuous (fun x : ℝ => Real.exp (t*x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hm : Continuous (fun x : ℝ => Real.exp ((-t)*x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [modulus_exp_cfc,modulus_exp_cfc,
    ← cfc_add D (fun x : ℝ => Real.exp (t*x))
      (fun x : ℝ => Real.exp ((-t)*x)) hp.continuousOn hm.continuousOn]
  apply (isUnit_cfc_iff _ D (hp.add hm).continuousOn hD).2
  intro x _
  exact (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

end UniformLanczos.M12FollowupA2
#print axioms UniformLanczos.M12FollowupA2.modulus_exp_cfc
#print axioms UniformLanczos.M12FollowupA2.modulus_cosh_unit
