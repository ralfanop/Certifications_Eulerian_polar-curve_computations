import UniformLanczos.KreinExactContract

noncomputable section
open Set M12BilateralJacobi
open UniformLanczos.KreinExactContract
open scoped ContinuousFunctionalCalculus
namespace UniformLanczos.M12FollowupE3

/-- Exact spectral image for the actual transvection after identifying
the scaled generator spectrum. This does not assume the exponential
spectral image. -/
theorem transvection_spectral_image (u : Bonds) (t v : ℝ)
    (hs : spectrum ℝ ((2*(t-v)) • J u) = Icc (-|t-v|) |t-v|) :
    spectrum ℂ (symmetry u t * symmetry u v) =
      realInterval (Real.exp (-|t-v|)) (Real.exp |t-v|) := by
  let A : Op := (2*(t-v)) • J u
  have hA : IsSelfAdjoint A := by
    change star ((2*(t-v)) • J u) = (2*(t-v)) • J u
    rw [star_smul,(J_selfAdjoint u).star_eq]
    simp
  have ht : symmetry u t * symmetry u v = exponential (J u) (2*(t-v)) :=
    (contract_geodesic_complete u t v).2.2.2.2.2.2.2.2.2.2.1
  rw [ht,contract_exponential_cfc]
  change spectrum ℂ (cfc Real.exp A) = _
  have hc : IsSelfAdjoint (cfc Real.exp A) := cfc_predicate Real.exp A
  have hr : spectrum ℝ (cfc Real.exp A) =
      Icc (Real.exp (-|t-v|)) (Real.exp |t-v|) := by
    rw [cfc_map_spectrum Real.exp A hA Real.continuous_exp.continuousOn]
    change Real.exp '' spectrum ℝ ((2*(t-v)) • J u) = _
    rw [hs]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Real.exp_le_exp.mpr hx.1,Real.exp_le_exp.mpr hx.2⟩
    · intro hy
      have hy0 : 0<y := (Real.exp_pos _).trans_le hy.1
      refine ⟨Real.log y,⟨?_,?_⟩,Real.exp_log hy0⟩
      · apply Real.exp_le_exp.mp
        rw [Real.exp_log hy0]
        exact hy.1
      · apply Real.exp_le_exp.mp
        rw [Real.exp_log hy0]
        exact hy.2
  unfold realInterval
  rw [← hr]
  exact hc.spectrumRestricts.algebraMap_image.symm

end UniformLanczos.M12FollowupE3
#print axioms UniformLanczos.M12FollowupE3.transvection_spectral_image
