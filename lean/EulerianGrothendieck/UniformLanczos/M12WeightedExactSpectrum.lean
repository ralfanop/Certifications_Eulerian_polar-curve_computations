import UniformLanczos.M12WeightedApproximateSpectrum
import UniformLanczos.M12AllOrderSpectrumTransfer

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate)
open UniformLanczos.M12WeightedOutsideResolvent UniformLanczos.M12WeightedApproximateSpectrum
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderSpectrumTransfer UniformLanczos.M12AllOrderBondBound UniformLanczos.M12AllOrderBilateral
namespace UniformLanczos.M12WeightedExactSpectrum

/-- Closure of the interior includes both endpoints of the actual
coordinate spectrum, while the explicit reciprocal excludes its exterior. -/
theorem coordinate_exact_spectrum (M : ℕ) (hM : 0<M) :
    spectrum ℂ (complexCoordinate M)=realInterval (-1/2) (1/2) := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra h
    exact (spectrum.mem_iff.mp hz) (by
      rw [Algebra.algebraMap_eq_smul_one]
      exact coordinate_outside_resolvent M z h)
  · rintro z ⟨x,hx,rfl⟩
    let S := Complex.ofReal ⁻¹' spectrum ℂ (complexCoordinate M)
    have hc : IsClosed S := (spectrum.isClosed (𝕜 := ℂ) (complexCoordinate M)).preimage Complex.continuous_ofReal
    have hi : Ioo (-(1/2:ℝ)) (1/2) ⊆ S :=
      fun y hy => coordinate_interior_spectrum M hM y hy
    have hcl := closure_minimal hi hc
    rw [closure_Ioo (by norm_num : -(1/2:ℝ)≠1/2)] at hcl
    exact hcl (show x∈Icc (-(1/2:ℝ)) (1/2) from ⟨by linarith [hx.1],hx.2⟩)

/-- Transport of invertibility through the actual unitary equivalence. -/
theorem weighted_jacobi_spectrum (M : ℕ) (hM : 0<M) [Fact (0<M)] :
    spectrum ℂ (complexJacobi M)=realInterval (-1/2) (1/2) := by
  rw [← coordinate_exact_spectrum M hM]
  let E := complexUnitary M
  let e := E.toContinuousLinearEquiv
  let F : (ComplexH M →L[ℂ] ComplexH M) ≃ₐ[ℂ]
      (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :=
    { toFun := fun A => e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)
      invFun := fun B => e.symm.toContinuousLinearMap.comp (B.comp e.toContinuousLinearMap)
      left_inv := by
        intro A
        apply ContinuousLinearMap.ext
        intro v
        simp
      right_inv := by
        intro B
        apply ContinuousLinearMap.ext
        intro v
        simp
      map_mul' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        simp [ContinuousLinearMap.mul_apply]
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        simp
      commutes' := by
        intro c
        apply ContinuousLinearMap.ext
        intro v
        simp [Algebra.algebraMap_eq_smul_one] }
  have hF : F (complexCoordinate M)=complexJacobi M := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [← hF]
  exact AlgEquiv.spectrum_eq F (complexCoordinate M)

theorem all_order_exact_spectrum (M : ℕ) (hM : 0<M) [Fact (0<M)] :
    spectrum ℂ (J (allOrderBonds M hM))=realInterval (-1/2) (1/2) :=
  actual_bilateral_interval M hM (weighted_jacobi_spectrum M hM)

end UniformLanczos.M12WeightedExactSpectrum
#print axioms UniformLanczos.M12WeightedExactSpectrum.coordinate_exact_spectrum
#print axioms UniformLanczos.M12WeightedExactSpectrum.weighted_jacobi_spectrum
#print axioms UniformLanczos.M12WeightedExactSpectrum.all_order_exact_spectrum
