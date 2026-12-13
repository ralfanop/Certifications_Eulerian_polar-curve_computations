import UniformLanczos.M12FollowupA1
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Set
open scoped InnerProductSpace
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.M12FollowupA1
namespace UniformLanczos.M12SuccessorPolar

/-- Construct the zero-extended polar factor on the actual bilateral space,
using the isometric prescription on the range of the positive modulus
and the continuous extension to its closure. -/
theorem polar_literal_complete (u : Bonds) : ∃ V : Op, PolarBlock u (polarModulus u) V := by
  let D := polarModulus u
  have hD : IsSelfAdjoint D := (contract_polar_modulus u).1
  let R := LinearMap.range D.toLinearMap
  let K := R.topologicalClosure
  let e : R →L[ℂ] K :=
    (Submodule.inclusion R.le_topologicalClosure).mkContinuous 1 (fun x => by
      change ‖(x:H)‖ ≤ 1 * ‖(x:H)‖
      simp)
  have he : Isometry e := by
    intro x y
    rfl
  have hd : DenseRange e := by
    intro y
    rw [Metric.mem_closure_iff]
    intro eps heps
    have hy : (y:H) ∈ closure (R : Set H) := y.property
    obtain ⟨z,hz,hdis⟩ := Metric.mem_closure_iff.mp hy eps heps
    refine ⟨e ⟨z,hz⟩,⟨⟨z,hz⟩,rfl⟩,?_⟩
    exact hdis
  let f : R →L[ℂ] H :=
    (polarRangeMap u).mkContinuous 1 (fun x => by
      change ‖polarRangeMap u x‖ ≤ 1 * ‖x‖
      rw [contract_polar_range_map_norm,one_mul])
  let F : K →L[ℂ] H := f.extend e hd he.isUniformInducing
  let L : Op := F.comp K.orthogonalProjection
  let V : Op := oddProjection * L * evenProjection
  have hVD (x : H) : V (D x) = block u x := by
    have hx : evenProjection (D x) = D x :=
      congrArg (fun A : Op => A x) (polar_modulus_support u).2.2
    let y : R := ⟨D x,⟨x,rfl⟩⟩
    have hp : K.orthogonalProjection (D x) = e y := by
      exact K.orthogonalProjection_mem_subspace_eq_self (e y)
    have hf : F (e y) = block u x := by
      change f.extend e hd he.isUniformInducing (e y) = _
      rw [ContinuousLinearMap.extend_eq]
      exact contract_polar_range_map_apply u x
    change oddProjection (F (K.orthogonalProjection (evenProjection (D x)))) = _
    rw [hx,hp,hf]
    exact congrArg (fun A : Op => A x) (contract_block_support u).1
  have hker : Kᗮ = LinearMap.ker D.toLinearMap := by
    have hr : Rᗮ = LinearMap.ker D.toLinearMap := by
      have h := ContinuousLinearMap.orthogonal_range D
      rw [show D.adjoint = D from hD.star_eq] at h
      exact h
    change R.topologicalClosureᗮ = _
    rw [← R.orthogonal_orthogonal_eq_closure, (Rᗮ).orthogonal_orthogonal, hr]
  refine ⟨V,hD,(contract_polar_modulus u).2.1,
    (contract_polar_modulus u).2.2,?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact (hVD x).symm
  · intro x
    rw [hVD]
    exact (contract_polar_modulus_norm u x).symm
  · intro x hx
    have hDx : D (evenProjection x) = 0 := by
      have h := congrArg (fun A : Op => A x) (polar_modulus_support u).2.1
      change D (evenProjection x) = D x at h
      exact h.trans hx
    have hmem : evenProjection x ∈ Kᗮ := by
      rw [hker]
      exact hDx
    have hz := K.orthogonalProjection_eq_zero_iff.mpr hmem
    change oddProjection (F (K.orthogonalProjection (evenProjection x))) = 0
    rw [hz,map_zero,map_zero]
  · obtain ⟨he,ho,_,_,_,_⟩ := contract_projection_algebra
    change oddProjection * L * evenProjection =
      oddProjection * (oddProjection * L * evenProjection) * evenProjection
    calc
      _ = (oddProjection * oddProjection) * L * (evenProjection * evenProjection) := by
        rw [ho,he]
      _ = _ := by noncomm_ring

theorem polar_complete (u : Bonds) : ∃ D V : Op, PolarBlock u D V := by
  obtain ⟨V,hV⟩ := polar_literal_complete u
  exact ⟨polarModulus u,V,hV⟩

end UniformLanczos.M12SuccessorPolar
#print axioms UniformLanczos.M12SuccessorPolar.polar_literal_complete
#print axioms UniformLanczos.M12SuccessorPolar.polar_complete
