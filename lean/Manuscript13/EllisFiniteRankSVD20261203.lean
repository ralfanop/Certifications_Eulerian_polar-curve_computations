import Manuscript13.EllisFiniteSingularSystem20261201
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Construct a finite singular system from the actual finite-dimensional
range of a bounded operator. The domain is the orthogonal complement
of its kernel, not a supplied singular basis. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators InnerProductSpace
namespace Manuscript13.EllisFiniteRankSVD20261203
noncomputable section
open Manuscript13.EllisComplexGram20261128 (HC)
open Manuscript13.EllisTraceNorm20261129
open Manuscript13.EllisTraceNormIdeal20261130
open Manuscript13.EllisFiniteSingularSystem20261201

def initialSpace (T : Op) : Submodule ℂ HC := T.kerᗮ

def initialRestriction (T : Op) : initialSpace T →L[ℂ] HC :=
  T.comp (initialSpace T).subtypeL

theorem initialRestriction_injective (T : Op) :
    Function.Injective (initialRestriction T) := by
  intro x y h
  have h0 : T ((x : HC) - (y : HC)) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact h
  have hk : (x : HC) - (y : HC) ∈ T.ker := h0
  have hw : (x : HC) - (y : HC) ∈ T.kerᗮ :=
    (initialSpace T).sub_mem x.property y.property
  have hz : inner ℂ ((x : HC)-(y : HC)) ((x : HC)-(y : HC)) = 0 :=
    (T.ker.mem_orthogonal _).mp hw _ hk
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz))

theorem initialSpace_finite (T : Op) [FiniteDimensional ℂ T.range] :
    FiniteDimensional ℂ (initialSpace T) := by
  let A : initialSpace T →ₗ[ℂ] T.range :=
    (initialRestriction T).toLinearMap.codRestrict T.range
      (fun x => ⟨(x : HC), rfl⟩)
  apply FiniteDimensional.of_injective A
  intro x y h
  apply initialRestriction_injective T
  exact congrArg (fun z : T.range => (z : HC)) h

theorem initialProjection_reconstruct (T : Op) (x : HC) :
    initialRestriction T ((initialSpace T).orthogonalProjectionOnto x) = T x := by
  have hk : x - (initialSpace T).starProjection x ∈ (initialSpace T)ᗮ :=
    (initialSpace T).sub_starProjection_mem_orthogonal x
  have hcl : (T.kerᗮ)ᗮ = T.ker := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact T.isClosed_ker.submodule_topologicalClosure_eq
  change x - (initialSpace T).starProjection x ∈ (T.kerᗮ)ᗮ at hk
  rw [hcl] at hk
  have hh : T (x - (initialSpace T).starProjection x) = 0 := hk
  rw [map_sub,sub_eq_zero] at hh
  exact hh.symm

def initialGram (T : Op) : initialSpace T →L[ℂ] initialSpace T :=
  (initialRestriction T).adjoint.comp (initialRestriction T)

theorem initialGram_symmetric (T : Op) :
    (initialGram T : initialSpace T →ₗ[ℂ] initialSpace T).IsSymmetric := by
  intro x y
  change inner ℂ ((initialRestriction T).adjoint (initialRestriction T x)) y =
    inner ℂ x ((initialRestriction T).adjoint (initialRestriction T y))
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]

theorem initialGram_eigen_positive (T : Op) (v : initialSpace T)
    (hv : ‖v‖ = 1) (lam : ℝ)
    (he : initialGram T v = (lam : ℂ) • v) : 0 < lam := by
  have hA : initialRestriction T v ≠ 0 := by
    intro hz
    have hz' : initialRestriction T v = initialRestriction T 0 := by simpa only [map_zero] using hz
    have hv0 : v = 0 := (initialRestriction_injective T) hz'
    rw [hv0,norm_zero] at hv
    norm_num at hv
  have h : inner ℂ v (initialGram T v) =
      inner ℂ (initialRestriction T v) (initialRestriction T v) :=
    ContinuousLinearMap.adjoint_inner_right (initialRestriction T) v _
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,
    inner_self_eq_norm_sq_to_K] at h
  have hr := congrArg Complex.re h
  simp at hr
  rw [hr]
  positivity

/-- Every bounded finite-rank operator admits an actual finite singular
system; no normality, positivity, or common eigenbasis is required. -/
theorem finiteRank_singularSystem (T : Op) [FiniteDimensional ℂ T.range] :
    ∃ (n : ℕ) (u v : Fin n → HC) (s : Fin n → ℝ),
      Orthonormal ℂ u ∧ Orthonormal ℂ v ∧ (∀ i, 0 < s i) ∧
      T = singularSum u v s := by
  classical
  let W := initialSpace T
  letI : FiniteDimensional ℂ W := initialSpace_finite T
  let n := Module.finrank ℂ W
  let G : W →ₗ[ℂ] W := initialGram T
  let hG : G.IsSymmetric := initialGram_symmetric T
  let e := hG.eigenvectorBasis (n := n) rfl
  let lam := hG.eigenvalues (n := n) rfl
  have he (i : Fin n) : initialGram T (e i) = (lam i : ℂ) • e i :=
    hG.apply_eigenvectorBasis rfl i
  have hl (i : Fin n) : 0 < lam i :=
    initialGram_eigen_positive T (e i) (e.norm_eq_one i) (lam i) (he i)
  let s : Fin n → ℝ := fun i => Real.sqrt (lam i)
  have hs (i : Fin n) : 0 < s i := Real.sqrt_pos.2 (hl i)
  have hsq (i : Fin n) : s i ^ 2 = lam i := Real.sq_sqrt (hl i).le
  let v : Fin n → HC := fun i => (e i : HC)
  let u : Fin n → HC := fun i => ((s i : ℂ)⁻¹) • initialRestriction T (e i)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp e.orthonormal) i j
  have hTv (i j : Fin n) :
      inner ℂ (initialRestriction T (e i)) (initialRestriction T (e j)) =
        (lam j : ℂ) * inner ℂ (e i) (e j) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (e i) (initialGram T (e j)) = _
    rw [he j,inner_smul_right]
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (((s i : ℂ)⁻¹) • initialRestriction T (e i))
      (((s j : ℂ)⁻¹) • initialRestriction T (e j)) = _
    rw [inner_smul_left,inner_smul_right,hTv,
      (orthonormal_iff_ite.mp e.orthonormal) i j]
    by_cases hij : i = j
    · subst j
      simp only [if_pos rfl,mul_one,map_inv₀,Complex.conj_ofReal]
      have hcast : (s i : ℂ)^2 = (lam i : ℂ) := by exact_mod_cast hsq i
      rw [← hcast]
      field_simp [show (s i : ℂ) ≠ 0 by exact_mod_cast (hs i).ne']
    · simp [hij]
  refine ⟨n,u,v,s,hu,hv,hs,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  let p : W := W.orthogonalProjectionOnto x
  have hp : initialRestriction T p = T x := initialProjection_reconstruct T x
  have hsum := congrArg (initialRestriction T) (e.sum_repr' p)
  rw [map_sum] at hsum
  simp only [map_smul] at hsum
  have hi (i : Fin n) : inner ℂ (e i) p = inner ℂ (v i) x :=
    W.inner_orthogonalProjectionOnto_eq_of_mem_left (e i) x
  simp_rw [hi] at hsum
  rw [← hp,← hsum]
  unfold singularSum
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi'
  change inner ℂ (v i) x • initialRestriction T (e i) =
    inner ℂ (v i) x • ((s i : ℂ) • (((s i : ℂ)⁻¹) • initialRestriction T (e i)))
  rw [smul_smul,mul_inv_cancel₀ (show (s i : ℂ) ≠ 0 by exact_mod_cast (hs i).ne'),one_smul]

theorem finiteRank_two_sided_ideal (T A B : Op) [FiniteDimensional ℂ T.range] :
    traceNorm (A.comp (T.comp B)) ≤ ENNReal.ofReal (‖A‖*‖B‖) * traceNorm T := by
  obtain ⟨n,u,v,s,hu,hv,hs,hT⟩ := finiteRank_singularSystem T
  rw [hT]
  exact sandwich_traceNorm_ideal A B u v s hu hv (fun i => (hs i).le)

theorem finiteRank_traceNorm_finite (T : Op) [FiniteDimensional ℂ T.range] :
    traceNorm T ≠ ⊤ := by
  obtain ⟨n,u,v,s,hu,hv,hs,hT⟩ := finiteRank_singularSystem T
  rw [hT,singularSum_traceNorm u v s hu hv (fun i => (hs i).le)]
  exact ENNReal.ofReal_ne_top

end
end Manuscript13.EllisFiniteRankSVD20261203
#print axioms Manuscript13.EllisFiniteRankSVD20261203.initialSpace
#print axioms Manuscript13.EllisFiniteRankSVD20261203.initialRestriction
#print axioms Manuscript13.EllisFiniteRankSVD20261203.initialRestriction_injective
#print axioms Manuscript13.EllisFiniteRankSVD20261203.initialSpace_finite
#print axioms Manuscript13.EllisFiniteRankSVD20261203.initialProjection_reconstruct
#print axioms Manuscript13.EllisFiniteRankSVD20261203.initialGram
#print axioms Manuscript13.EllisFiniteRankSVD20261203.initialGram_symmetric
#print axioms Manuscript13.EllisFiniteRankSVD20261203.initialGram_eigen_positive
#print axioms Manuscript13.EllisFiniteRankSVD20261203.finiteRank_singularSystem
#print axioms Manuscript13.EllisFiniteRankSVD20261203.finiteRank_two_sided_ideal
#print axioms Manuscript13.EllisFiniteRankSVD20261203.finiteRank_traceNorm_finite
