import UniformLanczos.M12AllOrderWeightedMeasure
import UniformLanczos.M12AllOrderNormalized
import UniformLanczos.ActualWeightedHilbert20261130

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129 (family family_degree_monic family_orthogonal interior_nonroot)
open UniformLanczos.Theorem59
open scoped ENNReal InnerProductSpace
open UniformLanczos.M12AllOrderMoments UniformLanczos.M12AllOrderGram UniformLanczos.M12AllOrderNormalized UniformLanczos.M12AllOrderWeightedMeasure
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure family_span WeightedH)
local instance : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc
namespace UniformLanczos.M12AllOrderRealBasis

theorem polynomial_dense (M : ℕ) [Fact (0 < M)] :
    DenseRange (polyLinear M) := by
  let T : C(supportInterval,ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (weightedMeasure M) :=
    ContinuousMap.toLp 2 (weightedMeasure M) ℝ
  have hd : DenseRange T := ContinuousMap.toLp_denseRange (p := 2) (α := supportInterval) (𝕜 := ℝ) (E := ℝ) (μ := weightedMeasure M) (by norm_num)
  have hp : Dense (polynomialFunctions supportInterval : Set C(supportInterval,ℝ)) := by
    rw [dense_iff_closure_eq,← Subalgebra.topologicalClosure_coe,
      polynomialFunctions.topologicalClosure]
    rfl
  have he : Set.range (polyLinear M) =
      T '' (polynomialFunctions supportInterval : Set C(supportInterval,ℝ)) := by
    rw [polynomialFunctions_coe]
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.toContinuousMapOn supportInterval,⟨p,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
  change Dense (Set.range (polyLinear M))
  rw [he]
  intro y
  have hy : y ∈ closure (Set.range T) := hd y
  refine closure_minimal (s := Set.range T) ?_ isClosed_closure hy
  intro y hy
  obtain ⟨x,rfl⟩ := hy
  have hh := image_closure_subset_closure_image T.continuous
    (s := (polynomialFunctions supportInterval : Set C(supportInterval,ℝ)))
  exact hh ⟨x,hp x,rfl⟩

def basisVector (M : ℕ) [h : Fact (0 < M)] (n : ℕ) : MeasureTheory.Lp ℝ 2 (weightedMeasure M) :=
  polyImage M (normalized M h.out n)

theorem actual_orthonormal (M : ℕ) [h : Fact (0 < M)] :
    Orthonormal ℝ (basisVector M) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold basisVector
  rw [poly_inner]
  by_cases hij : i=j
  · subst j
    simp [normalized_norm]
  · rw [if_neg hij]
    unfold normalized P
    simp only [smul_mul_assoc,mul_smul_comm,map_smul]
    have ho : momentFunctional M h.out
        (family (momentFunctional M h.out) i * family (momentFunctional M h.out) j) = 0 := by
      rcases lt_or_gt_of_ne hij with hij|hji
      · rw [mul_comm]
        exact family_orthogonal _ (moment_square_pos M h.out) j i hij
      · exact family_orthogonal _ (moment_square_pos M h.out) i j hji
    rw [ho]
    simp

theorem actual_dense_span (M : ℕ) [h : Fact (0 < M)] :
    ⊤ ≤ (Submodule.span ℝ (Set.range (basisVector M))).topologicalClosure := by
  let S := Submodule.span ℝ (Set.range (basisVector M))
  have hf (n : ℕ) : polyLinear M (family (momentFunctional M h.out) n) ∈ S := by
    have hn := normSq_pos M h.out n
    have hs := (Real.sqrt_pos.2 hn).ne'
    have he : family (momentFunctional M h.out) n =
        Real.sqrt (normSq M h.out n) • normalized M h.out n := by
      unfold normalized P
      rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
    rw [he,map_smul]
    exact S.smul_mem _ (Submodule.subset_span ⟨n,rfl⟩)
  have hsub : Submodule.span ℝ (Set.range (family (momentFunctional M h.out))) ≤
      S.comap (polyLinear M) := by
    apply Submodule.span_le.2
    rintro _ ⟨n,rfl⟩
    exact hf n
  rw [family_span] at hsub
  have hr : Set.range (polyLinear M) ⊆ (S : Set (MeasureTheory.Lp ℝ 2 (weightedMeasure M))) := by
    rintro _ ⟨p,rfl⟩
    exact hsub (Submodule.mem_top)
  intro x _
  exact (closure_mono hr) (polynomial_dense M x)

/-- No completeness hypothesis on the family: its actual Hilbert basis
is constructed from the preceding density and inner product proofs. -/
def actualHilbertBasis (M : ℕ) [Fact (0 < M)] :
    HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (weightedMeasure M)) :=
  HilbertBasis.mk (actual_orthonormal M) (actual_dense_span M)

theorem actual_basis_apply (M : ℕ) [Fact (0 < M)] (n : ℕ) :
    actualHilbertBasis M n = basisVector M n := by
  exact congrFun (HilbertBasis.coe_mk (actual_orthonormal M) (actual_dense_span M)) n

theorem actual_unitary_basis (M : ℕ) [Fact (0 < M)] (n : ℕ) :
    (actualHilbertBasis M).repr.symm (lp.single 2 n (1:ℝ)) = basisVector M n := by
  rw [HilbertBasis.repr_symm_single,actual_basis_apply]

end UniformLanczos.M12AllOrderRealBasis
#print axioms UniformLanczos.M12AllOrderRealBasis.polynomial_dense
#print axioms UniformLanczos.M12AllOrderRealBasis.actual_orthonormal
#print axioms UniformLanczos.M12AllOrderRealBasis.actual_dense_span
#print axioms UniformLanczos.M12AllOrderRealBasis.actualHilbertBasis
#print axioms UniformLanczos.M12AllOrderRealBasis.actual_basis_apply
#print axioms UniformLanczos.M12AllOrderRealBasis.actual_unitary_basis
