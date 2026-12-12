import UniformLanczos.M12AllOrderRealBasis
import UniformLanczos.ActualComplexWeightedHilbert20261201

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open UniformLanczos.M12AllOrderRealBasis UniformLanczos.M12AllOrderWeightedMeasure
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure WeightedH)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH realEmbed realPart imagPart complex_decomposition complex_inner_real complexCoordinate)
namespace UniformLanczos.M12AllOrderComplexBasis

def complexBasisVector (M : ℕ) [Fact (0 < M)] (n : ℕ) : ComplexH M :=
  realEmbed M (basisVector M n)

theorem complex_orthonormal (M : ℕ) [Fact (0 < M)] :
    Orthonormal ℂ (complexBasisVector M) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold complexBasisVector
  rw [complex_inner_real]
  have h := (orthonormal_iff_ite.mp (actual_orthonormal M)) i j
  rw [h]
  split <;> simp_all

theorem complex_dense_span (M : ℕ) [Fact (0 < M)] :
    ⊤ ≤ (Submodule.span ℂ (Set.range (complexBasisVector M))).topologicalClosure := by
  let S := (Submodule.span ℂ (Set.range (complexBasisVector M))).topologicalClosure
  have hr : ∀ v : WeightedH M, realEmbed M v ∈ S := by
    have hsub : Submodule.span ℝ (Set.range (basisVector M)) ≤
        (S.restrictScalars ℝ).comap (realEmbed M).toLinearMap := by
      apply Submodule.span_le.2
      rintro _ ⟨n,rfl⟩
      change complexBasisVector M n ∈ S
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,rfl⟩)
    have hc : IsClosed {v : WeightedH M | realEmbed M v ∈ S} :=
      (Submodule.span ℂ (Set.range (complexBasisVector M))).isClosed_topologicalClosure.preimage (realEmbed M).continuous
    intro v
    have hv : v ∈ closure (Submodule.span ℝ (Set.range (basisVector M)) : Set (WeightedH M)) :=
      actual_dense_span M (Submodule.mem_top)
    exact closure_minimal (fun x hx => hsub hx) hc hv
  intro v _
  rw [complex_decomposition M v]
  exact S.add_mem (hr _) (S.smul_mem _ (hr _))

def complexBasis (M : ℕ) [Fact (0 < M)] : HilbertBasis ℕ ℂ (ComplexH M) :=
  HilbertBasis.mk (complex_orthonormal M) (complex_dense_span M)

theorem complexBasis_apply (M : ℕ) [Fact (0 < M)] (n : ℕ) :
    complexBasis M n = complexBasisVector M n :=
  congrFun (HilbertBasis.coe_mk (complex_orthonormal M) (complex_dense_span M)) n

def complexUnitary (M : ℕ) [Fact (0 < M)] :
    ComplexH M ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2 := (complexBasis M).repr

theorem complex_unitary_on_real (M : ℕ) [Fact (0 < M)] (v : WeightedH M) (n : ℕ) :
    complexUnitary M (realEmbed M v) n = ((actualHilbertBasis M).repr v n:ℂ) := by
  unfold complexUnitary
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,complexBasis_apply,actual_basis_apply]
  exact complex_inner_real M _ _

def complexJacobi (M : ℕ) [Fact (0 < M)] :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  (complexUnitary M).toLinearIsometry.toContinuousLinearMap.comp
    ((complexCoordinate M).comp (complexUnitary M).symm.toLinearIsometry.toContinuousLinearMap)

theorem complex_intertwining (M : ℕ) [Fact (0 < M)] (v : ComplexH M) :
    complexJacobi M (complexUnitary M v) = complexUnitary M (complexCoordinate M v) := by
  simp [complexJacobi]

end UniformLanczos.M12AllOrderComplexBasis
#print axioms UniformLanczos.M12AllOrderComplexBasis.complex_orthonormal
#print axioms UniformLanczos.M12AllOrderComplexBasis.complex_dense_span
#print axioms UniformLanczos.M12AllOrderComplexBasis.complexBasis
#print axioms UniformLanczos.M12AllOrderComplexBasis.complexBasis_apply
#print axioms UniformLanczos.M12AllOrderComplexBasis.complex_unitary_on_real
#print axioms UniformLanczos.M12AllOrderComplexBasis.complex_intertwining
