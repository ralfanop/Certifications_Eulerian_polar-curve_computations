import Manuscript15.PeriodicPivotHilbert20261202
import Manuscript15.PeriodicWeightedEmbedding20261202

/-! Compact, injective, dense inclusion of the actual energy space
into the K-weighted pivot, not into an unweighted substitute. -/
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicWeightedEmbedding20261202
open Manuscript15.PeriodicPivotHilbert20261202

variable {T : ℝ} [Fact (0 < T)]

def pivotEmbedding (b : Background T) : EnergySpace b →L[ℂ] PivotSpace b :=
  (pivotEquiv b).symm.toContinuousLinearMap.comp (embedding b)

theorem pivotEmbedding_apply (b : Background T) (f : EnergySpace b) :
    pivotEquiv b (pivotEmbedding b f) = inclusion T (toSeq b f) := by
  change pivotEquiv b ((pivotEquiv b).symm (embedding b f)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,embedding_apply]

theorem pivotEmbedding_injective (b : Background T) :
    Function.Injective (pivotEmbedding b) :=
  (pivotEquiv b).symm.injective.comp (embedding_injective b)

theorem pivotEmbedding_compact (b : Background T) :
    IsCompactOperator (pivotEmbedding b) := by
  change IsCompactOperator ((pivotEquiv b).symm.toContinuousLinearMap ∘ embedding b)
  exact (embedding_compact b).clm_comp (pivotEquiv b).symm.toContinuousLinearMap

theorem pivotEmbedding_range (b : Background T) :
    Set.range (pivotEmbedding b) = (pivotEquiv b) ⁻¹' Set.range (embedding b) := by
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f, (pivotEquiv b).apply_symm_apply (embedding b f) |>.symm⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,(pivotEquiv b).injective (by
      change pivotEquiv b ((pivotEquiv b).symm (embedding b f)) = pivotEquiv b x
      rw [ContinuousLinearEquiv.apply_symm_apply,hf])⟩

theorem pivotEmbedding_dense (b : Background T) :
    (pivotEmbedding b).range.topologicalClosure = ⊤ := by
  have h : Dense (Set.range (embedding b)) := by
    rw [dense_iff_closure_eq]
    exact congrArg (fun s : Submodule ℂ (CircleL2 T) => (s : Set (CircleL2 T)))
      (embedding_dense b)
  have hd : Dense (Set.range (pivotEmbedding b)) := by
    rw [pivotEmbedding_range]
    exact h.preimage (pivotEquiv b).toHomeomorph.isOpenMap
  apply SetLike.coe_injective
  exact hd.closure_eq

end Manuscript15.PeriodicWeightedPivotEmbedding20261202
#print axioms Manuscript15.PeriodicWeightedPivotEmbedding20261202.pivotEmbedding_apply
#print axioms Manuscript15.PeriodicWeightedPivotEmbedding20261202.pivotEmbedding_injective
#print axioms Manuscript15.PeriodicWeightedPivotEmbedding20261202.pivotEmbedding_compact
#print axioms Manuscript15.PeriodicWeightedPivotEmbedding20261202.pivotEmbedding_range
#print axioms Manuscript15.PeriodicWeightedPivotEmbedding20261202.pivotEmbedding_dense
