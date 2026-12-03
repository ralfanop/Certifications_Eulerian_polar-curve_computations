import Manuscript15.PeriodicWeightedHilbert20261202
import Manuscript15.PeriodicFourierDenseRange20261202

/-! Actual compact dense injection of the weighted energy space into
the unweighted circle L2. The K-weighted pivot is separate. -/
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedEmbedding20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDenseRange20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202

variable {T : ℝ} [Fact (0 < T)]

def embedding (b : Background T) : EnergySpace b →L[ℂ] CircleL2 T :=
  (inclusion T).comp (continuousEquiv b).toContinuousLinearMap

theorem embedding_apply (b : Background T) (f : EnergySpace b) :
    embedding b f = inclusion T (toSeq b f) := rfl

theorem embedding_injective (b : Background T) : Function.Injective (embedding b) :=
  (inclusion_injective T).comp (toSeq b).injective

theorem embedding_compact (b : Background T) : IsCompactOperator (embedding b) := by
  change IsCompactOperator (inclusion T ∘ (continuousEquiv b).toContinuousLinearMap)
  exact (inclusion_compact T).comp_clm (continuousEquiv b).toContinuousLinearMap

theorem embedding_range (b : Background T) : (embedding b).range = (inclusion T).range := by
  ext x
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨toSeq b f,hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨(toSeq b).symm f,?_⟩
    change embedding b ((toSeq b).symm f) = x
    rw [embedding_apply,LinearEquiv.apply_symm_apply]
    exact hf

theorem embedding_dense (b : Background T) :
    (embedding b).range.topologicalClosure = ⊤ := by
  rw [embedding_range,inclusion_dense]

end Manuscript15.PeriodicWeightedEmbedding20261202
#print axioms Manuscript15.PeriodicWeightedEmbedding20261202.embedding_apply
#print axioms Manuscript15.PeriodicWeightedEmbedding20261202.embedding_injective
#print axioms Manuscript15.PeriodicWeightedEmbedding20261202.embedding_compact
#print axioms Manuscript15.PeriodicWeightedEmbedding20261202.embedding_range
#print axioms Manuscript15.PeriodicWeightedEmbedding20261202.embedding_dense
