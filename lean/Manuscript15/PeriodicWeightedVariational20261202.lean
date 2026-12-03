import Manuscript15.PeriodicWeightedRealization20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedVariational20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicWeightedPivot20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202

variable {T : ℝ} [Fact (0 < T)]
theorem energy_inner (b : Background T) (u v : EnergySpace b) :
    ⟪u,v⟫_ℂ = form b (toSeq b u) (toSeq b v) := rfl

theorem pivot_embedding_underlying (b : Background T) (u : EnergySpace b) :
    toL2 b (pivotEmbedding b u) = inclusion T (toSeq b u) :=
  pivotEmbedding_apply b u

theorem explicit_variational (b : Background T) (x f : PivotSpace b) :
    weightedGraph b x f ↔ ∃ u : EnergySpace b,
      inclusion T (toSeq b u) = toL2 b x ∧
      ∀ v : EnergySpace b, form b (toSeq b u) (toSeq b v) =
        pivotInner b (toL2 b f) (inclusion T (toSeq b v)) := by
  rw [weighted_graph_variational]
  constructor
  · rintro ⟨u,hu,hw⟩
    refine ⟨u,?_,?_⟩
    · rw [← pivot_embedding_underlying,hu]
    · intro v
      have h := hw v
      rw [energy_inner,pivot_inner_eq,pivot_embedding_underlying] at h
      exact h
  · rintro ⟨u,hu,hw⟩
    refine ⟨u, (toL2 b).injective ?_,?_⟩
    · rw [pivot_embedding_underlying,hu]
    · intro v
      rw [energy_inner,pivot_inner_eq,pivot_embedding_underlying]
      exact hw v

theorem graph_energy (b : Background T) (x f : PivotSpace b)
    (h : weightedGraph b x f) :
    ∃ u : EnergySpace b, pivotEmbedding b u = x ∧
      ‖u‖^2 = RCLike.re ⟪f,x⟫_ℂ := by
  obtain ⟨u,hu,hw⟩ := (weighted_graph_variational b x f).1 h
  refine ⟨u,hu,?_⟩
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hw u,hu]

theorem graph_strict_positive (b : Background T) (x f : PivotSpace b)
    (h : weightedGraph b x f) (hx : x ≠ 0) :
    0 < RCLike.re ⟪f,x⟫_ℂ := by
  obtain ⟨u,hu,he⟩ := graph_energy b x f h
  have hn : u ≠ 0 := by
    intro hz
    apply hx
    rw [← hu,hz,map_zero]
  rw [← he]
  exact pow_pos (norm_pos_iff.mpr hn) 2

end Manuscript15.PeriodicWeightedVariational20261202
#print axioms Manuscript15.PeriodicWeightedVariational20261202.energy_inner
#print axioms Manuscript15.PeriodicWeightedVariational20261202.pivot_embedding_underlying
#print axioms Manuscript15.PeriodicWeightedVariational20261202.explicit_variational
#print axioms Manuscript15.PeriodicWeightedVariational20261202.graph_energy
#print axioms Manuscript15.PeriodicWeightedVariational20261202.graph_strict_positive
