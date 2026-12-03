import Manuscript15.PeriodicWeightedPivotEmbedding20261202
import Manuscript15.CoerciveCompactSpectrum20261201

/-! Actual form realization on the K-weighted circle pivot.
The distributional identification with -(K F')'/K+R F is a
subsequent theorem, not assumed in this construction. -/
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.CoerciveFormGraph20261201
open Manuscript15.CoerciveCompactSpectrum20261201

variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b

def weightedInverse (b : Background T) : PivotSpace b →L[ℂ] PivotSpace b :=
  inverse (pivotEmbedding b)

def weightedGraph (b : Background T) (u f : PivotSpace b) : Prop :=
  graph (pivotEmbedding b) u f

theorem weighted_inverse_compact (b : Background T) :
    IsCompactOperator (weightedInverse b) :=
  compact_inverse (pivotEmbedding b) (pivotEmbedding_compact b)

theorem weighted_inverse_selfAdjoint (b : Background T) :
    IsSelfAdjoint (weightedInverse b) :=
  inverse_selfAdjoint (pivotEmbedding b)

theorem weighted_inverse_injective (b : Background T) :
    Function.Injective (weightedInverse b) :=
  inverse_injective (pivotEmbedding b) (pivotEmbedding_dense b)

theorem weighted_domain_dense (b : Background T) :
    (weightedInverse b).range.topologicalClosure = ⊤ :=
  inverse_dense_range (pivotEmbedding b) (pivotEmbedding_dense b)

theorem weighted_graph_closed (b : Background T) :
    IsClosed {p : PivotSpace b × PivotSpace b | weightedGraph b p.1 p.2} :=
  graph_closed (pivotEmbedding b)

theorem weighted_graph_single (b : Background T) {u f g : PivotSpace b}
    (hf : weightedGraph b u f) (hg : weightedGraph b u g) : f=g :=
  graph_single_valued (pivotEmbedding b) (pivotEmbedding_dense b) hf hg

theorem weighted_graph_adjoint (b : Background T) (x y : PivotSpace b) :
    (∀ u v : PivotSpace b, weightedGraph b u v → ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ) ↔
      weightedGraph b x y :=
  graph_adjoint_iff (pivotEmbedding b) x y

theorem weighted_graph_variational (b : Background T) (x f : PivotSpace b) :
    weightedGraph b x f ↔ ∃ u : EnergySpace b, pivotEmbedding b u = x ∧
      ∀ v : EnergySpace b, ⟪u,v⟫_ℂ = ⟪f,pivotEmbedding b v⟫_ℂ :=
  graph_weak_form (pivotEmbedding b) x f

theorem weighted_eigenfamily_complete (b : Background T) :
    (⨆ r : ℂ, eigenspace (weightedInverse b : Module.End ℂ (PivotSpace b)) r)ᗮ = ⊥ :=
  eigenfamily_complete (pivotEmbedding b) (pivotEmbedding_compact b)

theorem weighted_eigenspace_finite (b : Background T) (r : ℂ) (hr : r ≠ 0) :
    FiniteDimensional ℂ (eigenspace (weightedInverse b : Module.End ℂ (PivotSpace b)) r) :=
  nonzero_eigenspace_finite (pivotEmbedding b) (pivotEmbedding_compact b) r hr

theorem weighted_eigen_to_graph (b : Background T) (r : ℂ) (hr : r ≠ 0)
    (u : PivotSpace b) (hu : weightedInverse b u = r • u) :
    weightedGraph b u (r⁻¹ • u) :=
  inverse_eigen_to_graph (pivotEmbedding b) r hr u hu

end Manuscript15.PeriodicWeightedRealization20261202
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_inverse_compact
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_inverse_selfAdjoint
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_inverse_injective
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_domain_dense
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_graph_closed
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_graph_single
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_graph_adjoint
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_graph_variational
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_eigenfamily_complete
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_eigenspace_finite
#print axioms Manuscript15.PeriodicWeightedRealization20261202.weighted_eigen_to_graph
