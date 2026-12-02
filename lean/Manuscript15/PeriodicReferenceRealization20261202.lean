import Manuscript15.PeriodicFourierDenseRange20261202
import Manuscript15.CoerciveCompactSpectrum20261201

/-! Concrete periodic reference realization, without density or compactness
hypotheses. This is the Fourier H1 reference form, not the variable
gravitational weighted form. -/
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped InnerProductSpace
namespace Manuscript15.PeriodicReferenceRealization20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDenseRange20261202
open Manuscript15.CoerciveFormGraph20261201
open Manuscript15.CoerciveCompactSpectrum20261201

variable (T : ℝ) [Fact (0 < T)]

def resolvent : CircleL2 T →L[ℂ] CircleL2 T :=
  inverse (inclusion T)

theorem resolvent_compact : IsCompactOperator (resolvent T) :=
  compact_inverse (inclusion T) (inclusion_compact T)

theorem resolvent_selfAdjoint : IsSelfAdjoint (resolvent T) :=
  inverse_selfAdjoint (inclusion T)

theorem resolvent_injective : Function.Injective (resolvent T) :=
  inverse_injective (inclusion T) (inclusion_dense T)

theorem resolvent_dense_range :
    (resolvent T).range.topologicalClosure = ⊤ :=
  inverse_dense_range (inclusion T) (inclusion_dense T)

theorem reference_graph_closed :
    IsClosed {p : CircleL2 T × CircleL2 T | graph (inclusion T) p.1 p.2} :=
  graph_closed (inclusion T)

theorem reference_graph_adjoint (x y : CircleL2 T) :
    (∀ u v : CircleL2 T, graph (inclusion T) u v →
      ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ) ↔ graph (inclusion T) x y :=
  graph_adjoint_iff (inclusion T) x y

theorem reference_graph_single {x y z : CircleL2 T}
    (hy : graph (inclusion T) x y) (hz : graph (inclusion T) x z) : y=z :=
  graph_single_valued (inclusion T) (inclusion_dense T) hy hz

theorem reference_complete :
    (⨆ μ : ℂ, eigenspace (resolvent T : Module.End ℂ (CircleL2 T)) μ)ᗮ = ⊥ :=
  eigenfamily_complete (inclusion T) (inclusion_compact T)

theorem reference_finite (μ : ℂ) (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (eigenspace (resolvent T : Module.End ℂ (CircleL2 T)) μ) :=
  nonzero_eigenspace_finite (inclusion T) (inclusion_compact T) μ hμ

theorem reference_eigen_transfer (μ : ℂ) (hμ : μ ≠ 0) (u : CircleL2 T)
    (hu : resolvent T u = μ • u) :
    graph (inclusion T) u (μ⁻¹ • u) :=
  inverse_eigen_to_graph (inclusion T) μ hμ u hu

end Manuscript15.PeriodicReferenceRealization20261202
#print axioms Manuscript15.PeriodicReferenceRealization20261202.resolvent_compact
#print axioms Manuscript15.PeriodicReferenceRealization20261202.resolvent_selfAdjoint
#print axioms Manuscript15.PeriodicReferenceRealization20261202.resolvent_injective
#print axioms Manuscript15.PeriodicReferenceRealization20261202.resolvent_dense_range
#print axioms Manuscript15.PeriodicReferenceRealization20261202.reference_graph_closed
#print axioms Manuscript15.PeriodicReferenceRealization20261202.reference_graph_adjoint
#print axioms Manuscript15.PeriodicReferenceRealization20261202.reference_graph_single
#print axioms Manuscript15.PeriodicReferenceRealization20261202.reference_complete
#print axioms Manuscript15.PeriodicReferenceRealization20261202.reference_finite
#print axioms Manuscript15.PeriodicReferenceRealization20261202.reference_eigen_transfer
