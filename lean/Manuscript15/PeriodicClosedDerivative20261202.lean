import Manuscript15.PeriodicSpectralGreen20261202
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Closed graph of the actual spectral derivative on the circle.
The graph is the range of an isometry from a complete Hilbert space.
The physical time derivative is obtained by a nonzero rescaling. -/
noncomputable section
open MeasureTheory AddCircle Set
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicClosedDerivative20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202

variable (T : ℝ) [Fact (0 < T)]

abbrev PairL2 := WithLp 2 (CircleL2 T × CircleL2 T)

def graphMap : Seq →ₗ[ℂ] PairL2 T :=
  (WithLp.linearEquiv 2 ℂ (CircleL2 T × CircleL2 T)).symm.toLinearMap.comp
    ((inclusion T).toLinearMap.prod (angularDerivative T).toLinearMap)

theorem graphMap_fst (f : Seq) :
    (WithLp.ofLp (graphMap T f)).1 = inclusion T f := rfl

theorem graphMap_snd (f : Seq) :
    (WithLp.ofLp (graphMap T f)).2 = angularDerivative T f := rfl

theorem graphMap_norm (f : Seq) : ‖graphMap T f‖ = ‖f‖ := by
  have h : ‖graphMap T f‖^2 = ‖f‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖inclusion T f‖^2+‖angularDerivative T f‖^2 = ‖f‖^2
    exact spectral_energy_identity T f
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def graphIsometry : Seq →ₗᵢ[ℂ] PairL2 T :=
  { graphMap T with norm_map' := graphMap_norm T }

theorem angularGraph_closed :
    IsClosed (Set.range (graphIsometry T)) :=
  (graphIsometry T).isometry.isClosedEmbedding.isClosed_range

theorem angularGraph_ordinary_closed :
    IsClosed {p : CircleL2 T × CircleL2 T |
      ∃ f : Seq, inclusion T f = p.1 ∧ angularDerivative T f = p.2} := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ (CircleL2 T) (CircleL2 T)
  have h := (angularGraph_closed T).preimage e.symm.continuous
  convert h using 1
  ext p
  constructor
  · rintro ⟨f,hf,hg⟩
    change ∃ f, graphIsometry T f = e.symm p
    refine ⟨f, e.injective ?_⟩
    apply Prod.ext
    · exact hf
    · exact hg
  · rintro ⟨f,hf⟩
    refine ⟨f,?_,?_⟩
    · exact congrArg (fun x => (e x).1) hf
    · exact congrArg (fun x => (e x).2) hf

theorem angularGraph_single {x y z : CircleL2 T}
    (hy : ∃ f : Seq, inclusion T f = x ∧ angularDerivative T f = y)
    (hz : ∃ g : Seq, inclusion T g = x ∧ angularDerivative T g = z) : y=z := by
  obtain ⟨f,hf,hfy⟩ := hy
  obtain ⟨g,hg,hgz⟩ := hz
  have he := inclusion_injective T (hf.trans hg.symm)
  rw [← hfy,← hgz,he]

theorem angularGraph_domain (x : CircleL2 T) :
    (∃ y : CircleL2 T, ∃ f : Seq, inclusion T f = x ∧ angularDerivative T f = y) ↔
      spectralH1 T x := by
  rw [← inclusion_range]
  constructor
  · rintro ⟨y,f,hf,_⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨angularDerivative T f,f,hf,rfl⟩

end Manuscript15.PeriodicClosedDerivative20261202
#print axioms Manuscript15.PeriodicClosedDerivative20261202.graphMap_fst
#print axioms Manuscript15.PeriodicClosedDerivative20261202.graphMap_snd
#print axioms Manuscript15.PeriodicClosedDerivative20261202.graphMap_norm
#print axioms Manuscript15.PeriodicClosedDerivative20261202.angularGraph_closed
#print axioms Manuscript15.PeriodicClosedDerivative20261202.angularGraph_ordinary_closed
#print axioms Manuscript15.PeriodicClosedDerivative20261202.angularGraph_single
#print axioms Manuscript15.PeriodicClosedDerivative20261202.angularGraph_domain
