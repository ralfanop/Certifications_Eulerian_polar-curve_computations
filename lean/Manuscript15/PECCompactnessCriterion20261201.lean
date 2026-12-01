import Manuscript15.ContinuousMaxwellGraph20261128
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Finite approximation criterion for the concrete solenoidal PEC field
embedding. The geometric uniform approximation hypothesis must still be
established on the domains of Lemma 10.11; this is not that lemma itself. -/

noncomputable section
open Set MeasureTheory
namespace Manuscript15.PECCompactnessCriterion20261201
open Manuscript15.ContinuousMaxwellGraph20261128

def fieldUnitImage (Ω : Set Point) (W : FieldL2 Ω →L[ℂ] FieldL2 Ω) :
    Set (FieldL2 Ω) :=
  fieldOnSolenoidal Ω W '' Metric.closedBall 0 1

theorem field_norm_bound (Ω : Set Point) (W : FieldL2 Ω →L[ℂ] FieldL2 Ω)
    (u : solenoidalGraph Ω W) :
    ‖fieldOnSolenoidal Ω W u‖ ≤ ‖fieldOnSolenoidal Ω W‖ * ‖u‖ :=
  (fieldOnSolenoidal Ω W).le_opNorm u

theorem compactness_from_uniform_approximation
    (Ω : Set Point) (W : FieldL2 Ω →L[ℂ] FieldL2 Ω)
    (P : ℕ → FieldL2 Ω →L[ℂ] FieldL2 Ω)
    (hcompact : ∀ n, TotallyBounded (P n '' fieldUnitImage Ω W))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      ∀ x ∈ fieldUnitImage Ω W, dist x (P n x) < ε) :
    TotallyBounded (fieldUnitImage Ω W) := by
  apply Metric.totallyBounded_iff.2
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨n,hn⟩ := happrox (ε/2) hhalf
  obtain ⟨t,ht,hcover⟩ := Metric.totallyBounded_iff.1 (hcompact n) (ε/2) hhalf
  refine ⟨t,ht,?_⟩
  intro x hx
  have hp : P n x ∈ P n '' fieldUnitImage Ω W := ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.1 (hcover hp)
  obtain ⟨hyt,hball⟩ := Set.mem_iUnion.1 hy
  apply Set.mem_iUnion.2
  refine ⟨y,Set.mem_iUnion.2 ⟨hyt,?_⟩⟩
  apply Metric.mem_ball.2
  have hdist := Metric.mem_ball.1 hball
  calc
    dist x y ≤ dist x (P n x) + dist (P n x) y := dist_triangle _ _ _
    _ < ε := by linarith [hn x hx]

end Manuscript15.PECCompactnessCriterion20261201

#print axioms Manuscript15.PECCompactnessCriterion20261201.fieldUnitImage
#print axioms Manuscript15.PECCompactnessCriterion20261201.field_norm_bound
#print axioms Manuscript15.PECCompactnessCriterion20261201.compactness_from_uniform_approximation
