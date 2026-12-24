import M15_Jost522_Minors
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Equality of the ordered Fredholm-minor integrals and the incoming
Volterra-chain integrals, for every positive order. No interchange of
infinite summation and integration is hidden in the result. -/
noncomputable section
open MeasureTheory Set BigOperators Matrix
namespace M15.Jost522.Fredholm

def orderedDomain (n : ℕ) : Set (Fin (n+1) → ℝ) := {x | Monotone x}

theorem orderedDomain_measurable (n : ℕ) : MeasurableSet (orderedDomain n) := by
  have h : orderedDomain n =
      ⋂ i : Fin (n+1), ⋂ j : Fin (n+1), ⋂ (_ : i ≤ j),
        {x : Fin (n+1) → ℝ | x i ≤ x j} := by
    ext x
    simp [orderedDomain, Monotone]
  rw [h]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact (isClosed_le (continuous_apply i) (continuous_apply j)).measurableSet

def fredholmOrderedTerm (n : ℕ) (U : ℝ → ℂ)
    (μ : Measure (Fin (n+1) → ℝ)) : ℂ :=
  ∫ x in orderedDomain n, (Matrix.of fun i j => freeGreen (x i) (x j)).det *
    ∏ j : Fin (n+1), U (x j) ∂μ

def volterraOrderedTerm (n : ℕ) (U : ℝ → ℂ)
    (μ : Measure (Fin (n+1) → ℝ)) : ℂ :=
  ∫ x in orderedDomain n, (Complex.I/2)^(n+1) *
    (∏ j : Fin n, (1-Complex.exp (2*Complex.I*((x j.succ-x j.castSucc : ℝ):ℂ)))) *
    ∏ j : Fin (n+1), U (x j) ∂μ

theorem jost_pais_ordered_term (n : ℕ) (U : ℝ → ℂ)
    (μ : Measure (Fin (n+1) → ℝ)) :
    fredholmOrderedTerm n U μ = volterraOrderedTerm n U μ := by
  unfold fredholmOrderedTerm volterraOrderedTerm
  apply setIntegral_congr_fun (orderedDomain_measurable n)
  intro x hx
  simp only [outgoing_ordered_minors n x hx]

theorem jost_pais_ordered_series (U : ℝ → ℂ)
    (μ : (n : ℕ) → Measure (Fin (n+1) → ℝ))
    (hs : Summable (fun n => fredholmOrderedTerm n U (μ n))) :
    Summable (fun n => volterraOrderedTerm n U (μ n)) ∧
    1 + ∑' n, fredholmOrderedTerm n U (μ n) =
    1 + ∑' n, volterraOrderedTerm n U (μ n) := by
  have h : (fun n => fredholmOrderedTerm n U (μ n)) =
      fun n => volterraOrderedTerm n U (μ n) := funext (fun n => jost_pais_ordered_term n U (μ n))
  rw [h] at hs ⊢
  exact ⟨hs,rfl⟩

end M15.Jost522.Fredholm
