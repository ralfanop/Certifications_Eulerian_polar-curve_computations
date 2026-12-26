import M15_V574E_Minors

/-! Complex-frequency upper-half-plane continuation. The normalized kernel
uses i/2; the physical factor 1/q is in the multiplier. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave

variable (k : UpperWave)

def fredholmOrderedTerm (n : ℕ) (U : ℝ → ℂ)
    (μ : Measure (Fin (n+1) → ℝ)) : ℂ :=
  ∫ x in orderedDomain n, (Matrix.of fun i j => (freeGreen k) (x i) (x j)).det *
    ∏ j : Fin (n+1), U (x j) ∂μ

def volterraOrderedTerm (n : ℕ) (U : ℝ → ℂ)
    (μ : Measure (Fin (n+1) → ℝ)) : ℂ :=
  ∫ x in orderedDomain n, (Complex.I/2)^(n+1) *
    (∏ j : Fin n, (1-Complex.exp ((2*Complex.I*k.q)*((x j.succ-x j.castSucc : ℝ):ℂ)))) *
    ∏ j : Fin (n+1), U (x j) ∂μ

theorem jost_pais_ordered_term (n : ℕ) (U : ℝ → ℂ)
    (μ : Measure (Fin (n+1) → ℝ)) :
    (fredholmOrderedTerm k) n U μ = (volterraOrderedTerm k) n U μ := by
  unfold fredholmOrderedTerm volterraOrderedTerm
  apply setIntegral_congr_fun (orderedDomain_measurable n)
  intro x hx
  simp only [(outgoing_ordered_minors k) n x hx]

theorem jost_pais_ordered_series (U : ℝ → ℂ)
    (μ : (n : ℕ) → Measure (Fin (n+1) → ℝ))
    (hs : Summable (fun n => (fredholmOrderedTerm k) n U (μ n))) :
    Summable (fun n => (volterraOrderedTerm k) n U (μ n)) ∧
    1 + ∑' n, (fredholmOrderedTerm k) n U (μ n) =
    1 + ∑' n, (volterraOrderedTerm k) n U (μ n) := by
  have h : (fun n => (fredholmOrderedTerm k) n U (μ n)) =
      fun n => (volterraOrderedTerm k) n U (μ n) := funext (fun n => (jost_pais_ordered_term k) n U (μ n))
  rw [h] at hs ⊢
  exact ⟨hs,rfl⟩

end M15.Jost522.Fredholm.ComplexWave
