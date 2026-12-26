import M15_V574E_OrderedIntegrals

/-! Complex-frequency upper-half-plane continuation. The normalized kernel
uses i/2; the physical factor 1/q is in the multiplier. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave

variable (k : UpperWave)

def weightedMinor {n : ℕ} (U : ℝ → ℂ) (x : TupleSpace n) : ℂ :=
  (Matrix.of fun i j => (freeGreen k) (x i) (x j)).det * ∏ j : Fin n, U (x j)

theorem weightedMinor_perm {n : ℕ} (U : ℝ → ℂ) (p : Equiv.Perm (Fin n)) (x : TupleSpace n) :
    (weightedMinor k) U (x ∘ p) = (weightedMinor k) U x := by
  unfold weightedMinor
  have h : (Matrix.of fun i j => (freeGreen k) ((x ∘ p) i) ((x ∘ p) j)) =
      (Matrix.of fun i j => (freeGreen k) (x i) (x j)).submatrix p p := rfl
  rw [h,Matrix.det_submatrix_equiv_self]
  congr 1
  exact Equiv.prod_comp p (fun i => U (x i))

theorem weightedMinor_collision {n : ℕ} (U : ℝ → ℂ) (x : TupleSpace n)
    (hx : ¬ Function.Injective x) : (weightedMinor k) U x = 0 := by
  classical
  unfold weightedMinor
  unfold Function.Injective at hx
  push_neg at hx
  obtain ⟨i,j,he,hne⟩ := hx
  have hd : (Matrix.of fun i j => (freeGreen k) (x i) (x j)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    funext j₀
    change (freeGreen k) (x i) (x j₀) = (freeGreen k) (x j) (x j₀)
    rw [he]
  rw [hd,zero_mul]

theorem ordered_eq_strict_integral (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) :
    (fredholmOrderedTerm k) n U (productMeasure (n+1) ν) =
    ∫ x in strictChamber (Equiv.refl (Fin (n+1))), (weightedMinor k) U x ∂productMeasure (n+1) ν := by
  unfold fredholmOrderedTerm
  change (∫ x in orderedDomain n, (weightedMinor k) U x ∂productMeasure (n+1) ν) = _
  rw [← integral_indicator (orderedDomain_measurable n),
    ← integral_indicator (strictChamber_measurable _)]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases h : x ∈ orderedDomain n
  · rw [indicator_of_mem h]
    by_cases hi : Function.Injective x
    · have hs : x ∈ strictChamber (Equiv.refl (Fin (n+1))) := by
        change StrictMono x
        intro i j hij
        exact lt_of_le_of_ne (h hij.le) (fun he => hij.ne (hi he))
      rw [indicator_of_mem hs]
    · have hn : x ∉ strictChamber (Equiv.refl (Fin (n+1))) := fun hc =>
        hi (strictChamber_injective hc)
      rw [indicator_of_not_mem hn,(weightedMinor_collision k) U x hi]
  · have hn : x ∉ strictChamber (Equiv.refl (Fin (n+1))) := by
      intro hc
      apply h
      exact (show StrictMono x from hc).monotone
    rw [indicator_of_not_mem h,indicator_of_not_mem hn]

end M15.Jost522.Fredholm.ComplexWave
