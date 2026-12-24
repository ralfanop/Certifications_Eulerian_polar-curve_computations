import M15_Jost522_PermutationChambers
import M15_Jost522_Green

/-! Symmetrization of Fredholm integrals and exact cancellation of all
collision strata (also for finite measures with atoms). -/
noncomputable section
open MeasureTheory Set Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm

theorem strictChamber_integral {n : ℕ} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : Equiv.Perm (Fin n)) (f : TupleSpace n → ℂ)
    (hs : ∀ q : Equiv.Perm (Fin n), ∀ x, f (x ∘ q) = f x) :
    ∫ x in strictChamber p, f x ∂productMeasure n ν =
    ∫ x in strictChamber (Equiv.refl (Fin n)), f x ∂productMeasure n ν := by
  rw [← integral_indicator (strictChamber_measurable p),
    ← integral_indicator (strictChamber_measurable (Equiv.refl (Fin n)))]
  rw [← (permuteTuple_preserving ν p).integral_comp'
    ((strictChamber (Equiv.refl (Fin n))).indicator f)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← strictChamber_preimage p]
  by_cases hx : permuteTuple p x ∈ strictChamber (Equiv.refl (Fin n))
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (permuteTuple p) ⁻¹'
      strictChamber (Equiv.refl (Fin n)) from hx), permuteTuple_apply, hs]
  · rw [indicator_of_not_mem hx, indicator_of_not_mem (show x ∉ (permuteTuple p) ⁻¹'
      strictChamber (Equiv.refl (Fin n)) from hx)]

theorem symmetric_integral_factorial {n : ℕ} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f : TupleSpace n → ℂ) (hf : Integrable f (productMeasure n ν))
    (hs : ∀ q : Equiv.Perm (Fin n), ∀ x, f (x ∘ q) = f x)
    (hz : ∀ x, ¬ Function.Injective x → f x = 0) :
    ∫ x, f x ∂productMeasure n ν =
      (n.factorial : ℂ) * ∫ x in strictChamber (Equiv.refl (Fin n)), f x ∂productMeasure n ν := by
  let s := ⋃ p : Equiv.Perm (Fin n), strictChamber p
  have hm : MeasurableSet s := MeasurableSet.iUnion strictChamber_measurable
  have hzero : ∫ x in sᶜ, f x ∂productMeasure n ν = 0 := by
    rw [← integral_zero (α := TupleSpace n) (μ := (productMeasure n ν).restrict sᶜ) (G := ℂ)]
    apply setIntegral_congr_fun hm.compl
    intro x hx
    apply hz
    intro hi
    exact hx (by change x ∈ ⋃ p : Equiv.Perm (Fin n), strictChamber p
                 rw [strictChamber_union]; exact hi)
  have h := integral_add_compl hm hf
  rw [hzero,add_zero] at h
  rw [← h]
  change (∫ x in ⋃ p : Equiv.Perm (Fin n), strictChamber p, f x ∂productMeasure n ν) = _
  rw [integral_fintype_iUnion strictChamber_measurable (strictChamber_disjoint n) (fun _ => hf.integrableOn)]
  simp only [strictChamber_integral ν _ f hs,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

def weightedMinor {n : ℕ} (U : ℝ → ℂ) (x : TupleSpace n) : ℂ :=
  (Matrix.of fun i j => freeGreen (x i) (x j)).det * ∏ j : Fin n, U (x j)

theorem weightedMinor_perm {n : ℕ} (U : ℝ → ℂ) (p : Equiv.Perm (Fin n)) (x : TupleSpace n) :
    weightedMinor U (x ∘ p) = weightedMinor U x := by
  unfold weightedMinor
  have h : (Matrix.of fun i j => freeGreen ((x ∘ p) i) ((x ∘ p) j)) =
      (Matrix.of fun i j => freeGreen (x i) (x j)).submatrix p p := rfl
  rw [h,Matrix.det_submatrix_equiv_self]
  congr 1
  exact Equiv.prod_comp p (fun i => U (x i))

theorem weightedMinor_collision {n : ℕ} (U : ℝ → ℂ) (x : TupleSpace n)
    (hx : ¬ Function.Injective x) : weightedMinor U x = 0 := by
  classical
  unfold weightedMinor
  unfold Function.Injective at hx
  push_neg at hx
  obtain ⟨i,j,he,hne⟩ := hx
  have hd : (Matrix.of fun i j => freeGreen (x i) (x j)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    funext k
    change freeGreen (x i) (x k) = freeGreen (x j) (x k)
    rw [he]
  rw [hd,zero_mul]

theorem ordered_eq_strict_integral (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) :
    fredholmOrderedTerm n U (productMeasure (n+1) ν) =
    ∫ x in strictChamber (Equiv.refl (Fin (n+1))), weightedMinor U x ∂productMeasure (n+1) ν := by
  unfold fredholmOrderedTerm
  change (∫ x in orderedDomain n, weightedMinor U x ∂productMeasure (n+1) ν) = _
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
      rw [indicator_of_not_mem hn,weightedMinor_collision U x hi]
  · have hn : x ∉ strictChamber (Equiv.refl (Fin (n+1))) := by
      intro hc
      apply h
      exact (show StrictMono x from hc).monotone
    rw [indicator_of_not_mem h,indicator_of_not_mem hn]

end M15.Jost522.Fredholm
