import Mathlib
noncomputable section
open MeasureTheory Filter Set
namespace Manuscript15.HausdorffDifferences
def difference (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,l => f l
  | k+1,l => difference f k l-difference f k (l+1)
theorem difference_zero (f : ℕ → ℝ) (l : ℕ) : difference f 0 l=f l := rfl
theorem difference_succ (f : ℕ → ℝ) (k l : ℕ) :
    difference f (k+1) l=difference f k l-difference f k (l+1) := rfl
def moments (ν : Measure ℝ) (l : ℕ) := ∫ x, x^l ∂ν
theorem difference_integral (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν) (k l : ℕ) :
    difference (moments ν) k l=∫ x, x^l*(1-x)^k ∂ν := by
  induction k generalizing l with
  | zero => simp [difference,moments]
  | succ k ih =>
    rw [difference_succ,ih l,ih (l+1),← integral_sub (hi k l) (hi k (l+1))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [pow_succ]; ring
theorem difference_nonnegative (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν)
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1) (k l : ℕ) :
    0 ≤ difference (moments ν) k l := by
  rw [difference_integral ν hi]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with x hx
  exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
theorem difference_strict (ν : Measure ℝ)
    (hi : ∀ k l : ℕ, Integrable (fun x : ℝ => x^l*(1-x)^k) ν)
    (hs : ∀ᵐ x ∂ν, x ∈ Ioo (0:ℝ) 1) (hν : ν ≠ 0) (k l : ℕ) :
    0 < difference (moments ν) k l := by
  rw [difference_integral ν hi]
  have hpos : ∀ᵐ x ∂ν, 0 < x^l*(1-x)^k := by
    filter_upwards [hs] with x hx
    exact mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)
  exact (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) (hi k l)).2
    (by
      have he : Function.support (fun x : ℝ => x^l*(1-x)^k) =ᵐ[ν] univ := by
        filter_upwards [hpos] with x hx
        change (x^l*(1-x)^k ≠ 0) = True
        exact propext (iff_true_intro hx.ne')
      rw [measure_congr he]
      exact pos_iff_ne_zero.mpr (fun h => hν (measure_univ_eq_zero.mp h))
      )
theorem atom_cancels (a : ℝ) (f : ℕ → ℝ) (k l : ℕ) :
    difference (fun n => a+f n) (k+1) l=difference f (k+1) l := by
  induction k generalizing l with
  | zero => simp [difference]
  | succ k ih => simp only [difference_succ (fun n => a+f n) (k+1),difference_succ f (k+1),ih]
end Manuscript15.HausdorffDifferences
#print axioms Manuscript15.HausdorffDifferences.difference_zero
#print axioms Manuscript15.HausdorffDifferences.difference_succ
#print axioms Manuscript15.HausdorffDifferences.difference_integral
#print axioms Manuscript15.HausdorffDifferences.difference_nonnegative
#print axioms Manuscript15.HausdorffDifferences.difference_strict
#print axioms Manuscript15.HausdorffDifferences.atom_cancels
