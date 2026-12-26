import M15_V607F_PolynomialRemainder
import Mathlib.Combinatorics.Enumerative.Catalan

/-! Sharp majorants from the binary-tree recursion, independent of the
degree of the finite Picard polynomial. -/
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Polynomial
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

def catalanBound (A B : ℝ) (j : ℕ) : ℝ :=
  (catalan j:ℝ)*A^j*B^(j+1)

theorem catalanBound_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (j : ℕ) :
    0 ≤ catalanBound A B j := by unfold catalanBound; positivity

theorem catalanBound_zero (A B : ℝ) : catalanBound A B 0 = B := by simp [catalanBound]

theorem catalanBound_succ (A B : ℝ) (j : ℕ) :
    A*(∑ ij ∈ Finset.antidiagonal j, catalanBound A B ij.1*catalanBound A B ij.2) =
      catalanBound A B (j+1) := by
  unfold catalanBound
  rw [catalan_succ',Nat.cast_sum]
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have h := Finset.mem_antidiagonal.mp hij
  have hb : ij.1+1+(ij.2+1)=j+1+1 := by omega
  rw [← h, pow_succ A (ij.1+ij.2), pow_add A ij.1 ij.2]
  -- Normalize exponents using the antidiagonal constraint.
  rw [← h] at hb
  rw [← hb,pow_add B (ij.1+1) (ij.2+1)]
  ring

variable (μ : Measure ℝ) [SFinite μ]
variable (K : ℝ → ℝ → ℂ) (w b : ℝ → ℂ)
variable (s : Set ℝ)
variable (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
variable (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)

include hK hk hw hwi hs

theorem radialCoefficient_admissible (hb : Admissible s b) (j : ℕ) :
    Admissible s (radialCoefficient μ K w b j) :=
  polynomialPicard_admissible μ K w b s hK hk hw hwi hs hb j j

theorem radialCoefficient_catalan_bound (hb : StronglyMeasurable b) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (j : ℕ) :
    ∀ t ∈ s, ‖radialCoefficient μ K w b j t‖ ≤ catalanBound A B j := by
  have ha := radialCoefficient_admissible μ K w b s hK hk hw hwi hs ⟨hb,B,hB,hbase⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => intro t ht; rw [radialCoefficient_zero,catalanBound_zero]; exact hbase t ht
    | succ j =>
      intro t ht
      let f := fun u => ∑ ij ∈ Finset.antidiagonal j, radialCoefficient μ K w b ij.1 u * radialCoefficient μ K w b ij.2 u
      let C := ∑ ij ∈ Finset.antidiagonal j, catalanBound A B ij.1*catalanBound A B ij.2
      have hC : 0 ≤ C := Finset.sum_nonneg fun ij _ => mul_nonneg (catalanBound_nonneg hA hB _) (catalanBound_nonneg hA hB _)
      have hf : Admissible s f := admissible_sum s _ _ (fun ij _ => admissible_mul s (ha ij.1) (ha ij.2))
      have hfb (u : ℝ) (hu : u ∈ s) : ‖f u‖ ≤ C := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum; intro ij hij
        have hij' := Finset.mem_antidiagonal.mp hij
        rw [norm_mul]
        exact mul_le_mul (ih ij.1 (by omega) u hu) (ih ij.2 (by omega) u hu)
          (norm_nonneg _) (catalanBound_nonneg hA hB _)
      rw [radialCoefficient_succ]
      change ‖applyKernel μ K w f t‖ ≤ _
      exact (applyKernel_bound μ K w f hK hk hwi hf.1 hC (hs.mono hfb) t).trans
        ((mul_le_mul_of_nonneg_left hm hC).trans_eq (by rw [mul_comm]; exact catalanBound_succ A B j))

end M15.VolterraCoefficients
