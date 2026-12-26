import M15_V607F_CatalanBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! Absolute geometric domination of the stabilized radial series.
The coefficients are profiles of a fixed kernel, not claimed to be
frequency-independent logarithmic coefficients. -/
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter MeasureTheory Topology Polynomial
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

theorem catalan_le_four_pow (j : ℕ) : catalan j ≤ 4^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [catalan_eq_centralBinom_div]
    refine (Nat.div_le_self _ _).trans ?_
    unfold Nat.centralBinom
    have h := Nat.choose_le_two_pow (2*(j+1)) (j+1) (by omega)
    exact h.le.trans_eq (by rw [pow_mul]; norm_num)

theorem catalanBound_geometric {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (j : ℕ) :
    catalanBound A B j ≤ B*(4*A*B)^j := by
  have h : (catalan j:ℝ) ≤ (4:ℝ)^j := by exact_mod_cast catalan_le_four_pow j
  unfold catalanBound
  calc
    _ ≤ (4:ℝ)^j*A^j*B^(j+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,pow_succ]; ring

variable (μ : Measure ℝ) [SFinite μ]
variable (K : ℝ → ℝ → ℂ) (w b : ℝ → ℂ)
variable (s : Set ℝ)
variable (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
variable (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
include hK hk hw hwi hs

theorem polynomialPicard_catalan_bound (hb : StronglyMeasurable b) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (N : ℕ) :
    ∀ j, ∀ t ∈ s, ‖(polynomialPicard μ K w b N t).coeff j‖ ≤ catalanBound A B j := by
  have ha := polynomialPicard_admissible μ K w b s hK hk hw hwi hs ⟨hb,B,hB,hbase⟩
  induction N with
  | zero =>
    intro j t ht
    cases j with
    | zero => simpa [polynomialPicard,catalanBound_zero] using hbase t ht
    | succ j => simpa [polynomialPicard,Polynomial.coeff_C_ne_zero] using catalanBound_nonneg hA hB (j+1)
  | succ N ih =>
    intro j t ht
    cases j with
    | zero => rw [polynomialPicard_constant,catalanBound_zero]; exact hbase t ht
    | succ j =>
      let f := fun u => ∑ ij ∈ Finset.antidiagonal j,
        (polynomialPicard μ K w b N u).coeff ij.1*(polynomialPicard μ K w b N u).coeff ij.2
      let C := ∑ ij ∈ Finset.antidiagonal j, catalanBound A B ij.1*catalanBound A B ij.2
      have hC : 0 ≤ C := Finset.sum_nonneg fun ij _ => mul_nonneg (catalanBound_nonneg hA hB _) (catalanBound_nonneg hA hB _)
      have hf : Admissible s f := admissible_sum s _ _ (fun ij _ => admissible_mul s (ha N ij.1) (ha N ij.2))
      have hfb (u : ℝ) (hu : u ∈ s) : ‖f u‖ ≤ C := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum; intro ij hij
        rw [norm_mul]
        exact mul_le_mul (ih ij.1 u hu) (ih ij.2 u hu) (norm_nonneg _) (catalanBound_nonneg hA hB _)
      rw [polynomialPicard_step]
      change ‖applyKernel μ K w f t‖ ≤ _
      exact (applyKernel_bound μ K w f hK hk hwi hf.1 hC (hs.mono hfb) t).trans
        ((mul_le_mul_of_nonneg_left hm hC).trans_eq (by rw [mul_comm]; exact catalanBound_succ A B j))

theorem radialCoefficient_summable_norm (hb : StronglyMeasurable b) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (z : ℂ) (hz : 4*A*B*‖z‖ < 1) (t : ℝ) (ht : t ∈ s) :
    Summable (fun j : ℕ => ‖radialCoefficient μ K w b j t*z^j‖) := by
  let r := 4*A*B*‖z‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hsum : Summable (fun j : ℕ => B*r^j) :=
    (hasSum_geometric_of_norm_lt_one (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr])).summable.mul_left B
  apply hsum.of_nonneg_of_le (fun j => norm_nonneg _)
  intro j
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right ((radialCoefficient_catalan_bound μ K w b s hK hk hw hwi hs
      hb hA hB hm hbase j t ht).trans (catalanBound_geometric hA hB j)) (by positivity)).trans_eq ?_
  unfold r
  rw [mul_pow]
  ring

theorem radialCoefficient_summable (hb : StronglyMeasurable b) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (z : ℂ) (hz : 4*A*B*‖z‖ < 1) (t : ℝ) (ht : t ∈ s) :
    Summable (fun j : ℕ => radialCoefficient μ K w b j t*z^j) :=
  (radialCoefficient_summable_norm μ K w b s hK hk hw hwi hs hb hA hB hm hbase z hz t ht).of_norm

end M15.VolterraCoefficients
