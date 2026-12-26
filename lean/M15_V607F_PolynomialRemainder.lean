import M15_V607F_PolynomialPicard
import M15_V607E_MixedRemainder

/-! Uniform finite-degree coefficient bounds and remainder after retaining
only stabilized coefficients. No convergence of an infinite formal
series is presumed in this finite-order result. -/
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter MeasureTheory Polynomial Topology
namespace M15.VolterraCoefficients
open M15.VolterraRemainder
variable (μ : Measure ℝ) [SFinite μ]
variable (K : ℝ → ℝ → ℂ) (w b : ℝ → ℂ)

def polynomialBound (A B : ℝ) : ℕ → ℝ
  | 0 => B
  | N+1 => B + A*(2*(picardDegree N:ℝ)+1)*(polynomialBound A B N)^2

theorem polynomialBound_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) :
    0 ≤ polynomialBound A B N := by
  cases N <;> simp only [polynomialBound] <;> positivity

theorem polynomialBound_ge_base {A B : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    B ≤ polynomialBound A B N := by
  cases N with
  | zero => rfl
  | succ N => simp only [polynomialBound]; linarith [mul_nonneg (show 0 ≤ A*(2*(picardDegree N:ℝ)+1) by positivity) (sq_nonneg (polynomialBound A B N))]

theorem polynomialPicard_coeff_bound (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
    (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hb : StronglyMeasurable b) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : (∫ u, ‖w u‖ ∂μ) ≤ A) (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (N : ℕ) :
    ∀ j, ∀ t ∈ s, ‖(polynomialPicard μ K w b N t).coeff j‖ ≤ polynomialBound A B N := by
  have hba : Admissible s b := ⟨hb,B,hB,hbase⟩
  induction N with
  | zero =>
    intro j t ht
    cases j with
    | zero => simpa [polynomialPicard,polynomialBound] using hbase t ht
    | succ j => simpa [polynomialPicard,polynomialBound,Polynomial.coeff_C_ne_zero] using hB
  | succ N ih =>
    intro j t ht
    cases j with
    | zero => rw [polynomialPicard_constant]; exact (hbase t ht).trans (polynomialBound_ge_base hA _)
    | succ j =>
      by_cases hj : j ≤ 2*picardDegree N
      · let E := polynomialBound A B N
        have hE : 0 ≤ E := polynomialBound_nonneg hA hB N
        let f := fun u => ∑ ij ∈ Finset.antidiagonal j,
          (polynomialPicard μ K w b N u).coeff ij.1 * (polynomialPicard μ K w b N u).coeff ij.2
        have hpm := polynomialPicard_admissible μ K w b s hK hk hw hwi hs hba N
        have hf : Admissible s f := admissible_sum s _ _ (fun ij _ => admissible_mul s (hpm ij.1) (hpm ij.2))
        have hfb (u : ℝ) (hu : u ∈ s) : ‖f u‖ ≤ (2*(picardDegree N:ℝ)+1)*E^2 := by
          have hsum : ‖f u‖ ≤ ∑ ij ∈ Finset.antidiagonal j, E^2 := by
            unfold f
            apply (norm_sum_le _ _).trans
            apply Finset.sum_le_sum
            intro ij hij
            rw [norm_mul,pow_two]
            exact mul_le_mul (ih ij.1 u hu) (ih ij.2 u hu) (norm_nonneg _) hE
          refine hsum.trans ?_
          rw [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_succ]
          have hj' : (j:ℝ) ≤ 2*(picardDegree N:ℝ) := by exact_mod_cast hj
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg E)
        rw [polynomialPicard_step]
        change ‖applyKernel μ K w f t‖ ≤ _
        have hh := applyKernel_bound μ K w f hK hk hwi hf.1 (E:=(2*(picardDegree N:ℝ)+1)*E^2)
          (by positivity) (hs.mono hfb) t
        refine hh.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2*(picardDegree N:ℝ)+1)*E^2)).trans ?_)
        change (2*(picardDegree N:ℝ)+1)*E^2*A ≤ B+A*(2*(picardDegree N:ℝ)+1)*E^2
        linarith
      · have hz : (polynomialPicard μ K w b (N+1) t).coeff (j+1)=0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt ((polynomialPicard_degree μ K w b (N+1) t).trans_lt (by simp only [picardDegree]; omega))
        rw [hz,norm_zero]
        exact polynomialBound_nonneg hA hB _

theorem radialCoefficient_bound (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
    (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hb : StronglyMeasurable b) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : (∫ u, ‖w u‖ ∂μ) ≤ A) (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (j : ℕ) (t : ℝ) (ht : t ∈ s) :
    ‖radialCoefficient μ K w b j t‖ ≤ polynomialBound A B j :=
  polynomialPicard_coeff_bound μ K w b s hK hk hw hwi hs hb hA hB hm hbase j j t ht

def radialTruncation (N : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (N+1), radialCoefficient μ K w b j t * z^j

theorem polynomialPicard_truncation (N : ℕ) (z : ℂ) (t : ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hz : ‖z‖ ≤ 1) (hb : ∀ j, ‖(polynomialPicard μ K w b N t).coeff j‖ ≤ Q) :
    ‖(polynomialPicard μ K w b N t).eval z-radialTruncation μ K w b N z t‖ ≤
      ((picardDegree N-N:ℕ):ℝ)*Q*‖z‖^(N+1) := by
  let p := polynomialPicard μ K w b N t
  let D := picardDegree N
  have hd := picardDegree_ge N
  have he : D+1=(N+1)+(D-N) := by dsimp [D]; omega
  have hhead : (∑ j ∈ Finset.range (N+1), p.coeff j * z^j) = radialTruncation μ K w b N z t := by
    unfold radialTruncation
    apply Finset.sum_congr rfl
    intro j hj
    rw [polynomialPicard_stable μ K w b (show j ≤ N by have := Finset.mem_range.mp hj; omega) t]
    rfl
  change ‖p.eval z-radialTruncation μ K w b N z t‖ ≤ _
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < D+1 from Nat.lt_succ_of_le (polynomialPicard_degree μ K w b N t)),he,Finset.sum_range_add,hhead,add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ Finset.range (D-N), ‖p.coeff (N+1+i)*z^(N+1+i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (D-N), Q*‖z‖^(N+1) := by
      apply Finset.sum_le_sum; intro i hi
      rw [norm_mul,norm_pow,pow_add]
      apply mul_le_mul (hb _) _ (by positivity) hQ
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (by positivity)).trans_eq (mul_one _)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; dsimp [D]; ring

/-- The actual nonlinear Picard remainder plus deletion of the higher
polynomial degrees gives an order N+1 radial error. -/
theorem coefficientTruncation_error (s : Set ℝ) (f : ℝ → ℂ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
    (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hb : StronglyMeasurable b) (hf : StronglyMeasurable f) {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (hbaseR : ∀ u ∈ s, ‖b u‖ ≤ R/2)
    (hfb : ∀ u ∈ s, ‖f u‖ ≤ R) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hc : (‖z‖*A)*R ≤ 1/2)
    (he : ∀ t ∈ s, f t=b t+applyKernel μ K (fun u => z*w u) (fun u => f u^2) t)
    (N : ℕ) (t : ℝ) (ht : t ∈ s) :
    ‖f t-radialTruncation μ K w b N z t‖ ≤
      (A*R^2*(2*R*A)^N+((picardDegree N-N:ℕ):ℝ)*polynomialBound A B N)*‖z‖^(N+1) := by
  have hmass : (∫ u, ‖z*w u‖ ∂μ) ≤ ‖z‖*A := by
    simp only [norm_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg z)
  have h1 := quadraticPicard_error μ K (fun u => z*w u) b f s hK hk
    (stronglyMeasurable_const.mul hw) (hwi.const_mul z) hb hf hs hR (by positivity) hc hmass hbaseR hfb he N t ht
  have h2 := polynomialPicard_truncation μ K w b N z t _ (polynomialBound_nonneg hA hB N) hz
    (fun j => polynomialPicard_coeff_bound μ K w b s hK hk hw hwi hs hb hA hB hm hbase N j t ht)
  rw [polynomialPicard_eval μ K w b s hK hk hw hwi hs ⟨hb,B,hB,hbase⟩] at h2
  calc
    _ ≤ ‖f t-quadraticPicard μ K (fun u => z*w u) b N t‖+
        ‖quadraticPicard μ K (fun u => z*w u) b N t-radialTruncation μ K w b N z t‖ := by
      convert norm_add_le (f t-quadraticPicard μ K (fun u => z*w u) b N t)
        (quadraticPicard μ K (fun u => z*w u) b N t-radialTruncation μ K w b N z t) using 1 <;> ring
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by
      rw [show 2*R*(‖z‖*A)=2*R*A*‖z‖ by ring,mul_pow,pow_succ]; ring)

end M15.VolterraCoefficients
