import M15_V607F_PolynomialKernel
import M15_V607E_QuadraticVolterra

/-! Exact polynomial extraction of radial Picard coefficients; the
coefficients at order j stabilize after j substitutions. -/
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter MeasureTheory Polynomial
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

variable (μ : Measure ℝ) [SFinite μ]
variable (K : ℝ → ℝ → ℂ) (w b : ℝ → ℂ)

def picardDegree : ℕ → ℕ
  | 0 => 0
  | N+1 => 2*picardDegree N+1

theorem picardDegree_ge (N : ℕ) : N ≤ picardDegree N := by
  induction N with
  | zero => simp [picardDegree]
  | succ N ih => simp only [picardDegree]; omega

def polynomialPicard : ℕ → ℝ → ℂ[X]
  | 0 => fun t => Polynomial.C (b t)
  | N+1 => fun t => Polynomial.C (b t)+Polynomial.X*
      polynomialKernel μ K w (fun u => polynomialPicard N u * polynomialPicard N u) (2*picardDegree N) t

theorem polynomialPicard_degree (N : ℕ) (t : ℝ) :
    (polynomialPicard μ K w b N t).natDegree ≤ picardDegree N := by
  cases N with
  | zero => simp [polynomialPicard,picardDegree]
  | succ N =>
    simp only [polynomialPicard,picardDegree]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_X]
        have h := polynomialKernel_degree μ K w (fun u => polynomialPicard μ K w b N u * polynomialPicard μ K w b N u) (2*picardDegree N) t
        omega)

theorem polynomialPicard_product_degree (N : ℕ) (t : ℝ) :
    (polynomialPicard μ K w b N t * polynomialPicard μ K w b N t).natDegree ≤ 2*picardDegree N :=
  Polynomial.natDegree_mul_le.trans (by have h := polynomialPicard_degree μ K w b N t; omega)

theorem polynomialPicard_admissible (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
    (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hb : Admissible s b) (N : ℕ) : PolynomialAdmissible s (polynomialPicard μ K w b N) := by
  induction N with
  | zero => exact polynomialAdmissible_C s b hb
  | succ N ih =>
    exact polynomialAdmissible_add s (polynomialAdmissible_C s b hb)
      (polynomialAdmissible_X_mul s (polynomialAdmissible_kernel μ s K w _ _ hK hk hw hwi hs
        (polynomialAdmissible_mul s ih ih) (polynomialPicard_product_degree μ K w b N)))

theorem polynomialPicard_constant (N : ℕ) (t : ℝ) :
    (polynomialPicard μ K w b N t).coeff 0 = b t := by
  cases N <;> simp [polynomialPicard,Polynomial.coeff_X_mul_zero]

theorem polynomialPicard_step (N j : ℕ) (t : ℝ) :
    (polynomialPicard μ K w b (N+1) t).coeff (j+1) =
      applyKernel μ K w (fun u => ∑ ij ∈ Finset.antidiagonal j,
        (polynomialPicard μ K w b N u).coeff ij.1 * (polynomialPicard μ K w b N u).coeff ij.2) t := by
  simp only [polynomialPicard,Polynomial.coeff_add,Polynomial.coeff_C_ne_zero (Nat.succ_ne_zero j),zero_add,Polynomial.coeff_X_mul]
  rw [polynomialKernel_coeff_all μ K w _ _ _ _ (polynomialPicard_product_degree μ K w b N)]
  simp only [Polynomial.coeff_mul]

theorem polynomialPicard_adjacent (N : ℕ) : ∀ j ≤ N, ∀ t,
    (polynomialPicard μ K w b (N+1) t).coeff j = (polynomialPicard μ K w b N t).coeff j := by
  induction N with
  | zero =>
    intro j hj t
    have hj' : j=0 := by omega
    rw [hj',polynomialPicard_constant,polynomialPicard_constant]
  | succ N ih =>
    intro j hj t
    cases j with
    | zero => rw [polynomialPicard_constant,polynomialPicard_constant]
    | succ j =>
      rw [polynomialPicard_step,polynomialPicard_step]
      congr 1
      funext u
      apply Finset.sum_congr rfl
      intro ij hij
      have hij' := Finset.mem_antidiagonal.mp hij
      rw [ih ij.1 (by omega) u,ih ij.2 (by omega) u]

theorem polynomialPicard_stable {j N : ℕ} (hj : j ≤ N) (t : ℝ) :
    (polynomialPicard μ K w b N t).coeff j = (polynomialPicard μ K w b j t).coeff j := by
  induction N with
  | zero =>
    have he : j=0 := by omega
    rw [he]
  | succ N ih =>
    by_cases h : j ≤ N
    · rw [polynomialPicard_adjacent μ K w b N j h t,ih h]
    · have he : j=N+1 := by omega
      rw [he]

def radialCoefficient (j : ℕ) (t : ℝ) : ℂ := (polynomialPicard μ K w b j t).coeff j

theorem radialCoefficient_zero (t : ℝ) : radialCoefficient μ K w b 0 t = b t := by
  simp [radialCoefficient,polynomialPicard]

theorem radialCoefficient_succ (j : ℕ) (t : ℝ) :
    radialCoefficient μ K w b (j+1) t =
      applyKernel μ K w (fun u => ∑ ij ∈ Finset.antidiagonal j,
        radialCoefficient μ K w b ij.1 u * radialCoefficient μ K w b ij.2 u) t := by
  rw [radialCoefficient,polynomialPicard_step]
  congr 1
  funext u
  apply Finset.sum_congr rfl; intro ij hij
  have hij' := Finset.mem_antidiagonal.mp hij
  rw [polynomialPicard_stable μ K w b (show ij.1 ≤ j by omega) u,
    polynomialPicard_stable μ K w b (show ij.2 ≤ j by omega) u]
  rfl

theorem polynomialPicard_eval (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
    (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
    (hb : Admissible s b) (z : ℂ) (N : ℕ) (t : ℝ) :
    (polynomialPicard μ K w b N t).eval z = quadraticPicard μ K (fun u => z*w u) b N t := by
  induction N generalizing t with
  | zero => simp [polynomialPicard,quadraticPicard]
  | succ N ih =>
    simp only [polynomialPicard,quadraticPicard,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
    rw [polynomialKernel_eval μ s K w _ _ hK hk hwi hs
      (polynomialAdmissible_mul s (polynomialPicard_admissible μ K w b s hK hk hw hwi hs hb N)
        (polynomialPicard_admissible μ K w b s hK hk hw hwi hs hb N))
      (polynomialPicard_product_degree μ K w b N)]
    simp only [Polynomial.eval_mul,ih,pow_two]
    congr 1
    unfold applyKernel
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with u
    ring

end M15.VolterraCoefficients
