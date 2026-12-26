import M15_V607F_CoefficientStability

/-! Two independent truncation indices: stabilized radial order j and
polynomial source order L. Every radial coefficient is a finite
polynomial of degree at most (j+1)L in the second variable. -/
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter MeasureTheory Polynomial
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

variable (μ : Measure ℝ) [SFinite μ]
variable (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ) (bP : ℝ → ℂ[X]) (L : ℕ)

def sourcePolynomialCoefficient : (j : ℕ) → ℝ → ℂ[X]
  | 0 => bP
  | j+1 => fun t => polynomialKernel μ K w (fun u =>
      ∑ i : Fin (j+1), sourcePolynomialCoefficient i.val u *
        sourcePolynomialCoefficient (j-i.val) u) ((j+2)*L) t
termination_by j => j
decreasing_by all_goals have hi := i.isLt; omega

theorem sourcePolynomialCoefficient_zero (t : ℝ) :
    sourcePolynomialCoefficient μ K w bP L 0 t=bP t := by rw [sourcePolynomialCoefficient]

theorem sourcePolynomialCoefficient_succ (j : ℕ) (t : ℝ) :
    sourcePolynomialCoefficient μ K w bP L (j+1) t =
      polynomialKernel μ K w (fun u => ∑ i : Fin (j+1),
        sourcePolynomialCoefficient μ K w bP L i.val u *
        sourcePolynomialCoefficient μ K w bP L (j-i.val) u) ((j+2)*L) t := by
  rw [sourcePolynomialCoefficient]

theorem sourcePolynomialCoefficient_degree (hD : ∀ t, (bP t).natDegree ≤ L)
    (j : ℕ) (t : ℝ) : (sourcePolynomialCoefficient μ K w bP L j t).natDegree ≤ (j+1)*L := by
  cases j with
  | zero => simpa [sourcePolynomialCoefficient_zero] using hD t
  | succ j => rw [sourcePolynomialCoefficient_succ]; exact polynomialKernel_degree μ K w _ _ t

theorem sourcePolynomialCoefficient_product_degree (hD : ∀ t, (bP t).natDegree ≤ L)
    (j : ℕ) (u : ℝ) :
    (∑ i : Fin (j+1), sourcePolynomialCoefficient μ K w bP L i.val u *
        sourcePolynomialCoefficient μ K w bP L (j-i.val) u).natDegree ≤ (j+2)*L := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have h := i.isLt
  have he : (i.val+1)+(j-i.val+1)=j+2 := by omega
  apply Polynomial.natDegree_mul_le.trans
  exact (add_le_add (sourcePolynomialCoefficient_degree μ K w bP L hD i.val u)
    (sourcePolynomialCoefficient_degree μ K w bP L hD (j-i.val) u)).trans_eq
    (by rw [← Nat.add_mul,he])

theorem polynomialAdmissible_sum (s : Set ℝ) {ι : Type*} (I : Finset ι)
    (p : ι → ℝ → ℂ[X]) (hp : ∀ i ∈ I, PolynomialAdmissible s (p i)) :
    PolynomialAdmissible s (fun u => ∑ i ∈ I, p i u) := by
  intro j
  simp only [Polynomial.finset_sum_coeff]
  exact admissible_sum s I _ (fun i hi => hp i hi j)

variable (s : Set ℝ)
variable (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
variable (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
include hK hk hw hwi hs

theorem sourcePolynomialCoefficient_admissible (hb : PolynomialAdmissible s bP)
    (hD : ∀ u, (bP u).natDegree ≤ L) (j : ℕ) :
    PolynomialAdmissible s (sourcePolynomialCoefficient μ K w bP L j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [show sourcePolynomialCoefficient μ K w bP L 0 = bP from funext (sourcePolynomialCoefficient_zero μ K w bP L)]; exact hb
    | succ j =>
      have he : sourcePolynomialCoefficient μ K w bP L (j+1) =
          polynomialKernel μ K w (fun u => ∑ i : Fin (j+1),
            sourcePolynomialCoefficient μ K w bP L i.val u *
            sourcePolynomialCoefficient μ K w bP L (j-i.val) u) ((j+2)*L) :=
        funext (sourcePolynomialCoefficient_succ μ K w bP L j)
      rw [he]
      apply polynomialAdmissible_kernel μ s K w _ _ hK hk hw hwi hs
      · exact polynomialAdmissible_sum s Finset.univ _ (fun i _ =>
          polynomialAdmissible_mul s (ih i.val (by have := i.isLt; omega)) (ih (j-i.val) (by omega)))
      · exact sourcePolynomialCoefficient_product_degree μ K w bP L hD j

theorem sourcePolynomialCoefficient_eval (hb : PolynomialAdmissible s bP)
    (hD : ∀ u, (bP u).natDegree ≤ L) (z : ℂ) (j : ℕ) :
    ∀ t, (sourcePolynomialCoefficient μ K w bP L j t).eval z =
      radialCoefficient μ K w (fun u => (bP u).eval z) j t := by
  have ha := sourcePolynomialCoefficient_admissible μ K w bP L s hK hk hw hwi hs hb hD
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => intro t; rw [sourcePolynomialCoefficient_zero,radialCoefficient_zero]
    | succ j =>
      intro t
      rw [sourcePolynomialCoefficient_succ,radialCoefficient_succ]
      rw [polynomialKernel_eval μ s K w _ _ hK hk hwi hs
        (polynomialAdmissible_sum s Finset.univ _ (fun i _ =>
          polynomialAdmissible_mul s (ha i.val) (ha (j-i.val))))
        (sourcePolynomialCoefficient_product_degree μ K w bP L hD j)]
      congr 1
      funext u
      rw [Polynomial.eval_finset_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => radialCoefficient μ K w (fun u => (bP u).eval z) a u *
          radialCoefficient μ K w (fun u => (bP u).eval z) b u) j,Finset.sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Polynomial.eval_mul,ih i.val (by have := i.isLt; omega),ih (j-i.val) (by omega)]

end M15.VolterraCoefficients
