import M15_V607E_VolterraIteration
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Support

/-! A coefficientwise integral on finite polynomials. Coefficient
integrability is verified before interchanging finite sums and integrals. -/
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter MeasureTheory Polynomial
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

variable (μ : Measure ℝ) [SFinite μ]
variable (s : Set ℝ)

def Admissible (f : ℝ → ℂ) : Prop :=
  StronglyMeasurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ s, ‖f t‖ ≤ C

theorem admissible_zero : Admissible s (fun _ => 0) :=
  ⟨stronglyMeasurable_const,0,le_rfl,by simp⟩

theorem admissible_add {f g : ℝ → ℂ} (hf : Admissible s f) (hg : Admissible s g) :
    Admissible s (fun u => f u+g u) := by
  obtain ⟨hf,A,hA,hfa⟩ := hf
  obtain ⟨hg,B,hB,hgb⟩ := hg
  exact ⟨hf.add hg,A+B,by positivity,fun u hu => (norm_add_le _ _).trans (add_le_add (hfa u hu) (hgb u hu))⟩

theorem admissible_mul {f g : ℝ → ℂ} (hf : Admissible s f) (hg : Admissible s g) :
    Admissible s (fun u => f u*g u) := by
  obtain ⟨hf,A,hA,hfa⟩ := hf
  obtain ⟨hg,B,hB,hgb⟩ := hg
  exact ⟨hf.mul hg,A*B,by positivity,fun u hu => by
    rw [norm_mul]; exact mul_le_mul (hfa u hu) (hgb u hu) (norm_nonneg _) hA⟩

theorem admissible_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ I, Admissible s (f i)) : Admissible s (fun u => ∑ i ∈ I, f i u) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using admissible_zero s
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact admissible_add s (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem admissible_apply (K : ℝ → ℝ → ℂ) (w f : ℝ → ℂ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : StronglyMeasurable w) (hwi : Integrable w μ)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hf : Admissible s f) :
    Admissible s (applyKernel μ K w f) := by
  obtain ⟨hf,A,hA,hfa⟩ := hf
  refine ⟨applyKernel_meas μ K w f hK hw hf,A*(∫ u, ‖w u‖ ∂μ),?_,fun t _ => ?_⟩
  · exact mul_nonneg hA (integral_nonneg fun _ => norm_nonneg _)
  · exact applyKernel_bound μ K w f hK hk hwi hf hA (hs.mono hfa) t

def polynomialKernel (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ)
    (p : ℝ → ℂ[X]) (D : ℕ) (t : ℝ) : ℂ[X] :=
  ∑ j ∈ Finset.range (D+1), Polynomial.C (applyKernel μ K w (fun u => (p u).coeff j) t)*Polynomial.X^j

theorem polynomialKernel_degree (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ)
    (p : ℝ → ℂ[X]) (D : ℕ) (t : ℝ) : (polynomialKernel μ K w p D t).natDegree ≤ D := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have hh := Finset.mem_range.mp hi; omega)

theorem polynomialKernel_coeff (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ)
    (p : ℝ → ℂ[X]) (D j : ℕ) (t : ℝ) :
    (polynomialKernel μ K w p D t).coeff j =
      if j ≤ D then applyKernel μ K w (fun u => (p u).coeff j) t else 0 := by
  classical
  unfold polynomialKernel
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem polynomialKernel_coeff_all (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ)
    (p : ℝ → ℂ[X]) (D j : ℕ) (t : ℝ) (hd : ∀ u, (p u).natDegree ≤ D) :
    (polynomialKernel μ K w p D t).coeff j = applyKernel μ K w (fun u => (p u).coeff j) t := by
  rw [polynomialKernel_coeff]
  split_ifs with h
  · rfl
  · have he : (fun u => (p u).coeff j) = fun _ => 0 :=
      funext fun u => Polynomial.coeff_eq_zero_of_natDegree_lt ((hd u).trans_lt (lt_of_not_ge h))
    rw [he]; simp [applyKernel]

def PolynomialAdmissible (p : ℝ → ℂ[X]) : Prop := ∀ j : ℕ, Admissible s (fun u => (p u).coeff j)

theorem polynomialAdmissible_mul {p q : ℝ → ℂ[X]} (hp : PolynomialAdmissible s p)
    (hq : PolynomialAdmissible s q) : PolynomialAdmissible s (fun u => p u*q u) := by
  intro j
  have e : (fun u => (p u*q u).coeff j) = fun u => ∑ ij ∈ Finset.antidiagonal j, (p u).coeff ij.1*(q u).coeff ij.2 :=
    funext fun u => Polynomial.coeff_mul _ _ _
  rw [e]
  exact admissible_sum s _ _ (fun i _ => admissible_mul s (hp i.1) (hq i.2))

theorem polynomialAdmissible_C (b : ℝ → ℂ) (hb : Admissible s b) :
    PolynomialAdmissible s (fun u => Polynomial.C (b u)) := by
  intro j; cases j with
  | zero => simpa only [Polynomial.coeff_C_zero] using hb
  | succ j => simpa only [Polynomial.coeff_C_ne_zero (Nat.succ_ne_zero j)] using admissible_zero s

theorem polynomialAdmissible_add {p q : ℝ → ℂ[X]} (hp : PolynomialAdmissible s p)
    (hq : PolynomialAdmissible s q) : PolynomialAdmissible s (fun u => p u+q u) := by
  intro j; simp only [Polynomial.coeff_add]
  exact admissible_add s (hp j) (hq j)

theorem polynomialAdmissible_X_mul {p : ℝ → ℂ[X]} (hp : PolynomialAdmissible s p) :
    PolynomialAdmissible s (fun u => Polynomial.X*p u) := by
  intro j; cases j with
  | zero => simpa only [Polynomial.coeff_X_mul_zero] using admissible_zero s
  | succ j => simpa only [Polynomial.coeff_X_mul] using hp j

theorem polynomialAdmissible_kernel (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ) (p : ℝ → ℂ[X]) (D : ℕ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : StronglyMeasurable w) (hwi : Integrable w μ)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hp : PolynomialAdmissible s p) (hd : ∀ u, (p u).natDegree ≤ D) :
    PolynomialAdmissible s (polynomialKernel μ K w p D) := by
  intro j; simp only [polynomialKernel_coeff_all μ K w p D j _ hd]
  exact admissible_apply μ s K w _ hK hk hw hwi hs (hp j)

theorem polynomialKernel_eval (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ) (p : ℝ → ℂ[X]) (D : ℕ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hwi : Integrable w μ)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hp : PolynomialAdmissible s p) (hd : ∀ u, (p u).natDegree ≤ D)
    (z : ℂ) (t : ℝ) :
    (polynomialKernel μ K w p D t).eval z = applyKernel μ K w (fun u => (p u).eval z) t := by
  have hi (j : ℕ) : Integrable (fun u => K t u * (w u * (p u).coeff j)) μ := by
    obtain ⟨hm,A,hA,hb⟩ := hp j
    exact kernel_integrable μ K w _ hK hk hwi hm hA (hs.mono hb) t
  unfold polynomialKernel
  rw [Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  unfold applyKernel
  have he : (fun u => K t u*(w u*(p u).eval z)) =
      fun u => ∑ j ∈ Finset.range (D+1), (K t u*(w u*(p u).coeff j))*z^j := by
    funext u
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hd u)),Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj; ring
  rw [he,integral_finset_sum _ (fun j _ => (hi j).mul_const (z^j))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_mul_const]

end M15.VolterraCoefficients
