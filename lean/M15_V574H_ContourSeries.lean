import M15_V574H_ExteriorScaling

/-! Absolutely convergent full Fredholm minor series for a complex contour
with bounded affine error. Local analytic estimates use the rotated
frequency, not exponential moments of the real-axis measure. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Set Filter Topology Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave.Contour

def contourProduct (F : ℝ → ℂ) (n : ℕ) (x : TupleSpace (n+1)) (q : ℂ) : ℂ :=
    ∏ j : Fin n, gap F q (x j.succ) (x j.castSucc)

def contourProductDeriv (F : ℝ → ℂ) (n : ℕ) (x : TupleSpace (n+1)) (q : ℂ) : ℂ :=
    ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j,gap F q (x i.succ) (x i.castSucc)) * gapD F q (x j.succ) (x j.castSucc)

theorem contourProduct_deriv (F : ℝ → ℂ) (n : ℕ) (x : TupleSpace (n+1)) (q : ℂ) :
    HasDerivAt (contourProduct F n x) (contourProductDeriv F n x q) q := by
  simpa only [contourProduct,contourProductDeriv,smul_eq_mul] using
    (HasDerivAt.finset_prod (u := (Finset.univ : Finset (Fin n))) (fun j _ => gap_deriv F q (x j.succ) (x j.castSucc)))

theorem contourProductDeriv_bound (F : ℝ → ℂ) (q : ℂ) (A B : ℝ) (hA : 1 ≤ A) (_hB : 0 ≤ B)
    (hg : ∀ x y : ℝ, ‖gap F q x y‖ ≤ A) (hd : ∀ x y : ℝ, ‖gapD F q x y‖ ≤ B) (n : ℕ) (x : TupleSpace (n+1)) :
    ‖contourProductDeriv F n x q‖ ≤ (n:ℝ)*A^n*B := by
  unfold contourProductDeriv
  calc
    _ ≤ ∑ j : Fin n, ‖(∏ i ∈ Finset.univ.erase j,gap F q (x i.succ) (x i.castSucc)) * gapD F q (x j.succ) (x j.castSucc)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, A^n*B := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_prod]
      apply mul_le_mul (b:= A^n) ?_ (hd _ _) (norm_nonneg _) (by positivity)
      calc
        _ ≤ ∏ _i ∈ Finset.univ.erase j, A :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hg _ _)
        _ = A^(Finset.univ.erase j).card := by simp
        _ ≤ A^n := by
          apply pow_le_pow_right₀ hA
          exact (Finset.card_le_card (Finset.erase_subset j Finset.univ)).trans_eq (by simp)
    _ = _ := by simp; ring

def integrand (F : ℝ → ℂ) (n : ℕ) (U : ℝ → ℂ) (q : ℂ) (x : TupleSpace (n+1)) : ℂ :=
    contourProduct F n x q * (∏ j : Fin (n+1), U (x j))

def integrandDeriv (F : ℝ → ℂ) (n : ℕ) (U : ℝ → ℂ) (q : ℂ) (x : TupleSpace (n+1)) : ℂ :=
    contourProductDeriv F n x q * (∏ j : Fin (n+1), U (x j))

theorem integrand_deriv (F : ℝ → ℂ) (n : ℕ) (U : ℝ → ℂ) (q : ℂ) (x : TupleSpace (n+1)) :
    HasDerivAt (fun w => integrand F n U w x) (integrandDeriv F n U q x) q :=
  (contourProduct_deriv F n x q).mul_const _

theorem integrand_cont (F : ℝ → ℂ) (hF : Continuous F) (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (q : ℂ) :
    Continuous (integrand F n U q) := by
  unfold integrand contourProduct gap displacement
  fun_prop

theorem integrandDeriv_cont (F : ℝ → ℂ) (hF : Continuous F) (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (q : ℂ) :
    Continuous (integrandDeriv F n U q) := by
  unfold integrandDeriv contourProductDeriv gap gapD displacement
  fun_prop

theorem integrand_bound (F : ℝ → ℂ) (q : ℂ) (A : ℝ) (hg : ∀ x y : ℝ, ‖gap F q x y‖ ≤ A)
    (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) (x : TupleSpace (n+1)) :
    ‖integrand F n U q x‖ ≤ A^n*C^(n+1) := by
  unfold integrand contourProduct
  rw [norm_mul,norm_prod,norm_prod]
  have hC0 := (norm_nonneg (U 0)).trans (hC 0)
  have hA0 := (norm_nonneg (gap F q 0 0)).trans (hg 0 0)
  apply mul_le_mul (b:=A^n) ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · simpa using Finset.prod_le_prod (s:=Finset.univ) (fun (j : Fin n) _ => norm_nonneg (gap F q (x j.succ) (x j.castSucc))) (fun j _ => hg (x j.succ) (x j.castSucc))
  · simpa using Finset.prod_le_prod (s:=Finset.univ) (fun (j : Fin (n+1)) _ => norm_nonneg (U (x j))) (fun j _ => hC (x j))

theorem integrandDeriv_bound (F : ℝ → ℂ) (q : ℂ) (A B : ℝ) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ x y : ℝ, ‖gap F q x y‖ ≤ A) (hd : ∀ x y : ℝ, ‖gapD F q x y‖ ≤ B)
    (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) (x : TupleSpace (n+1)) :
    ‖integrandDeriv F n U q x‖ ≤ ((n:ℝ)*A^n*B)*C^(n+1) := by
  unfold integrandDeriv
  rw [norm_mul,norm_prod]
  have hC0 := (norm_nonneg (U 0)).trans (hC 0)
  apply mul_le_mul (contourProductDeriv_bound F q A B hA hB hg hd n x) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  simpa using Finset.prod_le_prod (s:=Finset.univ) (fun (j : Fin (n+1)) _ => norm_nonneg (U (x j))) (fun j _ => hC (x j))

theorem orderedMinor_eq (F : ℝ → ℂ) (q : ℂ) (n : ℕ) (U : ℝ → ℂ)
    (x : TupleSpace (n+1)) (hx : Monotone x) :
    weightedMinor F q U x = (Complex.I/2)^(n+1)*integrand F n U q x := by
  unfold weightedMinor integrand contourProduct gap
  rw [outgoing_ordered_minors F q n x hx]
  have he (j : Fin n) : displacement F (x j.succ) (x j.castSucc) = F (x j.succ)-F (x j.castSucc) := by
    rw [displacement_symm F (x j.succ) (x j.castSucc), displacement_ordered F (hx (Fin.castSucc_le_succ j))]
  simp_rw [he]
  ring

theorem weightedMinor_bound (F : ℝ → ℂ) (q : ℂ) (A : ℝ) (hA : 1 ≤ A)
    (hg : ∀ x y : ℝ, ‖gap F q x y‖ ≤ A)
    (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) (x : TupleSpace (n+1)) :
    ‖weightedMinor F q U x‖ ≤ (A*C)^(n+1) := by
  rw [← weightedMinor_perm F q U (Tuple.sort x) x,orderedMinor_eq F q n U _ (Tuple.monotone_sort x)]
  rw [norm_mul,norm_pow,norm_div,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
  have hC0 := (norm_nonneg (U 0)).trans (hC 0)
  calc
    _ ≤ 1*(A^n*C^(n+1)) := mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (integrand_bound F q A hg n U C hC _) (norm_nonneg _) (by norm_num)
    _ ≤ _ := by rw [one_mul,mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (Nat.le_succ _)) (by positivity)

def orderedIntegral (F : ℝ → ℂ) (n : ℕ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) :=
    ∫ x in orderedDomain n, integrand F n U q x ∂productMeasure (n+1) ν

def term (F : ℝ → ℂ) (n : ℕ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) :=
    (Complex.I/(2*q))^(n+1)*orderedIntegral F n ν U q

def physicalMinor (F : ℝ → ℂ) (q : ℂ) (U : ℝ → ℂ) {n : ℕ} (x : TupleSpace n) :=
    (Matrix.of fun i j => (freeGreen F q) (x i) (x j) / q * U (x j)).det

theorem physicalMinor_eq (F : ℝ → ℂ) (q : ℂ) (U : ℝ → ℂ) {n : ℕ} (x : TupleSpace n) :
    physicalMinor F q U x = weightedMinor F q (fun x => U x/q) x := by
  unfold physicalMinor weightedMinor
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => freeGreen F q (x i) (x j)
  let w : Fin n → ℂ := fun j => U (x j)/q
  have he : (Matrix.of fun i j => freeGreen F q (x i) (x j)/q*U (x j)) =
      Matrix.of fun i j => w j*A i j := by
    ext i j
    change freeGreen F q (x i) (x j)/q*U (x j) = (U (x j)/q)*freeGreen F q (x i) (x j)
    ring
  rw [he,Matrix.det_mul_row,mul_comm]

def fullTerm (F : ℝ → ℂ) (n : ℕ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) :=
    (∫ x, physicalMinor F q U x ∂productMeasure (n+1) ν)/((n+1).factorial:ℂ)

theorem term_eq_full (F : ℝ → ℂ) (hF : Continuous F) (q : ℂ) (A : ℝ) (hA : 1 ≤ A)
    (hg : ∀ x y : ℝ, ‖gap F q x y‖ ≤ A)
    (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ)
    (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    term F n ν U q = fullTerm F n ν U q := by
  unfold fullTerm
  simp_rw [physicalMinor_eq]
  let w : ℝ → ℂ := fun x => U x/q
  have hw : Continuous w := hU.div_const _
  have hcw : ∀ x, ‖w x‖ ≤ C/‖q‖ := fun x => by
    dsimp [w]; rw [norm_div]; exact div_le_div_of_nonneg_right (hC x) (norm_nonneg _)
  have hi : Integrable (weightedMinor F q (n:=n+1) w) (productMeasure (n+1) ν) :=
    (integrable_const ((A*(C/‖q‖))^(n+1))).mono'
      (weightedMinor_cont F q hF w hw).aestronglyMeasurable
      (ae_of_all _ (weightedMinor_bound F q A hA hg n w (C/‖q‖) hcw))
  change _ = (∫ x, weightedMinor F q w x ∂productMeasure (n+1) ν)/_
  rw [symmetric_integral_factorial ν (weightedMinor F q w) hi
    (weightedMinor_perm F q w) (weightedMinor_collision F q w),← ordered_eq_strict_integral]
  have hn : ((n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n+1))
  rw [mul_div_cancel_left₀ _ hn]
  unfold term orderedIntegral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (orderedDomain_measurable n)
  intro x hx
  rw [orderedMinor_eq F q n w x hx]
  unfold integrand w
  simp_rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have he : Complex.I/(2*q) = (Complex.I/2)/q := by ring
  rw [he,div_pow]
  ring

theorem term_bound (F : ℝ → ℂ) (hF : Continuous F) (q : ℂ) (A : ℝ) (hA : 1 ≤ A)
    (hg : ∀ x y : ℝ, ‖gap F q x y‖ ≤ A)
    (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ)
    (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    ‖term F n ν U q‖ ≤ ((A*(C/‖q‖)*ν.real univ)^(n+1))/((n+1).factorial:ℝ) := by
  rw [term_eq_full F hF q A hA hg n ν U hU C hC]
  unfold fullTerm
  simp_rw [physicalMinor_eq]
  rw [norm_div]
  norm_cast
  have hw : ∀ x, ‖U x/q‖ ≤ C/‖q‖ := fun x => by
    rw [norm_div]; exact div_le_div_of_nonneg_right (hC x) (norm_nonneg _)
  have hh := norm_integral_le_of_norm_le (integrable_const ((A*(C/‖q‖))^(n+1)))
      (ae_of_all (productMeasure (n+1) ν) (weightedMinor_bound F q A hA hg n _ _ hw))
  rw [integral_const,smul_eq_mul,productMeasure_mass] at hh
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_pow,mul_comm ((A * (C / ‖q‖))^(n+1))]
  exact hh

def determinant (F : ℝ → ℂ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) :=
    1+∑' n : ℕ, term F n ν U q

theorem term_summable (a : ℂ) (E : ℝ → ℂ) (hEcont : Continuous E) (M : ℝ)
    (hE : ∀ x, ‖E x‖ ≤ M) (q : ℂ) (hq : q ∈ tilted a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) (hU : Continuous U)
    (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    Summable (fun n => ‖term (affine a E) n ν U q‖) := by
  let A := 1 + Real.exp (4*‖q‖*M)
  have hA : 1 ≤ A := by dsimp [A]; linarith [Real.exp_pos (4*‖q‖*M)]
  have hF : Continuous (affine a E) := (continuous_const.mul Complex.continuous_ofReal).add hEcont
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
    term_bound _ hF q A hA (affine_gap_bound a E M ‖q‖ hE q le_rfl (le_of_lt hq)) n ν U hU C hC)
  exact (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (A*(C/‖q‖)*ν.real univ))

end M15.Jost522.Fredholm.ComplexWave.Contour
