import M15_V574E_SymmetricMinor

/-! Complex-frequency upper-half-plane continuation. The normalized kernel
uses i/2; the physical factor 1/q is in the multiplier. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave

variable (k : UpperWave)

theorem freeGreen_cont : Continuous (fun q : ℝ × ℝ => (freeGreen k) q.1 q.2) := by
  unfold freeGreen waveKernel
  fun_prop

theorem weightedMinor_cont {n : ℕ} (U : ℝ → ℂ) (hU : Continuous U) :
    Continuous (weightedMinor k (n:=n) U) := by
  unfold weightedMinor
  have hg : Continuous (fun x : TupleSpace n => Matrix.of fun i j => (freeGreen k) (x i) (x j)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun x : TupleSpace n => (freeGreen k) (x i) (x j))
    have hi : Continuous (fun x : TupleSpace n => x i) := continuous_apply i
    have hj : Continuous (fun x : TupleSpace n => x j) := continuous_apply j
    unfold freeGreen waveKernel
    have hs : Continuous (fun x : TupleSpace n => x i - x j) := hi.sub hj
    have ha : Continuous (fun x : TupleSpace n => |x i - x j|) := hs.abs
    have hc : Continuous (fun x : TupleSpace n => ((|x i - x j| : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ha
    have he : Continuous (fun x : TupleSpace n => (Complex.I*k.q)*((|x i - x j| : ℝ) : ℂ)) :=
      continuous_const.mul hc
    have hExp : Continuous (fun x : TupleSpace n => Complex.exp ((Complex.I*k.q)*((|x i - x j| : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp he
    exact continuous_const.mul hExp
  have hd : Continuous (fun x : TupleSpace n => (Matrix.of fun i j => (freeGreen k) (x i) (x j)).det) :=
    Continuous.matrix_det hg
  have hp : Continuous (fun x : TupleSpace n => ∏ j : Fin n, U (x j)) :=
    continuous_finset_prod (f := fun j (x : TupleSpace n) => U (x j)) Finset.univ (fun j _ => hU.comp (continuous_apply j))
  exact hd.mul hp

theorem gap_norm_le_two (s : ℝ) (hs : 0 ≤ s) : ‖1-Complex.exp ((2*Complex.I*k.q)*(s:ℂ))‖ ≤ 2 := by
  have he : ‖Complex.exp ((2*Complex.I*k.q)*(s:ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    norm_num
    nlinarith [mul_nonneg k.im_nonneg hs]
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖Complex.exp ((2*Complex.I*k.q)*(s:ℂ))‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith
theorem ordered_matrix_norm_le (n : ℕ) (x : TupleSpace (n+1)) (hx : Monotone x) :
    ‖(Matrix.of fun i j => (freeGreen k) (x i) (x j)).det‖ ≤ 1/2 := by
  rw [(outgoing_ordered_minors k) n x hx, norm_mul, norm_pow, norm_div, Complex.norm_I, norm_prod]
  rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have hp : (∏ j : Fin n, ‖1-Complex.exp ((2*Complex.I*k.q)*((x j.succ-x j.castSucc : ℝ):ℂ))‖) ≤
      (2:ℝ)^n := by
    calc
      _ ≤ ∏ _j : Fin n, (2:ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun j _ => (gap_norm_le_two k) _ (sub_nonneg.mpr (hx (Fin.castSucc_le_succ j))))
      _ = _ := by simp
  calc
    _ ≤ (1/2:ℝ)^(n+1)*2^n := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 1/2 := by rw [pow_succ, mul_comm ((1/2:ℝ)^n) _, mul_assoc, ← mul_pow]; norm_num

theorem weightedMinor_bound (n : ℕ) (U : ℝ → ℂ) (C : ℝ) (hC : ∀ t, ‖U t‖ ≤ C)
    (x : TupleSpace (n+1)) : ‖(weightedMinor k) U x‖ ≤ (1/2)*C^(n+1) := by
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  rw [← (weightedMinor_perm k) U (Tuple.sort x) x]
  unfold weightedMinor
  rw [norm_mul,norm_prod]
  have hp : (∏ j : Fin (n+1), ‖U ((x ∘ Tuple.sort x) j)‖) ≤ C^(n+1) := by
    calc
      _ ≤ ∏ _j : Fin (n+1), C := Finset.prod_le_prod
        (fun _ _ => norm_nonneg _) (fun j _ => hC _)
      _ = _ := by simp
  exact mul_le_mul ((ordered_matrix_norm_le k) n _ (Tuple.monotone_sort x)) hp
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)

theorem weightedMinor_integrable (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    Integrable (weightedMinor k (n:=n+1) U) (productMeasure (n+1) ν) :=
  (integrable_const ((1/2)*C^(n+1))).mono' ((weightedMinor_cont k) U hU).aestronglyMeasurable
    (ae_of_all _ ((weightedMinor_bound k) n U C hC))

def fullFredholmTerm (n : ℕ) (ν : Measure ℝ) (U : ℝ → ℂ) : ℂ :=
  (∫ x, weightedMinor k (n:=n+1) U x ∂productMeasure (n+1) ν) /
    ((n+1).factorial : ℂ)

theorem fullFredholm_eq_ordered (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    (fullFredholmTerm k) n ν U = (fredholmOrderedTerm k) n U (productMeasure (n+1) ν) := by
  unfold fullFredholmTerm
  rw [symmetric_integral_factorial ν ((weightedMinor k) U)
    ((weightedMinor_integrable k) n ν U hU C hC) ((weightedMinor_perm k) U)
    ((weightedMinor_collision k) U),ordered_eq_strict_integral]
  have hn : ((n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n+1))
  exact mul_div_cancel_left₀ _ hn

theorem orderedTerm_bound (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    ‖(fredholmOrderedTerm k) n U (productMeasure (n+1) ν)‖ ≤
      (1/2) * ((C*ν.real univ)^(n+1)/((n+1).factorial : ℝ)) := by
  rw [ordered_eq_strict_integral]
  have h0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  calc
    _ ≤ ((1/2)*C^(n+1)) * (productMeasure (n+1) ν).real
        (strictChamber (Equiv.refl (Fin (n+1)))) :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => (weightedMinor_bound k) n U C hC x)
    _ ≤ ((1/2)*C^(n+1)) * ((ν.real univ)^(n+1)/((n+1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (strictChamber_factorial_bound (n+1) ν) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem orderedTerm_norm_summable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    Summable (fun n => ‖(fredholmOrderedTerm k) n U (productMeasure (n+1) ν)‖) := by
  have hs := ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (C*ν.real univ))).mul_left (1/2:ℝ)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (orderedTerm_bound k) n ν U C hC) hs

theorem fullFredholm_norm_summable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    Summable (fun n => ‖(fullFredholmTerm k) n ν U‖) := by
  simp only [(fullFredholm_eq_ordered k) _ ν U hU C hC]
  exact (orderedTerm_norm_summable k) ν U C hC

def minorDet (ν : Measure ℝ) (U : ℝ → ℂ) : ℂ := 1 + ∑' n, (fullFredholmTerm k) n ν U

def incomingChain (ν : Measure ℝ) (U : ℝ → ℂ) : ℂ :=
  1 + ∑' n, (volterraOrderedTerm k) n U (productMeasure (n+1) ν)

theorem incomingChain_norm_summable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    Summable (fun n => ‖(volterraOrderedTerm k) n U (productMeasure (n+1) ν)‖) := by
  simp only [← jost_pais_ordered_term]
  exact (orderedTerm_norm_summable k) ν U C hC

theorem minorDet_eq_incomingChain (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    (minorDet k) ν U = (incomingChain k) ν U := by
  unfold minorDet incomingChain
  congr 1
  apply tsum_congr
  intro n
  exact ((fullFredholm_eq_ordered k) n ν U hU C hC).trans ((jost_pais_ordered_term k) n U _)

end M15.Jost522.Fredholm.ComplexWave
