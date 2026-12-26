import M15_V574E_MinorSeries

/-! Complex-frequency upper-half-plane continuation. The normalized kernel
uses i/2; the physical factor 1/q is in the multiplier. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave

variable (k : UpperWave)

def gapKernel (x y : ℝ) : ℂ :=
  (Complex.I/2)*(1-Complex.exp ((2*Complex.I*k.q)*((max (y-x) 0 : ℝ):ℂ)))

theorem gapKernel_below {x y : ℝ} (h : y ≤ x) : (gapKernel k) x y = 0 := by
  simp [gapKernel,max_eq_right (sub_nonpos.mpr h)]
theorem gapKernel_above {x y : ℝ} (h : x ≤ y) :
    (gapKernel k) x y = (Complex.I/2)*(1-Complex.exp ((2*Complex.I*k.q)*((y-x : ℝ):ℂ))) := by
  rw [gapKernel,max_eq_left (sub_nonneg.mpr h)]
theorem gapKernel_norm (x y : ℝ) : ‖(gapKernel k) x y‖ ≤ 1 := by
  rw [gapKernel,norm_mul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  calc
    _ ≤ 1/2*2 := mul_le_mul_of_nonneg_left ((gap_norm_le_two k) _ (le_max_right _ _)) (by norm_num)
    _ = _ := by norm_num
theorem gapKernel_cont : Continuous (fun xy : ℝ × ℝ => (gapKernel k) xy.1 xy.2) := by
  unfold gapKernel
  fun_prop

def pathProduct (U : ℝ → ℂ) : (n : ℕ) → ℝ → TupleSpace n → ℂ
  | 0, _, _ => 1
  | n+1, x, a => (gapKernel k) x (a 0)*U (a 0)*pathProduct U n (a 0) (fun j => a j.succ)

theorem pathProduct_cons (U : ℝ → ℂ) (n : ℕ) (x y : ℝ) (a : TupleSpace n) :
    (pathProduct k) U (n+1) x (Fin.cons y a) = (gapKernel k) x y*U y*(pathProduct k) U n y a := by
  simp [pathProduct,Fin.cons_zero,Fin.cons_succ]

theorem pathProduct_cont (U : ℝ → ℂ) (hU : Continuous U) (n : ℕ) :
    Continuous (fun xy : ℝ × TupleSpace n => (pathProduct k) U n xy.1 xy.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h0 : Continuous (fun xy : ℝ × TupleSpace (n+1) => xy.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have ht : Continuous (fun xy : ℝ × TupleSpace (n+1) => fun j : Fin n => xy.2 j.succ) :=
      continuous_pi (fun j => (continuous_apply j.succ).comp continuous_snd)
    have hfst : Continuous (fun xy : ℝ × TupleSpace (n+1) => xy.1) := continuous_fst
    have hpair : Continuous (fun xy : ℝ × TupleSpace (n+1) => (xy.1,xy.2 0)) := hfst.prodMk h0
    have hg := (gapKernel_cont k).comp hpair
    have htail : Continuous (fun xy : ℝ × TupleSpace (n+1) => (xy.2 0, fun j : Fin n => xy.2 j.succ)) := h0.prodMk ht
    have hi := ih.comp htail
    exact (hg.mul (hU.comp h0)).mul hi

theorem pathProduct_bound (U : ℝ → ℂ) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (n : ℕ)
    (x : ℝ) (a : TupleSpace n) : ‖(pathProduct k) U n x a‖ ≤ C^n := by
  have h0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  induction n generalizing x with
  | zero => simp [pathProduct]
  | succ n ih =>
    rw [pathProduct,norm_mul,norm_mul,pow_succ']
    have h1 : ‖(gapKernel k) x (a 0)‖*‖U (a 0)‖ ≤ C := by
      calc
        _ ≤ 1*C := mul_le_mul ((gapKernel_norm k) _ _) (hC _) (norm_nonneg _) zero_le_one
        _ = C := one_mul _
    exact mul_le_mul h1 (ih _ _) (norm_nonneg _) h0

theorem pathProduct_formula (U : ℝ → ℂ) (n : ℕ) (x : ℝ) (a : TupleSpace (n+1)) :
    (pathProduct k) U (n+1) x a =
      (gapKernel k) x (a 0)*(∏ j : Fin n, (gapKernel k) (a j.castSucc) (a j.succ))*
        ∏ j : Fin (n+1), U (a j) := by
  induction n generalizing x with
  | zero => simp [pathProduct]
  | succ n ih =>
    rw [pathProduct,ih (a 0) (fun j => a j.succ),
      Fin.prod_univ_succ (fun j : Fin (n+1) => (gapKernel k) (a j.castSucc) (a j.succ)),
      Fin.prod_univ_succ (fun j : Fin (n+2) => U (a j))]
    simp only [Fin.castSucc_zero,Fin.succ_castSucc]
    ring

theorem pathProduct_zero_nonordered (U : ℝ → ℂ) (n : ℕ) (x : ℝ) (a : TupleSpace n)
    (h : ¬ StrictMono a) : (pathProduct k) U n x a = 0 := by
  cases n with
  | zero => exfalso; apply h; intro i; exact Fin.elim0 i
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ] at h
    push_neg at h
    obtain ⟨j,hj⟩ := h
    rw [pathProduct_formula]
    have hz : (∏ j : Fin n, (gapKernel k) (a j.castSucc) (a j.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) ((gapKernel_below k) hj)
    rw [hz,mul_zero,zero_mul]

def volterraIter (ν : Measure ℝ) (U : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | n+1 => fun x => ∫ y, (gapKernel k) x y*U y*volterraIter ν U n y ∂ν

theorem pathProduct_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (n : ℕ) (x : ℝ) :
    Integrable ((pathProduct k) U n x) (productMeasure n ν) := by
  apply (integrable_const (C^n)).mono'
  · exact (((pathProduct_cont k) U hU n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ ((pathProduct_bound k) U C hC n x)

theorem volterraIter_integral (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (n : ℕ) (x : ℝ) :
    (volterraIter k) ν U n x = ∫ a, (pathProduct k) U n x a ∂productMeasure n ν := by
  induction n generalizing x with
  | zero =>
    simp [volterraIter,pathProduct,integral_const,productMeasure_mass]
  | succ n ih =>
    rw [volterraIter,integral_tuple_cons ν _ ((pathProduct_integrable k) ν U hU C hC _ x)]
    simp_rw [pathProduct_cons,integral_const_mul,← ih]

theorem volterraIter_meas (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (n : ℕ) :
    StronglyMeasurable ((volterraIter k) ν U n) := by
  rw [show (volterraIter k) ν U n = _ from funext ((volterraIter_integral k) ν U hU C hC n)]
  exact ((pathProduct_cont k) U hU n).stronglyMeasurable.integral_prod_right'

theorem volterraIter_bound (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (n : ℕ) (x : ℝ) :
    ‖(volterraIter k) ν U n x‖ ≤ (C*ν.real univ)^n/(n.factorial : ℝ) := by
  rw [(volterraIter_integral k) ν U hU C hC]
  let s := strictChamber (Equiv.refl (Fin n))
  have he : ∫ a, (pathProduct k) U n x a ∂productMeasure n ν =
      ∫ a in s, (pathProduct k) U n x a ∂productMeasure n ν := by
    rw [← integral_indicator (strictChamber_measurable _)]
    apply integral_congr_ae
    filter_upwards [] with a
    by_cases ha : a ∈ s
    · rw [indicator_of_mem ha]
    · rw [indicator_of_not_mem ha]
      exact (pathProduct_zero_nonordered k) U n x a (by simpa [s,strictChamber] using ha)
  rw [he]
  have h0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  calc
    _ ≤ C^n * (productMeasure n ν).real s :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun a _ => (pathProduct_bound k) U C hC n x a)
    _ ≤ C^n * ((ν.real univ)^n/(n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (strictChamber_factorial_bound n ν) (pow_nonneg h0 _)
    _ = _ := by rw [mul_pow]; ring

end M15.Jost522.Fredholm.ComplexWave
