import M15_V574E_VolterraSolution

/-! Complex-frequency upper-half-plane continuation. The normalized kernel
uses i/2; the physical factor 1/q is in the multiplier. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology Matrix BigOperators ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave

variable (k : UpperWave)

def incomingIntegrand (U : ℝ → ℂ) (n : ℕ) (a : TupleSpace (n+1)) : ℂ :=
  (Complex.I/2)*U (a 0)*(pathProduct k) U n (a 0) (fun j => a j.succ)

theorem incomingIntegrand_formula (U : ℝ → ℂ) (n : ℕ) (a : TupleSpace (n+1)) :
    (incomingIntegrand k) U n a = (Complex.I/2)*
      (∏ j : Fin n, (gapKernel k) (a j.castSucc) (a j.succ))*∏ j : Fin (n+1), U (a j) := by
  cases n with
  | zero => simp [incomingIntegrand,pathProduct]
  | succ n =>
    rw [incomingIntegrand,pathProduct_formula,
      Fin.prod_univ_succ (fun j : Fin (n+1) => (gapKernel k) (a j.castSucc) (a j.succ)),
      Fin.prod_univ_succ (fun j : Fin (n+2) => U (a j))]
    simp only [Fin.castSucc_zero,Fin.succ_castSucc]
    ring

theorem incomingIntegrand_zero (U : ℝ → ℂ) (n : ℕ) (a : TupleSpace (n+1))
    (h : ¬ Monotone a) : (incomingIntegrand k) U n a = 0 := by
  rw [Fin.monotone_iff_le_succ] at h
  push_neg at h
  obtain ⟨j,hj⟩ := h
  rw [incomingIntegrand_formula]
  have hz : (∏ j : Fin n, (gapKernel k) (a j.castSucc) (a j.succ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) ((gapKernel_below k) hj.le)
  rw [hz,mul_zero,zero_mul]

theorem incomingIntegrand_ordered (U : ℝ → ℂ) (n : ℕ) (a : TupleSpace (n+1))
    (h : Monotone a) :
    (incomingIntegrand k) U n a = (Complex.I/2)^(n+1)*
    (∏ j : Fin n, (1-Complex.exp ((2*Complex.I*k.q)*((a j.succ-a j.castSucc : ℝ):ℂ))))*
      ∏ j : Fin (n+1), U (a j) := by
  rw [incomingIntegrand_formula]
  have hp : (∏ j : Fin n, (gapKernel k) (a j.castSucc) (a j.succ)) =
      (Complex.I/2)^n * ∏ j : Fin n, (1-Complex.exp ((2*Complex.I*k.q)*((a j.succ-a j.castSucc : ℝ):ℂ))) := by
    simp_rw [(gapKernel_above k) (h (Fin.castSucc_le_succ _)),Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [hp,pow_succ']; ring

theorem incomingIntegrand_cont (U : ℝ → ℂ) (hU : Continuous U) (n : ℕ) :
    Continuous ((incomingIntegrand k) U n) := by
  have h0 : Continuous (fun a : TupleSpace (n+1) => a 0) := continuous_apply 0
  have ht : Continuous (fun a : TupleSpace (n+1) => fun j : Fin n => a j.succ) :=
    continuous_pi (fun j => continuous_apply j.succ)
  exact (continuous_const.mul (hU.comp h0)).mul
    (((pathProduct_cont k) U hU n).comp (h0.prodMk ht))

theorem incomingIntegrand_bound (U : ℝ → ℂ) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (n : ℕ)
    (a : TupleSpace (n+1)) : ‖(incomingIntegrand k) U n a‖ ≤ (1/2)*C^(n+1) := by
  have h0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  rw [incomingIntegrand,norm_mul,norm_mul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,pow_succ']
  calc
    _ ≤ (1/2*C)*C^n := mul_le_mul (mul_le_mul_of_nonneg_left (hC _) (by norm_num))
      ((pathProduct_bound k) U C hC n _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem incomingIntegrand_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (n : ℕ) :
    Integrable ((incomingIntegrand k) U n) (productMeasure (n+1) ν) :=
  (integrable_const ((1/2)*C^(n+1))).mono' ((incomingIntegrand_cont k) U hU n).aestronglyMeasurable
    (ae_of_all _ ((incomingIntegrand_bound k) U C hC n))

theorem incoming_integral_ordered (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) (n : ℕ) :
    ∫ a, (incomingIntegrand k) U n a ∂productMeasure (n+1) ν =
      (volterraOrderedTerm k) n U (productMeasure (n+1) ν) := by
  unfold volterraOrderedTerm
  rw [← integral_indicator (orderedDomain_measurable n)]
  apply integral_congr_ae
  filter_upwards [] with a
  by_cases ha : a ∈ orderedDomain n
  · rw [indicator_of_mem ha,(incomingIntegrand_ordered k) U n a ha]
  · rw [indicator_of_not_mem ha]
    exact (incomingIntegrand_zero k) U n a ha

theorem incoming_iterate_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ)
    (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (n : ℕ) :
    (∫ x, (Complex.I/2)*U x*(volterraIter k) ν U n x ∂ν) =
      (volterraOrderedTerm k) n U (productMeasure (n+1) ν) := by
  rw [← (incoming_integral_ordered k) ν U n,integral_tuple_cons ν _ ((incomingIntegrand_integrable k) ν U hU C hC n)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [incomingIntegrand,Fin.cons_zero,Fin.cons_succ,integral_const_mul,
    ← (volterraIter_integral k) ν U hU C hC]

def incomingAmplitude (ν : Measure ℝ) (U : ℝ → ℂ) : ℂ :=
  1 + ∫ x, (Complex.I/2)*U x*(volterraSolution k) ν U x ∂ν

theorem incomingAmplitude_eq_chain (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ)
    (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    (incomingAmplitude k) ν U = (incomingChain k) ν U := by
  unfold incomingAmplitude incomingChain
  have hg : StronglyMeasurable (fun x => (Complex.I/2)*U x) :=
    (continuous_const.mul hU).stronglyMeasurable
  have hb (y : ℝ) : ‖(Complex.I/2)*U y‖ ≤ C/2 := by
    rw [norm_mul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    linarith [hC y]
  rw [(solution_integral_tsum k) ν U hU C hC _ hg (C/2) hb]
  congr 1
  exact tsum_congr ((incoming_iterate_eq k) ν U hU C hC)

theorem integral_minor_jost_pais (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ)
    (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    (minorDet k) ν U = (incomingAmplitude k) ν U :=
  ((minorDet_eq_incomingChain k) ν U hU C hC).trans ((incomingAmplitude_eq_chain k) ν U hU C hC).symm

end M15.Jost522.Fredholm.ComplexWave
