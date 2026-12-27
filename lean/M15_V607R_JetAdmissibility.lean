import M15_V607R_WeightedJets

/-! Polynomial coefficient admissibility for logarithmic jets. This layer
tracks measurability and polynomial spatial growth independently of the
frequency-dependent jet remainders. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

def JetAdmissible {α : Type*} [MeasurableSpace α] (D : Set α) (w : α→ℝ)
    (Q : ℕ→α→ℂ[X]) : Prop :=
  (∀ m a, (Q m a).natDegree≤m) ∧
  ∀ m i, StronglyMeasurable (fun a => (Q m a).coeff i) ∧
    WeightedLogBound D w (fun _ a => (Q m a).coeff i) 0

theorem constantWeightedBound {α : Type*} {D : Set α} {w : α→ℝ} {f : α→ℂ}
    (h : WeightedLogBound D w (fun _ => f) 0) :
    ∃ C : ℝ, ∃ p : ℕ, 0≤C ∧ ∀ a∈D, ‖f a‖≤C*(w a)^p := by
  obtain ⟨C,p,hC,h⟩ := h
  obtain ⟨ell,he⟩ := h.exists
  exact ⟨C,p,hC,fun a ha => by simpa only [pow_zero,mul_one] using he a ha⟩

theorem weightedBound_of_constant {α : Type*} {D : Set α} {w : α→ℝ} {f : α→ℂ}
    {C : ℝ} {p : ℕ} (hC : 0≤C) (h : ∀ a∈D, ‖f a‖≤C*(w a)^p) :
    WeightedLogBound D w (fun _ => f) 0 :=
  ⟨C,p,hC,Eventually.of_forall fun ell a ha => by simpa only [pow_zero,mul_one] using h a ha⟩

theorem JetAdmissible.mul {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {Q P : ℕ→α→ℂ[X]} (hw : ∀ a∈D, 1≤w a)
    (hq : JetAdmissible D w Q) (hp : JetAdmissible D w P) :
    JetAdmissible D w (logJetProduct Q P) := by
  refine ⟨logJetProduct_degree hq.1 hp.1,fun m i => ?_⟩
  simp only [logJetProduct,Polynomial.finset_sum_coeff,Polynomial.coeff_mul]
  constructor
  · exact Finset.stronglyMeasurable_sum _ fun t _ => Finset.stronglyMeasurable_sum _
      fun ab _ => ((hq.2 t.1 ab.1).1.mul (hp.2 t.2 ab.2).1)
  · apply WeightedLogBound.sum hw
    intro t ht
    apply WeightedLogBound.sum hw
    intro ab hab
    simpa only [Nat.add_zero] using (hq.2 t.1 ab.1).2.mul hw (hp.2 t.2 ab.2).2

theorem translatedLogPolynomial_admissible (p : FormalMultilinearSeries ℝ LogTriple ℂ) :
    JetAdmissible (Ici (1:ℝ)) id (translatedLogPolynomial p) := by
  refine ⟨translatedLogPolynomial_degree p,fun m a => ⟨translatedLogPolynomial_coeff_meas p m a,?_⟩⟩
  simp only [translatedLogPolynomial,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul_X_pow]
  apply WeightedLogBound.sum (fun v hv => hv)
  intro S hS
  by_cases h : a=S.card
  · simp only [h,if_pos]
    exact weightedBound_of_constant (C:=‖p m‖*((m.factorial:ℝ)*Real.exp 1)) (p:=1)
      (by positivity) (fun v hv => by simpa only [pow_one,id_eq] using logSubsetProfile_bound p m S hv)
  · simp only [if_neg h,if_neg (Ne.symm h)]
    exact WeightedLogBound.zero _

/-- All the coefficients of the translated profile are admissible at
arbitrary scaled distance, in addition to its actual weighted remainder. -/
theorem actual_translated_weighted_jet {f : ℝ→ℂ} {F : ℝ×ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-F (logInputs ell)‖) atTop (𝓝 0)) :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id (fun ell v => f (ell+Real.log v)) Q := by
  obtain ⟨p,hp,h⟩ := weighted_translated_log_germ hF hf
  refine ⟨translatedLogPolynomial p,translatedLogPolynomial_admissible p,fun N => ?_⟩
  obtain ⟨C,T,hC,hT,hb⟩ := h N
  refine ⟨C,1,hC.le,?_⟩
  filter_upwards [eventually_ge_atTop T] with ell hell
  intro v hv
  have heq : logJetSum (translatedLogPolynomial p) N ell v=p.partialSum N (movingLogInputs ell v) := by
    unfold logJetSum FormalMultilinearSeries.partialSum logJetTerm
    apply Finset.sum_congr rfl
    intro m hm
    rw [translatedLogPolynomial_eval,movingHomogeneous,logHomogeneousProfile,Complex.real_smul,
      Complex.ofReal_pow,Complex.ofReal_inv,inv_pow,div_eq_mul_inv]
    ring
  rw [heq]
  simpa only [logRate,id_eq,pow_one] using hb ell hell v hv

theorem actual_relativeJacobian_jet {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id
        (fun ell v => actualLogProfile hk n (relativeJacobian hk n y) (ell+Real.log v)) Q := by
  have hF := jacobianRatioGerm_analytic hk hn y
  have hG : AnalyticAt ℝ (fun p => jacobianRatioGerm k n y (inverseLogParam k n p)) 0 :=
    (show AnalyticAt ℝ (jacobianRatioGerm k n y) (inverseLogParam k n 0) by
      simpa [inverseLogParam,inverseGeneratorGerm_zero] using hF).comp (inverseGeneratorGerm_analytic _ _ _)
  exact actual_translated_weighted_jet hG (actualLogProfile_flat hk hn hF (relativeJacobian_flat hk hn hy))

theorem actual_relativeSource_jet {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id
        (fun ell v => actualLogProfile hk n (relativeSource hk n c y) (ell+Real.log v)) Q := by
  have hF := sheetSourceRatioGerm_analytic hk hn c y
  have hG : AnalyticAt ℝ (fun p => sheetSourceRatioGerm k n c y (inverseLogParam k n p)) 0 :=
    (show AnalyticAt ℝ (sheetSourceRatioGerm k n c y) (inverseLogParam k n 0) by
      simpa [inverseLogParam,inverseGeneratorGerm_zero] using hF).comp (inverseGeneratorGerm_analytic _ _ _)
  exact actual_translated_weighted_jet hG (actualLogProfile_flat hk hn hF (relativeSource_flat hk hn c hy))

theorem actual_relativeDistance_jet {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id
        (fun ell v => actualLogProfile hk n (relativeDistance hk n y) (ell+Real.log v)) Q := by
  have hF := distanceRatioGerm_analytic n y
  have hG : AnalyticAt ℝ (fun p => distanceRatioGerm n y (inverseLogParam k n p)) 0 :=
    (show AnalyticAt ℝ (distanceRatioGerm n y) (inverseLogParam k n 0) by
      simpa [inverseLogParam,inverseGeneratorGerm_zero] using hF).comp (inverseGeneratorGerm_analytic _ _ _)
  exact actual_translated_weighted_jet hG (actualLogProfile_flat hk hn hF (relativeDistance_flat hk hn hy))

end M15.Normalized.ComplexGeometry
