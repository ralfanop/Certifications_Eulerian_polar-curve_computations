import M15_V607R_CausalJetIntegration

/-! Exact coefficient-wise integration and all-order transport of the
weighted logarithmic remainders. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem WeightedLogBound.congrOn {α : Type*} {D : Set α} {w : α→ℝ}
    {f g : ℝ→α→ℂ} {N : ℕ} (hf : WeightedLogBound D w f N)
    (h : ∀ᶠ ell in atTop, ∀ a∈D, f ell a=g ell a) : WeightedLogBound D w g N := by
  obtain ⟨C,p,hC,hb⟩ := hf
  refine ⟨C,p,hC,?_⟩
  filter_upwards [hb,h] with ell hb he
  intro a ha
  rw [← he a ha]
  exact hb a ha

theorem admissible_coeff_integrable {Q : ℕ→(ℝ×ℝ)→ℂ[X]}
    (hQ : JetAdmissible causalDomain Prod.snd Q) (m i : ℕ) {s : ℝ} (hs : 1≤s) :
    IntegrableOn (dampedIntegrand (fun z => (Q m z).coeff i) s) (Ioi s) := by
  obtain ⟨C,p,hC,hb⟩ := constantWeightedBound (hQ.2 m i).2
  exact (dampedCausalIntegral_bound (hQ.2 m i).1 hC p hb hs).1

theorem logJetTerm_meas {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {Q : ℕ→α→ℂ[X]} (hQ : JetAdmissible D w Q) (m : ℕ) (ell : ℝ) :
    StronglyMeasurable (logJetTerm Q m ell) := by
  have h : logJetTerm Q m ell=fun a =>
      (∑ i ∈ Finset.range (m+1),(Q m a).coeff i*(Real.log ell:ℂ)^i)/(ell:ℂ)^m := by
    funext a
    unfold logJetTerm
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hQ.1 m a))]
  rw [h]
  simp only [div_eq_mul_inv]
  exact (Finset.stronglyMeasurable_sum _ fun i _ => (hQ.2 m i).1.mul stronglyMeasurable_const).mul stronglyMeasurable_const

theorem logJetSum_meas {α : Type*} [MeasurableSpace α] {D : Set α} {w : α→ℝ}
    {Q : ℕ→α→ℂ[X]} (hQ : JetAdmissible D w Q) (N : ℕ) (ell : ℝ) :
    StronglyMeasurable (logJetSum Q N ell) :=
  Finset.stronglyMeasurable_sum _ fun m _ => logJetTerm_meas hQ m ell

theorem logJetTerm_integrable {Q : ℕ→(ℝ×ℝ)→ℂ[X]}
    (hQ : JetAdmissible causalDomain Prod.snd Q) (m : ℕ) (ell : ℝ) {s : ℝ} (hs : 1≤s) :
    IntegrableOn (dampedIntegrand (logJetTerm Q m ell) s) (Ioi s) := by
  have heq : dampedIntegrand (logJetTerm Q m ell) s=fun v =>
      ∑ i ∈ Finset.range (m+1),((Real.log ell:ℂ)^i/(ell:ℂ)^m)*
        dampedIntegrand (fun z => (Q m z).coeff i) s v := by
    funext v
    unfold dampedIntegrand logJetTerm
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hQ.1 m (s,v))),Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heq]
  exact integrable_finset_sum _ fun i _ => (admissible_coeff_integrable hQ m i hs).const_mul _

theorem logJetSum_integrable {Q : ℕ→(ℝ×ℝ)→ℂ[X]}
    (hQ : JetAdmissible causalDomain Prod.snd Q) (N : ℕ) (ell : ℝ) {s : ℝ} (hs : 1≤s) :
    IntegrableOn (dampedIntegrand (logJetSum Q N ell) s) (Ioi s) := by
  have heq : dampedIntegrand (logJetSum Q N ell) s=fun v =>
      ∑ m ∈ Finset.range N,dampedIntegrand (logJetTerm Q m ell) s v := by
    funext v
    simp only [dampedIntegrand,logJetSum,Finset.mul_sum]
  rw [heq]
  exact integrable_finset_sum _ fun m _ => logJetTerm_integrable hQ m ell hs

theorem integralLogJet_term {Q : ℕ→(ℝ×ℝ)→ℂ[X]}
    (hQ : JetAdmissible causalDomain Prod.snd Q) (m : ℕ) (ell : ℝ) {s : ℝ} (hs : 1≤s) :
    logJetTerm (integralLogJet Q) m ell s=dampedCausalIntegral (logJetTerm Q m ell) s := by
  have heq : dampedIntegrand (logJetTerm Q m ell) s=fun v =>
      ∑ i ∈ Finset.range (m+1),((Real.log ell:ℂ)^i/(ell:ℂ)^m)*
        dampedIntegrand (fun z => (Q m z).coeff i) s v := by
    funext v
    unfold dampedIntegrand logJetTerm
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hQ.1 m (s,v))),Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold dampedCausalIntegral
  change logJetTerm (integralLogJet Q) m ell s=∫ v in Ioi s,dampedIntegrand (logJetTerm Q m ell) s v
  rw [heq,integral_finset_sum]
  · unfold logJetTerm integralLogJet
    simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      Finset.sum_div,integral_const_mul,dampedCausalIntegral,dampedIntegrand]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i hi
    exact (admissible_coeff_integrable hQ m i hs).const_mul _

theorem integralLogJet_sum {Q : ℕ→(ℝ×ℝ)→ℂ[X]}
    (hQ : JetAdmissible causalDomain Prod.snd Q) (N : ℕ) (ell : ℝ) {s : ℝ} (hs : 1≤s) :
    logJetSum (integralLogJet Q) N ell s=dampedCausalIntegral (logJetSum Q N ell) s := by
  have heq : dampedIntegrand (logJetSum Q N ell) s=fun v =>
      ∑ m ∈ Finset.range N,dampedIntegrand (logJetTerm Q m ell) s v := by
    funext v
    simp only [dampedIntegrand,logJetSum,Finset.mul_sum]
  unfold dampedCausalIntegral
  change logJetSum (integralLogJet Q) N ell s=∫ v in Ioi s,dampedIntegrand (logJetSum Q N ell) s v
  rw [heq,integral_finset_sum]
  · unfold logJetSum
    apply Finset.sum_congr rfl
    intro m hm
    exact integralLogJet_term hQ m ell hs
  · intro m hm
    exact logJetTerm_integrable hQ m ell hs

theorem HasWeightedLogJet.causalIntegration {f : ℝ→(ℝ×ℝ)→ℂ} {Q : ℕ→(ℝ×ℝ)→ℂ[X]}
    (hf : HasWeightedLogJet causalDomain Prod.snd f Q) (hQ : JetAdmissible causalDomain Prod.snd Q)
    (hm : ∀ᶠ ell in atTop, StronglyMeasurable (f ell)) :
    HasWeightedLogJet (Ici (1:ℝ)) id (fun ell s => dampedCausalIntegral (f ell) s) (integralLogJet Q) := by
  intro N
  have hmeas : ∀ᶠ ell in atTop, StronglyMeasurable (fun z => f ell z-logJetSum Q N ell z) :=
    hm.mono fun ell he => he.sub (logJetSum_meas hQ N ell)
  have h := (hf N).causalIntegration hmeas
  obtain ⟨C,p,hC,hb⟩ := hf.bound
  apply h.congrOn
  filter_upwards [hm,hb] with ell hm hb
  intro s hs
  have hb' : ∀ z∈causalDomain, ‖f ell z‖≤C*z.2^p := by
    intro z hz
    simpa only [pow_zero,mul_one] using hb z hz
  have hfi := (dampedCausalIntegral_bound hm hC p hb' hs).1
  have hQi := logJetSum_integrable hQ N ell hs
  rw [integralLogJet_sum hQ N ell hs]
  unfold dampedCausalIntegral
  have heq : (fun v => (Real.exp (s-v):ℂ)*(f ell (s,v)-logJetSum Q N ell (s,v)))=
      fun v => dampedIntegrand (f ell) s v-dampedIntegrand (logJetSum Q N ell) s v := by
    funext v
    simp only [dampedIntegrand,mul_sub]
  rw [heq,integral_sub hfi hQi]
  rfl

end M15.Normalized.ComplexGeometry
