import M15_V607P_AbsoluteProfileArrays
import M15_V607H_IteratedLogCoefficients

/-! Separate each actual translated geometry profile into homogeneous
inverse and iterated logarithmic layers at a fixed origin. The remainder
with linear spatial growth is valid on the entire outgoing half-line. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Asymptotics Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem weighted_translated_log_germ {f : ℝ→ℂ} {F : ℝ×ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-F (logInputs ell)‖) atTop (𝓝 0)) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) ((F ∘ shiftLogInputs) z)) ∧
      ∀ N : ℕ, ∃ C T : ℝ, 0<C ∧ Real.exp 1≤T ∧
        ∀ ell ≥ T, ∀ v ≥ 1, ‖f (ell+Real.log v)-p.partialSum N (movingLogInputs ell v)‖ ≤
          C*(Real.log ell/ell)^N*v := by
  have hG : AnalyticAt ℝ (F ∘ shiftLogInputs) 0 :=
    (show AnalyticAt ℝ F (shiftLogInputs 0) by rwa [shiftLogInputs_zero]).comp shiftLogInputs_analytic
  have hBound : ∃ M : ℝ, 0<M ∧ ∀ᶠ ell in atTop, ‖f ell‖≤M := by
    have h0 := hf 0
    simp only [pow_zero,one_mul] at h0
    have h' := hF.continuousAt.tendsto.comp logInputs_tendsto
    have hd := tendsto_zero_iff_norm_tendsto_zero.mpr h0
    have ht : Tendsto f atTop (𝓝 (F 0)) := by
      simpa only [Function.comp_def,sub_add_cancel,zero_add] using hd.add h'
    refine ⟨‖F 0‖+1,by positivity,?_⟩
    exact (ht.norm.eventually_lt_const (by linarith : ‖F 0‖<‖F 0‖+1)).mono fun _ h => h.le
  have hFlat (N : ℕ) : ∀ᶠ ell in atTop, ‖f ell-F (logInputs ell)‖≤(1/ell)^N := by
    have h := (hf N).eventually_lt_const (by norm_num : (0:ℝ)<1)
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with ell h1 he
    rw [div_pow,one_pow,le_div_iff₀ (pow_pos he N),mul_comm]
    exact h1.le
  obtain ⟨p,hp⟩ := hG
  obtain ⟨M,hM,hb⟩ := hBound
  refine ⟨p,by simpa only [zero_add] using hp.eventually_hasSum,fun N => ?_⟩
  obtain ⟨D,hD,hD'⟩ := (hp.isBigO_sub_partialSum_pow N).exists_pos
  have hloc : ∀ᶠ z in 𝓝 (0:LogTriple),
      ‖(F ∘ shiftLogInputs) z-p.partialSum N z‖ ≤ D*‖z‖^N := by
    filter_upwards [hD'.bound] with z hz
    simpa only [zero_add,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hz
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff_ball.mp hloc
  let ρ := min r 1
  have hρ : 0<ρ := lt_min hr zero_lt_one
  have hρ1 : ρ≤1 := min_le_right _ _
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hb.and (hFlat N))
  let A := D+1+(M+∑ m ∈ Finset.range N, ‖p m‖)*ρ⁻¹^N
  have hA : 0<A := by
    unfold A
    positivity
  refine ⟨A*((N.factorial:ℝ)*Real.exp 1),max T (Real.exp 1),by positivity,le_max_right _ _,?_⟩
  intro ell he v hv
  have he' := (le_max_right T (Real.exp 1)).trans he
  have he0 := (Real.exp_pos 1).trans_le he'
  have hel : 0≤Real.log ell/ell := by
    have hl : 1≤Real.log ell := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he'
    positivity
  have hs : T≤ell+Real.log v := by linarith [(le_max_left T (Real.exp 1)).trans he,Real.log_nonneg hv]
  obtain ⟨hMb,hflat⟩ := hT _ hs
  let z := movingLogInputs ell v
  have hnorm := movingLogInputs_norm he' hv
  have houter : ‖f (ell+Real.log v)-p.partialSum N z‖ ≤ A*‖z‖^N := by
    by_cases hz : ‖z‖<ρ
    · have hrz : z ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball,dist_zero_right]
        exact hz.trans_le (min_le_left _ _)
      have hlocal := hrb z hrz
      have heq : (F ∘ shiftLogInputs) z=F (logInputs (ell+Real.log v)) :=
        congrArg (F) (shiftLogInputs_exact he0 hv)
      rw [← heq] at hflat
      have hsmall : (1/(ell+Real.log v))^N≤‖z‖^N := by
        apply pow_le_pow_left₀ (one_div_nonneg.mpr (by linarith [Real.log_nonneg hv]))
        exact (one_div_le_one_div_of_le he0 (by linarith [Real.log_nonneg hv])).trans
          (movingLogInputs_inverse_le he0)
      have hh := (norm_sub_le_norm_sub_add_norm_sub (f (ell+Real.log v))
        ((F ∘ shiftLogInputs) z) (p.partialSum N z)).trans (add_le_add (hflat.trans hsmall) hlocal)
      refine hh.trans ?_
      rw [← one_add_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) N)
      unfold A
      have hnn : 0≤(M+∑ m ∈ Finset.range N, ‖p m‖)*ρ⁻¹^N := by positivity
      linarith
    · have hz' : ρ≤‖z‖ := le_of_not_gt hz
      have h1 : 1≤ρ⁻¹^N*‖z‖^N := by
        rw [← mul_pow,← div_eq_inv_mul]
        exact one_le_pow₀ ((one_le_div hρ).mpr hz')
      have hM' := mul_le_mul_of_nonneg_left h1 hM.le
      rw [mul_one] at hM'
      have hsum := partialSum_outer_bound p N hρ hρ1 hz'
      refine (norm_sub_le _ _).trans ((add_le_add (hMb.trans hM') hsum).trans ?_)
      calc
        _ = ((M+∑ m ∈ Finset.range N, ‖p m‖)*ρ⁻¹^N)*‖z‖^N := by ring
        _ ≤ A*‖z‖^N := mul_le_mul_of_nonneg_right (by unfold A; linarith) (pow_nonneg (norm_nonneg _) N)
  refine houter.trans ?_
  calc
    A*‖z‖^N ≤ A*((Real.log ell/ell)*(1+Real.log v))^N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm N) hA.le
    _ = (A*(Real.log ell/ell)^N)*(1+Real.log v)^N := by rw [mul_pow]; ring
    _ ≤ (A*(Real.log ell/ell)^N)*(((N.factorial:ℝ)*Real.exp 1)*v) :=
      mul_le_mul_of_nonneg_left (log_power_growth N hv) (by positivity)
    _ = _ := by ring


def translatedLogPolynomial (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (v : ℝ) : ℂ[X] :=
  ∑ S : Finset (Fin m), Polynomial.C (logSubsetProfile p m S v)*Polynomial.X^S.card

theorem translatedLogPolynomial_degree (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (v : ℝ) :
    (translatedLogPolynomial p m v).natDegree≤m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S hS
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simpa using Finset.card_le_univ S)

theorem translatedLogPolynomial_eval (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m : ℕ) (L v : ℝ) :
    (translatedLogPolynomial p m v).eval (L:ℂ)=logHomogeneousProfile p m L v := by
  rw [logHomogeneousProfile_subset_expansion]
  simp only [translatedLogPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]

theorem translatedLogPolynomial_sum (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (N : ℕ) (ell v : ℝ) :
    logLayerSum (fun m => translatedLogPolynomial p m v) N ell=
      p.partialSum (N+1) (movingLogInputs ell v) := by
  unfold logLayerSum FormalMultilinearSeries.partialSum
  apply Finset.sum_congr rfl
  intro m hm
  rw [translatedLogPolynomial_eval,movingHomogeneous,logHomogeneousProfile,Complex.real_smul,
    Complex.ofReal_pow,Complex.ofReal_inv,inv_pow,div_eq_mul_inv]
  ring

theorem translatedLogPolynomial_coeff_meas (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m a : ℕ) : StronglyMeasurable (fun v => (translatedLogPolynomial p m v).coeff a) := by
  simp only [translatedLogPolynomial,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul_X_pow]
  exact Finset.stronglyMeasurable_sum _ fun S _ => by
    by_cases h : a=S.card
    · simp only [h,if_pos]; exact logSubsetProfile_meas p m S
    · simp only [if_neg h,if_neg (Ne.symm h)]; exact stronglyMeasurable_const

/-- An actual translated profile has a unique absolute coefficient sequence
at every fixed scaled point, and the same coefficients have a global
weighted error at each finite order. -/
theorem weighted_translated_log_layers {f : ℝ→ℂ} {F : ℝ×ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-F (logInputs ell)‖) atTop (𝓝 0)) :
    ∃ P : ℕ→ℝ→ℂ[X],
      (∀ m v, (P m v).natDegree≤m) ∧
      (∀ m a, StronglyMeasurable (fun v => (P m v).coeff a)) ∧
      (∀ v≥1, HasLogLayers (fun ell => f (ell+Real.log v)) (fun m => P m v)) ∧
      ∀ N : ℕ, ∃ C T : ℝ, 0<C ∧ Real.exp 1≤T ∧ ∀ ell≥T, ∀ v≥1,
        ‖f (ell+Real.log v)-logLayerSum (fun m => P m v) N ell‖≤
          C*(Real.log ell/ell)^(N+1)*v := by
  obtain ⟨p,hp,h⟩ := weighted_translated_log_germ hF hf
  refine ⟨translatedLogPolynomial p,translatedLogPolynomial_degree p,
    translatedLogPolynomial_coeff_meas p,?_,?_⟩
  · intro v hv N
    obtain ⟨C,T,hC,hT,hb⟩ := h (N+1)
    have ht : Tendsto (fun ell : ℝ => ell^N*(Real.log ell/ell)^(N+1)) atTop (𝓝 0) := by
      have H' : Tendsto (fun ell : ℝ => Real.log ell^(N+1)/ell) atTop (𝓝 0) := by
        simpa only [one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (N+1) one_ne_zero
      apply H'.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with ell he
      rw [div_pow,pow_succ]
      field_simp [he.ne'] <;> ring
    have H := ht.const_mul (C*v)
    simp only [mul_zero] at H
    refine squeeze_zero' ?_ ?_ H
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he; positivity
    · filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ)] with ell he he0
      rw [translatedLogPolynomial_sum]
      exact (mul_le_mul_of_nonneg_left (hb ell he v hv) (pow_nonneg he0 N)).trans_eq (by ring)
  · intro N
    obtain ⟨C,T,hC,hT,hb⟩ := h (N+1)
    refine ⟨C,T,hC,hT,fun ell he v hv => ?_⟩
    rw [translatedLogPolynomial_sum]
    exact hb ell he v hv

end M15.Normalized.ComplexGeometry
