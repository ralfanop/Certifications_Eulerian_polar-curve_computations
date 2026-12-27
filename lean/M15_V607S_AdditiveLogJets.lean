import M15_V607R_CausalJetTransfer
import M15_V607R_JetAlgebra

/-! Additive logarithmic-distance translation, with polynomial rather than
exponential spatial growth. This is essential for the backward zero-energy
transport with its slowest exponential rate equal to one. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Asymptotics Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem additive_translated_log_germ {f : ℝ→ℂ} {F : ℝ×ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-F (logInputs ell)‖) atTop (𝓝 0)) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) ((F ∘ shiftLogInputs) z)) ∧
      ∀ N : ℕ, ∃ C T : ℝ, 0<C ∧ Real.exp 1≤T ∧
        ∀ ell ≥ T, ∀ v ≥ 1, ‖f (ell+Real.log v)-p.partialSum N (movingLogInputs ell v)‖ ≤
          C*(Real.log ell/ell)^N*(1+Real.log v)^N := by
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
  refine ⟨A,max T (Real.exp 1),hA,le_max_right _ _,?_⟩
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
theorem logSubsetProfile_polynomial_bound (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ)
    (S : Finset (Fin m)) {v : ℝ} (hv : 1≤v) :
    ‖logSubsetProfile p m S v‖ ≤ ‖p m‖*(1+Real.log v)^m := by
  have hl := Real.log_nonneg hv
  have hp (i : Fin m) : ‖(if i∈S then ((0:ℝ),((1:ℝ),(0:ℝ))) else ((1:ℝ),((0:ℝ),Real.log v)))‖ ≤ 1+Real.log v := by
    split_ifs
    · simp [Prod.norm_def]; linarith
    · simp only [Prod.norm_def,norm_one,norm_zero,Real.norm_of_nonneg hl,max_eq_right hl]
      exact max_le (by linarith) (by linarith)
  have h := (p m).le_opNorm (fun i => if i∈S then ((0:ℝ),((1:ℝ),(0:ℝ))) else ((1:ℝ),((0:ℝ),Real.log v)))
  refine h.trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _=>hp i)) (norm_nonneg _)).trans_eq ?_)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]


def additiveLogPolynomial (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (m : ℕ) (s : ℝ) : ℂ[X] := translatedLogPolynomial p m (Real.exp (s-1))

theorem additiveLogPolynomial_admissible (p : FormalMultilinearSeries ℝ LogTriple ℂ) :
    JetAdmissible (Ici (1:ℝ)) id (additiveLogPolynomial p) := by
  refine ⟨fun m s => translatedLogPolynomial_degree p m _,fun m a => ⟨?_,?_⟩⟩
  · exact ((translatedLogPolynomial_coeff_meas p m a).comp_measurable
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).measurable)
  · simp only [additiveLogPolynomial,translatedLogPolynomial,Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    apply WeightedLogBound.sum (fun v hv => hv)
    intro S hS
    by_cases h : a=S.card
    · simp only [h,if_pos]
      exact weightedBound_of_constant (C:=‖p m‖) (p:=m) (norm_nonneg _)
        (fun s hs => by
          have hv : 1≤Real.exp (s-1) := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hs)
          simpa only [id_eq,Real.log_exp,show ∀ s : ℝ, 1+(s-1)=s by intro s; ring]
            using logSubsetProfile_polynomial_bound p m S hv)
    · simp only [if_neg h,if_neg (Ne.symm h)]
      exact WeightedLogBound.zero _

theorem additive_translated_weighted_jet {f : ℝ→ℂ} {F : ℝ×ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-F (logInputs ell)‖) atTop (𝓝 0)) :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id (fun ell s => f (ell+(s-1))) Q := by
  obtain ⟨p,hp,h⟩ := additive_translated_log_germ hF hf
  refine ⟨additiveLogPolynomial p,additiveLogPolynomial_admissible p,fun N => ?_⟩
  obtain ⟨C,T,hC,hT,hb⟩ := h N
  refine ⟨C,N,hC.le,?_⟩
  filter_upwards [eventually_ge_atTop T] with ell hell
  intro s hs
  let v := Real.exp (s-1)
  have hv : 1≤v := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hs)
  have heq : logJetSum (additiveLogPolynomial p) N ell s=p.partialSum N (movingLogInputs ell v) := by
    unfold logJetSum FormalMultilinearSeries.partialSum logJetTerm additiveLogPolynomial
    apply Finset.sum_congr rfl
    intro m hm
    change (translatedLogPolynomial p m v).eval (Real.log ell:ℂ)/(ell:ℂ)^m=_
    rw [translatedLogPolynomial_eval,movingHomogeneous,logHomogeneousProfile,Complex.real_smul,
      Complex.ofReal_pow,Complex.ofReal_inv,inv_pow,div_eq_mul_inv]
    ring
  rw [heq]
  have H := hb ell hell v hv
  simpa only [logRate,id_eq,v,Real.log_exp,show ∀ s : ℝ,1+(s-1)=s by intro s; ring] using H

theorem additive_relativeSource_jet {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id
        (fun ell s => actualLogProfile hk n (relativeSource hk n c y) (ell+(s-1))) Q := by
  have hF := sheetSourceRatioGerm_analytic hk hn c y
  have hG : AnalyticAt ℝ (fun p => sheetSourceRatioGerm k n c y (inverseLogParam k n p)) 0 :=
    (show AnalyticAt ℝ (sheetSourceRatioGerm k n c y) (inverseLogParam k n 0) by
      simpa [inverseLogParam,inverseGeneratorGerm_zero] using hF).comp (inverseGeneratorGerm_analytic _ _ _)
  exact additive_translated_weighted_jet hG (actualLogProfile_flat hk hn hF (relativeSource_flat hk hn c hy))

end M15.Normalized.ComplexGeometry
