import M15_V607P_ActualPotentialGerm
import M15_V607H_WeightedLogSource

/-! A common weighted Taylor bound for the exact sheet distance,
Jacobian and source, uniform along the entire moving ray. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Asymptotics Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
theorem weighted_moving_profile (f : ℝ→ℂ) (G : ℝ×ℝ→ℂ)
    (hG : AnalyticAt ℝ G 0)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-G (logInputs ell)‖) atTop (𝓝 0)) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) ((fun p => G (shiftLogInputs p)) z)) ∧
      ∀ N : ℕ, ∃ C T : ℝ, 0<C ∧ Real.exp 1≤T ∧
        ∀ ell ≥ T, ∀ v ≥ 1, ‖f (ell+Real.log v)-
          p.partialSum N (movingLogInputs ell v)‖ ≤ C*(Real.log ell/ell)^N*v := by
  have hG' : AnalyticAt ℝ (fun p => G (shiftLogInputs p)) 0 :=
    (by simpa [shiftLogInputs_zero] using hG : AnalyticAt ℝ G (shiftLogInputs 0)).comp shiftLogInputs_analytic
  obtain ⟨p,hp⟩ := hG'
  have hlim : Tendsto f atTop (𝓝 (G 0)) := by
    have h := hf 0
    simp only [pow_zero,one_mul] at h
    have h' := tendsto_zero_iff_norm_tendsto_zero.mpr h
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using h'.add (hG.continuousAt.tendsto.comp logInputs_tendsto)
  let M := ‖G 0‖+1
  have hM : 0<M := by unfold M; positivity
  have hb : ∀ᶠ ell in atTop, ‖f ell‖≤M :=
    (hlim.norm.eventually_lt_const (show ‖G 0‖<M by unfold M; linarith)).mono fun _ h => h.le
  have hflatbound (N : ℕ) : ∀ᶠ ell in atTop, ‖f ell-G (logInputs ell)‖≤(1/ell)^N := by
    have h := (hf N).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with ell h1 he
    rw [div_pow,one_pow,le_div_iff₀ (pow_pos he N),mul_comm]
    exact h1.le
  refine ⟨p,by simpa only [zero_add] using hp.eventually_hasSum,fun N => ?_⟩
  obtain ⟨D,hD,hD'⟩ := (hp.isBigO_sub_partialSum_pow N).exists_pos
  have hloc : ∀ᶠ z in 𝓝 (0:LogTriple),
      ‖(fun p => G (shiftLogInputs p)) z-p.partialSum N z‖ ≤ D*‖z‖^N := by
    filter_upwards [hD'.bound] with z hz
    simpa only [zero_add,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hz
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff_ball.mp hloc
  let ρ := min r 1
  have hρ : 0<ρ := lt_min hr zero_lt_one
  have hρ1 : ρ≤1 := min_le_right _ _
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hb.and (hflatbound N))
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
      have heq : (fun p => G (shiftLogInputs p)) z=G (logInputs (ell+Real.log v)) :=
        congrArg (G) (shiftLogInputs_exact he0 hv)
      rw [← heq] at hflat
      have hsmall : (1/(ell+Real.log v))^N≤‖z‖^N := by
        apply pow_le_pow_left₀ (one_div_nonneg.mpr (by linarith [Real.log_nonneg hv]))
        exact (one_div_le_one_div_of_le he0 (by linarith [Real.log_nonneg hv])).trans
          (movingLogInputs_inverse_le he0)
      have hh := (norm_sub_le_norm_sub_add_norm_sub (f (ell+Real.log v))
        ((fun p => G (shiftLogInputs p)) z) (p.partialSum N z)).trans (add_le_add (hflat.trans hsmall) hlocal)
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


end M15.Normalized.ComplexGeometry
