import M15_V607S_BoundedLogProfiles

/-! Translation of a bounded analytic-log profile towards the center.
Unlike the outgoing translation, the shifted logarithm can leave its
asymptotic region. Splitting according to the norm of the translated
germ gives a bound on the entire reverse ray, including that region. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Asymptotics Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem shiftLogInputs_signed_exact {ell y : ℝ} (he : 0<ell) (hy : 0<ell+y) :
    shiftLogInputs (movingLogInputs ell (Real.exp y))=logInputs (ell+y) := by
  have hD : 0<1+y/ell := by rw [show 1+y/ell=(ell+y)/ell by field_simp [he.ne']]; exact div_pos hy he
  have hl : Real.log (ell+y)=Real.log ell+Real.log (1+y/ell) := by
    rw [← Real.log_mul he.ne' hD.ne']
    congr 1; field_simp [he.ne']
  ext <;> simp only [shiftLogInputs,movingLogInputs,logInputs,Real.log_exp]
  · field_simp [he.ne',hy.ne']
  · rw [hl]; field_simp [he.ne',hy.ne']

theorem reverseLogInputs_norm {ell s : ℝ} (he : Real.exp 1≤ell) (hs : 1≤s) :
    ‖movingLogInputs ell (Real.exp (1-s))‖≤logRate ell*s := by
  have hp := (Real.exp_pos 1).trans_le he
  have hl : 1≤Real.log ell := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hl0 : 0≤Real.log ell := by linarith
  have hn : (1-s)/ell≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  simp only [movingLogInputs,Prod.norm_def,Real.log_exp,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    Real.norm_of_nonneg (div_nonneg hl0 hp.le),Real.norm_eq_abs,abs_of_nonpos hn,logRate]
  apply max_le
  · rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    have heq : Real.log ell/ell*s*ell=Real.log ell*s := by field_simp [hp.ne']
    rw [heq]
    nlinarith
  · apply max_le
    · exact le_mul_of_one_le_right (by positivity) hs
    · rw [← neg_div]
      apply (div_le_iff₀ hp).mpr
      have heq : Real.log ell/ell*s*ell=Real.log ell*s := by field_simp [hp.ne']
      rw [heq]
      nlinarith

theorem reverse_translated_log_germ {f : ℝ→ℂ} {F : ℝ×ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-F (logInputs ell)‖) atTop (𝓝 0))
    {M : ℝ} (hM : 0≤M) (hb : ∀ ell, ‖f ell‖≤M) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      ∀ N : ℕ, ∃ C T : ℝ, 0≤C ∧ Real.exp 1≤T ∧
        ∀ ell≥T, ∀ s≥1, ‖f (ell+1-s)-p.partialSum N (movingLogInputs ell (Real.exp (1-s)))‖≤
          C*logRate ell^N*s^N := by
  have hG : AnalyticAt ℝ (F ∘ shiftLogInputs) 0 :=
    (show AnalyticAt ℝ F (shiftLogInputs 0) by rwa [shiftLogInputs_zero]).comp shiftLogInputs_analytic
  obtain ⟨p,hp⟩ := hG
  refine ⟨p,fun N => ?_⟩
  have hFlat : ∀ᶠ ell : ℝ in atTop, ‖f ell-F (logInputs ell)‖≤(1/ell)^N := by
    have h := (hf N).eventually_lt_const (by norm_num : (0:ℝ)<1)
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with ell h1 he
    rw [div_pow,one_pow,le_div_iff₀ (pow_pos he N),mul_comm]
    exact h1.le
  obtain ⟨T,hT⟩ := eventually_atTop.1 hFlat
  obtain ⟨D,hD,hD'⟩ := (hp.isBigO_sub_partialSum_pow N).exists_pos
  have hloc : ∀ᶠ z in 𝓝 (0:LogTriple),
      ‖(F ∘ shiftLogInputs) z-p.partialSum N z‖ ≤ D*‖z‖^N := by
    filter_upwards [hD'.bound] with z hz
    simpa only [zero_add,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hz
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff_ball.mp hloc
  let ρ := min r (1/2)
  have hρ : 0<ρ := lt_min hr (by norm_num)
  have hρ1 : ρ≤1 := (min_le_right _ _).trans (by norm_num)
  let A := D+2^N+(M+∑ m ∈ Finset.range N, ‖p m‖)*ρ⁻¹^N
  have hA : 0≤A := by unfold A; positivity
  refine ⟨A,max (2*T) (Real.exp 1),hA,le_max_right _ _,?_⟩
  intro ell he s hs
  have he' := (le_max_right (2*T) (Real.exp 1)).trans he
  have he0 := (Real.exp_pos 1).trans_le he'
  have hT' := (le_max_left (2*T) (Real.exp 1)).trans he
  let z := movingLogInputs ell (Real.exp (1-s))
  have hnorm := reverseLogInputs_norm he' hs
  have houter : ‖f (ell+1-s)-p.partialSum N z‖≤A*‖z‖^N := by
    by_cases hz : ‖z‖<ρ
    · have hrz : z ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball,dist_zero_right]
        exact hz.trans_le (min_le_left _ _)
      have hlocal := hrb z hrz
      have hz' : ‖(1-s)/ell‖<1/2 := by
        have H := (norm_snd_le z.2).trans (norm_snd_le z)
        have hh := (H.trans_lt hz).trans_le (min_le_right _ _)
        simpa [z,movingLogInputs,Real.log_exp] using hh
      rw [Real.norm_eq_abs,abs_lt] at hz'
      have hshift : ell/2<ell+1-s := by
        have hh := (lt_div_iff₀ he0).mp hz'.1
        linarith
      have hp0 : 0<ell+1-s := by linarith
      have hsT : T≤ell+1-s := by linarith
      have hflat := hT _ hsT
      have heq : (F ∘ shiftLogInputs) z=F (logInputs (ell+1-s)) := by
        change F (shiftLogInputs (movingLogInputs ell (Real.exp (1-s))))=_
        rw [shiftLogInputs_signed_exact he0 (by linarith : 0<ell+(1-s)),show ell+(1-s)=ell+1-s by ring]
      rw [← heq] at hflat
      have hh : 1/(ell+1-s)≤2*‖z‖ := by
        refine (show 1/(ell+1-s)≤2*(1/ell) from ?_).trans (mul_le_mul_of_nonneg_left (movingLogInputs_inverse_le he0) (by norm_num))
        apply (div_le_iff₀ hp0).mpr
        have heq' : 2*(1/ell)*(ell+1-s)=2*(ell+1-s)/ell := by ring
        rw [heq']
        exact (le_div_iff₀ he0).mpr (by linarith)
      have hsmall : (1/(ell+1-s))^N≤2^N*‖z‖^N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hh _
      have h := (norm_sub_le_norm_sub_add_norm_sub (f (ell+1-s))
        ((F ∘ shiftLogInputs) z) (p.partialSum N z)).trans (add_le_add (hflat.trans hsmall) hlocal)
      refine h.trans ?_
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
      unfold A
      have hnn : 0≤(M+∑ m ∈ Finset.range N, ‖p m‖)*ρ⁻¹^N := by positivity
      linarith
    · have hz' : ρ≤‖z‖ := le_of_not_gt hz
      have h1 : 1≤ρ⁻¹^N*‖z‖^N := by
        rw [← mul_pow,← div_eq_inv_mul]
        exact one_le_pow₀ ((one_le_div hρ).mpr hz')
      have hM' := mul_le_mul_of_nonneg_left h1 hM
      rw [mul_one] at hM'
      have hsum := partialSum_outer_bound p N hρ hρ1 hz'
      refine (norm_sub_le _ _).trans ((add_le_add ((hb _).trans hM') hsum).trans ?_)
      calc
        _ = ((M+∑ m ∈ Finset.range N, ‖p m‖)*ρ⁻¹^N)*‖z‖^N := by ring
        _ ≤ A*‖z‖^N := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith [show 0≤(2:ℝ)^N by positivity]) (pow_nonneg (norm_nonneg _) _)
  refine houter.trans ?_
  calc
    A*‖z‖^N≤A*(logRate ell*s)^N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hA
    _ = A*logRate ell^N*s^N := by rw [mul_pow]; ring

def reverseLogPolynomial (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (s : ℝ) : ℂ[X] :=
  translatedLogPolynomial p m (Real.exp (1-s))

theorem reverseLogSubset_bound (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ)
    (S : Finset (Fin m)) {s : ℝ} (hs : 1≤s) :
    ‖logSubsetProfile p m S (Real.exp (1-s))‖ ≤ ‖p m‖*s^m := by
  have hp (i : Fin m) :
      ‖(if i∈S then ((0:ℝ),((1:ℝ),(0:ℝ))) else ((1:ℝ),((0:ℝ),Real.log (Real.exp (1-s)))))‖≤s := by
    split_ifs
    · simp [Prod.norm_def]; linarith
    · simp only [Real.log_exp,Prod.norm_def,norm_one,norm_zero,Real.norm_eq_abs,abs_of_nonpos (show 1-s≤0 by linarith)]
      exact max_le hs (max_le (by linarith) (by linarith))
  have h := (p m).le_opNorm (fun i => if i∈S then ((0:ℝ),((1:ℝ),(0:ℝ))) else ((1:ℝ),((0:ℝ),Real.log (Real.exp (1-s)))))
  refine h.trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _=>hp i)) (norm_nonneg _)).trans_eq ?_)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem reverseLogPolynomial_admissible (p : FormalMultilinearSeries ℝ LogTriple ℂ) :
    JetAdmissible (Ici (1:ℝ)) id (reverseLogPolynomial p) := by
  refine ⟨fun m s => translatedLogPolynomial_degree p m _,fun m a => ⟨?_,?_⟩⟩
  · exact ((translatedLogPolynomial_coeff_meas p m a).comp_measurable
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).measurable)
  · simp only [reverseLogPolynomial,translatedLogPolynomial,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul_X_pow]
    apply WeightedLogBound.sum (fun s hs => hs)
    intro S hS
    by_cases h : a=S.card
    · simp only [h,if_pos]
      exact weightedBound_of_constant (C:=‖p m‖) (p:=m) (norm_nonneg _)
        (fun s hs => reverseLogSubset_bound p m S hs)
    · simp only [if_neg h,if_neg (Ne.symm h)]
      exact WeightedLogBound.zero _

theorem reverse_translated_weighted_jet {f : ℝ→ℂ} {F : ℝ×ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-F (logInputs ell)‖) atTop (𝓝 0))
    {M : ℝ} (hM : 0≤M) (hb : ∀ ell, ‖f ell‖≤M) :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id (fun ell s => f (ell+1-s)) Q := by
  obtain ⟨p,hp⟩ := reverse_translated_log_germ hF hf hM hb
  refine ⟨reverseLogPolynomial p,reverseLogPolynomial_admissible p,fun N => ?_⟩
  obtain ⟨C,T,hC,hT,hb⟩ := hp N
  refine ⟨C,N,hC,?_⟩
  filter_upwards [eventually_ge_atTop T] with ell hell
  intro s hs
  let v := Real.exp (1-s)
  have heq : logJetSum (reverseLogPolynomial p) N ell s=p.partialSum N (movingLogInputs ell v) := by
    unfold logJetSum FormalMultilinearSeries.partialSum logJetTerm reverseLogPolynomial
    apply Finset.sum_congr rfl
    intro m hm
    change (translatedLogPolynomial p m v).eval (Real.log ell:ℂ)/(ell:ℂ)^m=_
    rw [translatedLogPolynomial_eval,movingHomogeneous,logHomogeneousProfile,Complex.real_smul,
      Complex.ofReal_pow,Complex.ofReal_inv,inv_pow,div_eq_mul_inv]
    ring
  rw [heq]
  exact hb ell hell s hs

end M15.Normalized.ComplexGeometry
