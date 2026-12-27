import M15_V607H_LogDistanceFlat
import M15_V607H_LogInverseGerm

/-! The actual inverse generator is the analytic two-scale inverse
up to a flat error. This step transfers the germ from the model
logarithmic equation to the concrete proper distance. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open scoped NNReal
open Set Filter Topology Asymptotics
namespace M15.Normalized.ComplexGeometry

def logInputs (ell : ℝ) : ℝ×ℝ := (ell⁻¹,Real.log ell/ell)

theorem logInputs_tendsto : Tendsto logInputs atTop (𝓝 0) := by
  have h : Tendsto (fun ell : ℝ => Real.log ell/ell) atTop (𝓝 0) := by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact (tendsto_inv_atTop_zero (𝕜:=ℝ)).prodMk_nhds h

def logInputAffine (a b d : ℝ) (p : ℝ×ℝ) : ℝ×ℝ :=
  (p.1,b*p.2-(b*Real.log a+d)*p.1)

theorem logInputAffine_cont (a b d : ℝ) : Continuous (logInputAffine a b d) := by
  unfold logInputAffine; fun_prop

theorem logInputAffine_zero (a b d : ℝ) : logInputAffine a b d 0=0 := by simp [logInputAffine]

theorem logInputAffine_tendsto (a b d : ℝ) :
    Tendsto (fun ell => logInputAffine a b d (logInputs ell)) atTop (𝓝 0) := by
  have h := (logInputAffine_cont a b d).continuousAt.tendsto.comp logInputs_tendsto
  simpa only [logInputAffine_zero,Function.comp_def] using h

def inverseArgumentGerm (a b : ℝ) (p : ℝ×ℝ) : ℝ :=
  a*p.1/(1+(logInverseGerm b p).2)

theorem inverseArgumentGerm_zero (a b : ℝ) : inverseArgumentGerm a b 0=0 := by simp [inverseArgumentGerm]

theorem inverseArgumentGerm_analytic (a b : ℝ) : AnalyticAt ℝ (inverseArgumentGerm a b) 0 := by
  have hf : AnalyticAt ℝ (fun p : ℝ×ℝ => p.1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hs : AnalyticAt ℝ (fun p : ℝ×ℝ => (logInverseGerm b p).2) 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (logInverseGerm_analytic b)
  exact (analyticAt_const.mul hf).div (analyticAt_const.add hs) (by simp [logInverseGerm_zero])

/-- Exact identity after inclusion of the flat residual of the real
logarithmic distance. -/
theorem log_inverse_equation {a b d x ell : ℝ} (ha : 0<a) (hx : 0<x) (hl : 0<ell) :
    logInverseMap b (ell⁻¹,a*x/ell-1) =
      logInputAffine a b d (logInputs ell) +
        ( (0:ℝ),-(ell-(a*x-b*Real.log x+d))/ell) := by
  have hp : 0<a*x/ell := div_pos (mul_pos ha hx) hl
  have he : Real.log (a*x/ell) = Real.log a+Real.log x-Real.log ell := by
    rw [Real.log_div (mul_ne_zero ha.ne' hx.ne') hl.ne',Real.log_mul ha.ne' hx.ne']
  ext
  · simp [logInverseMap,logInputAffine,logInputs]
  · simp only [logInverseMap,logInputAffine,logInputs,Prod.snd_add]
    rw [show 1+(a*x/ell-1)=a*x/ell by ring,he]
    field_simp [hl.ne'] <;> ring

theorem log_ratio_coordinate_tendsto {a : ℝ} (ha : 0<a) {ell : ℝ→ℝ}
    (h : Tendsto (fun x => ell x/x) atTop (𝓝 a)) (hell : Tendsto ell atTop atTop) :
    Tendsto (fun x => ((ell x)⁻¹,a*x/ell x-1)) atTop (𝓝 (0:ℝ×ℝ)) := by
  have h1 := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp hell
  have h2 := (tendsto_const_nhds (x:=a)).div h ha.ne'
  rw [div_self ha.ne'] at h2
  have h3 : Tendsto (fun x => a*x/ell x-1) atTop (𝓝 0) := by
    have hh := h2.sub (tendsto_const_nhds (x:=(1:ℝ)))
    simp only [sub_self] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),hell.eventually (eventually_gt_atTop (0:ℝ))] with x hx hl
    field_simp [hx.ne',hl.ne']
  exact h1.prodMk_nhds h3

theorem inverseArgumentGerm_actual {a b d : ℝ} (ha : 0<a) {ell : ℝ→ℝ}
    (h : Tendsto (fun x => ell x/x) atTop (𝓝 a)) (hell : Tendsto ell atTop atTop) :
    ∀ᶠ x in atTop,
      inverseArgumentGerm a b (logInputAffine a b d (logInputs (ell x))+
        ( (0:ℝ),-(ell x-(a*x-b*Real.log x+d))/ell x))=x⁻¹ := by
  have ht := log_ratio_coordinate_tendsto ha h hell
  filter_upwards [ht.eventually (logInverseGerm_left b),eventually_gt_atTop (0:ℝ),
    hell.eventually (eventually_gt_atTop (0:ℝ))] with x hleft hx hl
  rw [← log_inverse_equation ha hx hl,inverseArgumentGerm,hleft]
  simp only [logInverseMap]
  rw [show 1+(a*x/ell x-1)=a*x/ell x by ring]
  field_simp [ha.ne',hx.ne',hl.ne']

/-- For any analytic scalar germ, the exact inverse argument and the
frequency-independent two-parameter analytic model differ by an
all-orders flat term. -/
theorem log_germ_flat_match {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b d : ℝ} (ha : 0<a) {ell : ℝ→ℝ}
    (h : Tendsto (fun x => ell x/x) atTop (𝓝 a)) (hell : Tendsto ell atTop atTop)
    (herr : RealFlat (fun x => ell x-(a*x-b*Real.log x+d)))
    {f : ℝ → E} (hf : AnalyticAt ℝ f 0) :
    ∀ N : ℕ, Tendsto (fun x => x^N*‖f x⁻¹-
      f (inverseGeneratorGerm a b d (logInputs (ell x)))‖) atTop (𝓝 0) := by
  let F := fun p => f (inverseArgumentGerm a b p)
  have hF : AnalyticAt ℝ F 0 := by
    have hh : AnalyticAt ℝ f (inverseArgumentGerm a b 0) := by
      rw [inverseArgumentGerm_zero]; exact hf
    exact hh.comp (inverseArgumentGerm_analytic a b)
  obtain ⟨K,S,hS,hLip⟩ := hF.hasStrictFDerivAt.exists_lipschitzOnWith
  let p := fun x => logInputAffine a b d (logInputs (ell x))
  let e := fun x => ( (0:ℝ),-(ell x-(a*x-b*Real.log x+d))/ell x)
  have hp : Tendsto p atTop (𝓝 0) := (logInputAffine_tendsto a b d).comp hell
  have he : Tendsto e atTop (𝓝 0) := by
    have h' := herr.tendsto.neg.mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp hell)
    simp only [neg_zero,zero_mul] at h'
    simpa [e,div_eq_mul_inv] using (tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds h'
  have hp' : Tendsto (fun x => p x+e x) atTop (𝓝 0) := by simpa using hp.add he
  intro N
  have ht := (herr N).norm.const_mul (K:ℝ)
  simp only [norm_zero,mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    positivity
  filter_upwards [hp.eventually hS,hp'.eventually hS,inverseArgumentGerm_actual (b:=b) (d:=d) ha h hell,
    eventually_ge_atTop (0:ℝ),hell.eventually (eventually_ge_atTop (1:ℝ))] with x hx hx' hact hx0 hl
  have hb := (lipschitzOnWith_iff_norm_sub_le.mp hLip) hx' hx
  have heq : (p x+e x)-p x=e x := by abel
  rw [heq] at hb
  have hne : ‖e x‖ ≤ ‖ell x-(a*x-b*Real.log x+d)‖ := by
    dsimp [e]
    rw [abs_zero,max_eq_right (abs_nonneg _),abs_div,abs_neg,abs_of_nonneg (show 0≤ell x by linarith)]
    exact div_le_self (abs_nonneg _) hl
  change ‖f (inverseArgumentGerm a b (p x+e x))-f (inverseArgumentGerm a b (p x))‖ ≤ _ at hb
  rw [hact] at hb
  have hmodel : inverseArgumentGerm a b (p x)=inverseGeneratorGerm a b d (logInputs (ell x)) := rfl
  rw [hmodel] at hb
  rw [norm_mul,norm_pow,Real.norm_of_nonneg hx0]
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hne K.coe_nonneg))
    (pow_nonneg hx0 N)).trans_eq (by ring)

end M15.Normalized.ComplexGeometry
