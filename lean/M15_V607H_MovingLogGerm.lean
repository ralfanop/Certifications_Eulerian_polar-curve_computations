import M15_V607H_PotentialLogExpansion

/-! Exact translation ell -> ell+log v, retaining the third bounded
variable log(v)/ell. This germ supplies coherent homogeneous source
coefficients for all moving proper-distance points. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Asymptotics Complex
namespace M15.Normalized.ComplexGeometry

abbrev LogTriple := ℝ×(ℝ×ℝ)

def shiftLogInputs (p : LogTriple) : ℝ×ℝ :=
  (p.1/(1+p.2.2),(p.2.1+p.1*Real.log (1+p.2.2))/(1+p.2.2))

theorem shiftLogInputs_zero : shiftLogInputs 0=0 := by simp [shiftLogInputs]

theorem shiftLogInputs_analytic : AnalyticAt ℝ shiftLogInputs 0 := by
  have ht : AnalyticAt ℝ (fun p : LogTriple => p.1) 0 := (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).analyticAt _
  have hp : AnalyticAt ℝ (fun p : LogTriple => p.2) 0 := (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).analyticAt _
  have hw : AnalyticAt ℝ (fun p : LogTriple => p.2.1) 0 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hp
  have hz : AnalyticAt ℝ (fun p : LogTriple => p.2.2) 0 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hp
  let D : LogTriple → ℝ := fun p => 1+p.2.2
  have hD : AnalyticAt ℝ D 0 := analyticAt_const.add hz
  have hD0 : D 0=1 := by simp [D]
  have hl := (show AnalyticAt ℝ Real.log (D 0) by rw [hD0]; exact analyticAt_log (by norm_num)).comp hD
  exact (ht.div hD (by simp [D])).prod ((hw.add (ht.mul hl)).div hD (by simp [D]))

def movingLogInputs (ell v : ℝ) : LogTriple :=
  (ell⁻¹,(Real.log ell/ell,Real.log v/ell))

theorem shiftLogInputs_exact {ell v : ℝ} (he : 0<ell) (hv : 1≤v) :
    shiftLogInputs (movingLogInputs ell v)=logInputs (ell+Real.log v) := by
  have hlog : 0≤Real.log v := Real.log_nonneg hv
  have hp : 0<ell+Real.log v := by linarith
  have hD : 0<1+Real.log v/ell := by positivity
  have hl : Real.log (ell+Real.log v)=Real.log ell+Real.log (1+Real.log v/ell) := by
    rw [← Real.log_mul he.ne' hD.ne']
    congr 1; field_simp [he.ne']
  ext <;> simp only [shiftLogInputs,movingLogInputs,logInputs]
  · field_simp [he.ne',hp.ne']
  · rw [hl]; field_simp [he.ne',hp.ne']

def movingPotentialLogGerm (k : ℝ) (n : ℕ) (c : ℂ) (p : LogTriple) : ℂ :=
  properPotentialLogGerm k n c (shiftLogInputs p)

theorem movingPotentialLogGerm_analytic {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) :
    AnalyticAt ℝ (movingPotentialLogGerm k n c) 0 := by
  exact (show AnalyticAt ℝ (properPotentialLogGerm k n c) (shiftLogInputs 0) by
    rw [shiftLogInputs_zero]; exact properPotentialLogGerm_analytic hk hn c).comp shiftLogInputs_analytic

theorem movingLogInputs_norm {ell v : ℝ} (he : Real.exp 1≤ell) (hv : 1≤v) :
    ‖movingLogInputs ell v‖ ≤ (Real.log ell/ell)*(1+Real.log v) := by
  have hp := (Real.exp_pos 1).trans_le he
  have hl : 1≤Real.log ell := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hv' : 0≤Real.log v := Real.log_nonneg hv
  have h0 : 0≤Real.log ell/ell := by positivity
  simp only [movingLogInputs,Prod.norm_def,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    Real.norm_of_nonneg h0,Real.norm_of_nonneg (div_nonneg hv' hp.le)]
  apply max_le
  · rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    have hh : Real.log ell/ell*(1+Real.log v)*ell=Real.log ell*(1+Real.log v) := by field_simp [hp.ne']
    rw [hh]
    nlinarith [mul_nonneg (show 0≤Real.log ell by linarith) hv']
  · apply max_le
    · exact le_mul_of_one_le_right h0 (by linarith)
    · apply (div_le_iff₀ hp).mpr
      have hh : Real.log ell/ell*(1+Real.log v)*ell=Real.log ell*(1+Real.log v) := by field_simp [hp.ne']
      rw [hh]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) hv']

theorem movingLogInputs_inverse_le {ell v : ℝ} (he : 0<ell) :
    1/ell ≤ ‖movingLogInputs ell v‖ := by
  exact (show 1/ell=‖ell⁻¹‖ by rw [Real.norm_of_nonneg (inv_nonneg.mpr he.le),one_div]).le.trans
    (norm_fst_le (movingLogInputs ell v))

theorem log_power_growth (N : ℕ) {v : ℝ} (hv : 1≤v) :
    (1+Real.log v)^N ≤ ((N.factorial:ℝ)*Real.exp 1)*v := by
  have hp : 0<v := zero_lt_one.trans_le hv
  have h := Real.pow_div_factorial_le_exp (1+Real.log v) (by linarith [Real.log_nonneg hv]) N
  have hf : 0<(N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hh := (div_le_iff₀ hf).mp h
  rw [Real.exp_add,Real.exp_log hp] at hh
  exact hh.trans_eq (by ring)

theorem movingHomogeneous (p : FormalMultilinearSeries ℝ LogTriple ℂ) (m : ℕ) (ell v : ℝ) :
    p m (fun _ => movingLogInputs ell v)=ell⁻¹^m • p m (fun _ => ((1:ℝ),(Real.log ell,Real.log v))) := by
  have h : movingLogInputs ell v=ell⁻¹ • ((1:ℝ),(Real.log ell,Real.log v)) := by
    ext <;> simp [movingLogInputs,div_eq_mul_inv,mul_comm]
  rw [h]
  simpa [Finset.prod_const] using (p m).map_smul_univ
    (fun _ => ell⁻¹) (fun _ => ((1:ℝ),(Real.log ell,Real.log v)))

end M15.Normalized.ComplexGeometry
