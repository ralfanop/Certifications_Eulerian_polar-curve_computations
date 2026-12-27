import M15_V607H_PotentialLogExpansion
import M15_V607H_IteratedRadialPolynomials

/-! The actual proper-distance scaled potential on a fixed nonprincipal
ray. The rational source germ must be shifted in the generator before
the two-scale logarithmic inverse is composed. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Asymptotics
namespace M15.Normalized.ComplexGeometry

def shiftedPotentialGerm (k : ℝ) (n : ℕ) (c : ℂ) (y : ℝ) (u : ℝ) : ℂ :=
  potentialGerm k n c ((u:ℂ)/(1+I*(y:ℂ)*(u:ℂ)))

theorem shiftedPotentialGerm_analytic {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) :
    AnalyticAt ℝ (shiftedPotentialGerm k n c y) 0 := by
  let h : ℝ→ℂ := fun u => (u:ℂ)/(1+I*(y:ℂ)*(u:ℂ))
  have hf : AnalyticAt ℝ (fun u : ℝ => (u:ℂ)) 0 := Complex.ofRealCLM.analyticAt _
  have hh : AnalyticAt ℝ h 0 := hf.div (analyticAt_const.add (analyticAt_const.mul hf)) (by simp)
  have hz : h 0=0 := by simp [h]
  exact (show AnalyticAt ℝ (potentialGerm k n c) (h 0) by
    rw [hz]; exact (potentialGerm_analytic hk hn c).restrictScalars (𝕜:=ℝ)).comp hh

theorem shiftedPotentialGerm_inverse (k : ℝ) (n : ℕ) (c : ℂ) (y : ℝ) {x : ℝ} (hx : 0<x) :
    shiftedPotentialGerm k n c y x⁻¹=potentialGerm k n c (shifted y x)⁻¹ := by
  unfold shiftedPotentialGerm
  congr 1
  have hc : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  have hz : shifted y x≠0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [shifted] at hr
    linarith
  rw [Complex.ofReal_inv]
  change (x:ℂ)⁻¹/(1+I*(y:ℂ)*(x:ℂ)⁻¹)=(shifted y x)⁻¹
  have he : 1+I*(y:ℂ)*(x:ℂ)⁻¹=shifted y x/(x:ℂ) := by
    unfold shifted
    field_simp [hc]
    ring
  rw [he]
  field_simp [hc,hz]

def sheetPotentialLogGerm (k : ℝ) (n : ℕ) (c : ℂ) (y : ℝ) (p : ℝ×ℝ) : ℂ :=
  shiftedPotentialGerm k n c y (inverseGeneratorGerm (2*(n:ℝ)*k) (2*((n:ℝ)-1)) (logOffset k n) p)

theorem sheetPotentialLogGerm_analytic {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) :
    AnalyticAt ℝ (sheetPotentialLogGerm k n c y) 0 := by
  exact (show AnalyticAt ℝ (shiftedPotentialGerm k n c y)
    (inverseGeneratorGerm (2*(n:ℝ)*k) (2*((n:ℝ)-1)) (logOffset k n) 0) by
    rw [inverseGeneratorGerm_zero]; exact shiftedPotentialGerm_analytic hk hn c y).comp
      (inverseGeneratorGerm_analytic _ _ _)

theorem sheetPotentialLogGerm_principal (k : ℝ) (n : ℕ) (c : ℂ) :
    sheetPotentialLogGerm k n c 0=properPotentialLogGerm k n c := by
  funext p
  simp [sheetPotentialLogGerm,shiftedPotentialGerm,properPotentialLogGerm]

theorem actual_sheet_potential_generator_flat {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (y : ℝ) (N : ℕ) :
    Tendsto (fun x : ℝ => x^N*‖continuedDistance k hk.le n x y^4*P k n c (shifted y x)-
      shiftedPotentialGerm k n c y x⁻¹‖) atTop (𝓝 0) := by
  have h := (((stripFlat_proper4_P hk hn (abs_nonneg y) c) N).comp (tailFilter_fixed y)).norm
  simp only [norm_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [shiftedPotentialGerm_inverse k n c y hx]
  change x^N*‖_‖≤‖shifted y x^N*(_ - _)‖
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ hx.le (by simpa [shifted] using
    (le_abs_self (shifted y x).re).trans (Complex.abs_re_le_norm (shifted y x))) N

theorem actual_sheet_potential_log_flat {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) (N : ℕ) :
    Tendsto (fun x : ℝ => x^N*‖continuedDistance k hk.le n x y^4*P k n c (shifted y x)-
      sheetPotentialLogGerm k n c y (logInputs (Real.log ((scaledGenerator k hk.le n).distance x)))‖) atTop (𝓝 0) := by
  let f := shiftedPotentialGerm k n c y
  have h := log_germ_flat_match (a:=2*(n:ℝ)*k) (b:=2*((n:ℝ)-1)) (d:=logOffset k n)
    (by positivity) (log_distance_over_generator hk hn) (log_distance_tendsto hk n)
    (log_distance_flat hk hn) (shiftedPotentialGerm_analytic hk hn c y) N
  have h' := actual_sheet_potential_generator_flat hk hn c y N
  have hs := h'.add h
  simp only [add_zero] at hs
  refine squeeze_zero' ?_ ?_ hs
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (pow_nonneg hx N)

theorem actual_sheet_potential_log_flat_ell {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) (N : ℕ) :
    Tendsto (fun ell : ℝ => ell^N*‖continuedDistance k hk.le n
        ((scaledGenerator k hk.le n).U (Real.exp ell)) y ^4*
        P k n c (shifted y ((scaledGenerator k hk.le n).U (Real.exp ell)))-
      sheetPotentialLogGerm k n c y (logInputs ell)‖) atTop (𝓝 0) := by
  let g := scaledGenerator k hk.le n
  have h0 := actual_sheet_potential_log_flat hk hn c y N
  have h := ((log_distance_over_generator hk hn).pow N).mul h0
  simp only [mul_zero] at h
  have hU : Tendsto (fun ell : ℝ => g.U (Real.exp ell)) atTop atTop :=
    g.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  apply (h.comp hU).congr'
  filter_upwards [hU.eventually (eventually_gt_atTop (0:ℝ))] with ell hx
  change (Real.log (g.distance (g.U (Real.exp ell)))/g.U (Real.exp ell))^N *
    ((g.U (Real.exp ell))^N*_) = ell^N*_
  simp only [g.distance_U,Real.log_exp]
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hx.ne']
  have hd := g.distance_U (Real.exp ell)
  dsimp [g] at hd
  rw [hd,Real.log_exp]

theorem actual_sheet_potential_log_all_orders {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (y : ℝ) :
    ∃ p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℂ,
      (∀ᶠ z in 𝓝 (0:ℝ×ℝ), HasSum (fun m => p m (fun _ => z)) (sheetPotentialLogGerm k n c y z)) ∧
      ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖continuedDistance k hk.le n
        ((scaledGenerator k hk.le n).U (Real.exp ell)) y^4*
        P k n c (shifted y ((scaledGenerator k hk.le n).U (Real.exp ell)))-
        p.partialSum (N+1) (logInputs ell)‖) atTop (𝓝 0) := by
  obtain ⟨p,hp,hr⟩ := two_scale_analytic_remainder (sheetPotentialLogGerm_analytic hk hn c y)
  refine ⟨p,hp,fun N => ?_⟩
  obtain ⟨C,hC,hb⟩ := hr (N+1)
  have hsmall : Tendsto (fun ell : ℝ => ell^N*‖sheetPotentialLogGerm k n c y (logInputs ell)-
      p.partialSum (N+1) (logInputs ell)‖) atTop (𝓝 0) := by
    have ht := (logInputs_norm_pow_small N).const_mul C
    simp only [mul_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
    filter_upwards [logInputs_tendsto.eventually hb,eventually_ge_atTop (0:ℝ)] with x hh hx
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hx N)).trans_eq (by ring)
  have hh := (actual_sheet_potential_log_flat_ell hk hn c y N).add hsmall
  simp only [add_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (pow_nonneg hx N)

end M15.Normalized.ComplexGeometry
