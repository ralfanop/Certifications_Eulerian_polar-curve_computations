import M15_V607H_LogCoordinateMatch
import M15_V607H_ExceptionalRadial

/-! All-order homogeneous coefficients of the concrete proper-distance
potential in (1/ell, log(ell)/ell). The analytic model is independent of
frequency and the difference from the Eulerian potential is flat. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Asymptotics
namespace M15.Normalized.ComplexGeometry

def properPotentialLogGerm (k : ℝ) (n : ℕ) (c : ℂ) (p : ℝ×ℝ) : ℂ :=
  potentialGerm k n c (inverseGeneratorGerm (2*(n:ℝ)*k) (2*((n:ℝ)-1)) (logOffset k n) p : ℂ)

theorem properPotentialLogGerm_analytic {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) :
    AnalyticAt ℝ (properPotentialLogGerm k n c) 0 := by
  have h := (potentialGerm_analytic hk hn c).restrictScalars (𝕜:=ℝ)
  have hI := inverseGeneratorGerm_analytic (2*(n:ℝ)*k) (2*((n:ℝ)-1)) (logOffset k n)
  have hC := (Complex.ofRealCLM.analyticAt _).comp hI
  have h' : AnalyticAt ℝ (potentialGerm k n c)
      ((inverseGeneratorGerm (2*(n:ℝ)*k) (2*((n:ℝ)-1)) (logOffset k n) 0:ℝ):ℂ) := by
    simpa only [inverseGeneratorGerm_zero,Complex.ofReal_zero] using h
  exact (show AnalyticAt ℝ (potentialGerm k n c)
    ((Complex.ofRealCLM ∘ inverseGeneratorGerm (2*(n:ℝ)*k) (2*((n:ℝ)-1)) (logOffset k n)) 0) from h').comp hC

theorem log_distance_tendsto {k : ℝ} (hk : 0<k) (n : ℕ) :
    Tendsto (fun x => Real.log ((scaledGenerator k hk.le n).distance x)) atTop atTop :=
  Real.tendsto_log_atTop.comp (real_distance_atTop hk n)

theorem actual_potential_generator_flat {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (N : ℕ) :
    Tendsto (fun x : ℝ => x^N*‖((scaledGenerator k hk.le n).distance x:ℂ)^4*P k n c (shifted 0 x)-
      potentialGerm k n c (x:ℂ)⁻¹‖) atTop (𝓝 0) := by
  have h := ((stripFlat_proper4_P hk hn (B:=0) le_rfl c) N).comp
    (show Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) by
      simpa only [abs_zero] using tailFilter_fixed 0)
  have hh := h.norm
  simp only [norm_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp only [Function.comp_def,continuedDistance_real,shifted,ofReal_zero,zero_mul,add_zero,
    norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hx,norm_zero]

theorem actual_potential_log_flat {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (N : ℕ) :
    Tendsto (fun x : ℝ => x^N*‖((scaledGenerator k hk.le n).distance x:ℂ)^4*P k n c (shifted 0 x)-
      properPotentialLogGerm k n c (logInputs (Real.log ((scaledGenerator k hk.le n).distance x)))‖) atTop (𝓝 0) := by
  let f : ℝ → ℂ := fun u => potentialGerm k n c (u:ℂ)
  have hf : AnalyticAt ℝ f 0 :=
    (show AnalyticAt ℝ (potentialGerm k n c) (Complex.ofRealCLM 0) by
      simpa using (potentialGerm_analytic hk hn c).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt _)
  have h := log_germ_flat_match (a:=2*(n:ℝ)*k) (b:=2*((n:ℝ)-1)) (d:=logOffset k n)
    (by positivity) (log_distance_over_generator hk hn) (log_distance_tendsto hk n)
    (log_distance_flat hk hn) hf N
  have h' := actual_potential_generator_flat hk hn c N
  have hs := h'.add h
  simp only [add_zero] at hs
  apply squeeze_zero' ?_ ?_ hs
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx N)
  change ‖_ - _‖ ≤ ‖_ - potentialGerm k n c (x:ℂ)⁻¹‖+‖f x⁻¹ - _‖
  rw [show f x⁻¹ = potentialGerm k n c (x:ℂ)⁻¹ by simp [f,Complex.ofReal_inv]]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem actual_potential_log_flat_ell {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) (N : ℕ) :
    Tendsto (fun ell : ℝ => ell^N*‖(Real.exp ell:ℂ)^4*
        P k n c (shifted 0 ((scaledGenerator k hk.le n).U (Real.exp ell)))-
      properPotentialLogGerm k n c (logInputs ell)‖) atTop (𝓝 0) := by
  let g := scaledGenerator k hk.le n
  have h0 := actual_potential_log_flat hk hn c N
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

theorem logInputs_norm_pow_small (N : ℕ) :
    Tendsto (fun ell : ℝ => ell^N*‖logInputs ell‖^(N+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun ell : ℝ => Real.log ell^(N+1)/ell) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (N+1) one_ne_zero
  apply h.congr'
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with ell he
  have hp : 0<ell := (Real.exp_pos 1).trans_le he
  have hlog : 1≤Real.log ell := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hnorm : ‖logInputs ell‖=Real.log ell/ell := by
    rw [logInputs,Prod.norm_def,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      Real.norm_of_nonneg (div_nonneg (by linarith) hp.le),max_eq_right]
    exact (le_div_iff₀ hp).mpr (by rw [inv_mul_cancel₀ hp.ne']; exact hlog)
  rw [hnorm,div_pow,pow_succ]
  field_simp [hp.ne'] <;> ring

theorem homogeneous_log_coefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ (ℝ×ℝ) E) (m : ℕ) {ell : ℝ} :
    p m (fun _ => logInputs ell)=ell⁻¹^m • p m (fun _ => (1,Real.log ell)) := by
  have h : logInputs ell=ell⁻¹ • ((1:ℝ),Real.log ell) := by
    ext <;> simp [logInputs,div_eq_mul_inv,mul_comm]
  rw [h]
  simpa [Finset.prod_const] using (p m).map_smul_univ (fun _ => ell⁻¹) (fun _ => ((1:ℝ),Real.log ell))

/-- The homogeneous coefficient sequence is independent of the frequency.
After truncation at total log order N the scaled remainder tends to zero. -/
theorem actual_potential_log_all_orders {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) :
    ∃ p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℂ,
      (∀ᶠ z in 𝓝 (0:ℝ×ℝ), HasSum (fun m => p m (fun _ => z)) (properPotentialLogGerm k n c z)) ∧
      ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖(Real.exp ell:ℂ)^4*
        P k n c (shifted 0 ((scaledGenerator k hk.le n).U (Real.exp ell)))-
        p.partialSum (N+1) (logInputs ell)‖) atTop (𝓝 0) := by
  obtain ⟨p,hp,hr⟩ := two_scale_analytic_remainder (properPotentialLogGerm_analytic hk hn c)
  refine ⟨p,hp,fun N => ?_⟩
  obtain ⟨C,hC,hb⟩ := hr (N+1)
  have hsmall : Tendsto (fun ell : ℝ => ell^N*‖properPotentialLogGerm k n c (logInputs ell)-
      p.partialSum (N+1) (logInputs ell)‖) atTop (𝓝 0) := by
    have ht := (logInputs_norm_pow_small N).const_mul C
    simp only [mul_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
    filter_upwards [logInputs_tendsto.eventually hb,eventually_ge_atTop (0:ℝ)] with x hh hx
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hx N)).trans_eq (by ring)
  have hh := (actual_potential_log_flat_ell hk hn c N).add hsmall
  simp only [add_zero] at hh
  apply squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (pow_nonneg hx N)

end M15.Normalized.ComplexGeometry
