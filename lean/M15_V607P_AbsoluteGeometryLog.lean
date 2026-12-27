import M15_V607P_JacobianGerm

/-! Transfer the inverse-generator germs to the actual real logarithmic
distance, without using frequency-dependent coefficients. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem StripFlat.fixed_norm {B : ℝ} {f : ℝ×ℝ→ℂ} (h : StripFlat B f)
    {y : ℝ} (hy : |y|≤B) (N : ℕ) :
    Tendsto (fun x : ℝ => x^N*‖f (x,y)‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => (x,y)) atTop (tailFilter B) :=
    tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => hy))
  have hh := ((h N).comp ht).norm
  simp only [norm_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  change x^N*‖f (x,y)‖≤‖shifted y x^N*f (x,y)‖
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by
    simpa [shifted_re] using (le_abs_self (shifted y x).re).trans (abs_re_le_norm (shifted y x))) _) (norm_nonneg _)

def inverseLogParam (k : ℝ) (n : ℕ) : ℝ×ℝ→ℝ :=
  inverseGeneratorGerm (2*(n:ℝ)*k) (2*((n:ℝ)-1)) (logOffset k n)

def actualLogProfile {k : ℝ} (hk : 0<k) (n : ℕ) (f : ℝ→ℂ) (ell : ℝ) : ℂ :=
  f ((scaledGenerator k hk.le n).U (Real.exp ell))

theorem actualLogProfile_flat {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) {f F : ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun x : ℝ => x^N*‖f x-F x⁻¹‖) atTop (𝓝 0)) :
    ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖actualLogProfile hk n f ell-
      F (inverseLogParam k n (logInputs ell))‖) atTop (𝓝 0) := by
  intro N
  let g := scaledGenerator k hk.le n
  have h := log_germ_flat_match (a:=2*(n:ℝ)*k) (b:=2*((n:ℝ)-1)) (d:=logOffset k n)
    (by positivity) (log_distance_over_generator hk hn) (log_distance_tendsto hk n)
    (log_distance_flat hk hn) hF N
  have h0 : Tendsto (fun x : ℝ => x^N*‖f x-F (inverseLogParam k n (logInputs (Real.log (g.distance x))))‖)
      atTop (𝓝 0) := by
    have hh := (hf N).add h
    simp only [add_zero] at hh
    refine squeeze_zero' ?_ ?_ hh
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (pow_nonneg hx N)
  have h' := ((log_distance_over_generator hk hn).pow N).mul h0
  simp only [mul_zero] at h'
  have hU : Tendsto (fun ell : ℝ => g.U (Real.exp ell)) atTop atTop :=
    g.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  apply (h'.comp hU).congr'
  filter_upwards [hU.eventually (eventually_gt_atTop (0:ℝ))] with ell hx
  change (Real.log (g.distance (g.U (Real.exp ell)))/g.U (Real.exp ell))^N*
    ((g.U (Real.exp ell))^N*_) = ell^N*_
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hx.ne']
  have hd := g.distance_U (Real.exp ell)
  dsimp [g] at hd
  rw [hd,Real.log_exp]
  rfl

theorem actualLogProfile_layers {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) {f F : ℝ→ℂ}
    (hF : AnalyticAt ℝ F 0)
    (hf : ∀ N : ℕ, Tendsto (fun x : ℝ => x^N*‖f x-F x⁻¹‖) atTop (𝓝 0)) :
    ∃ p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℂ,
      (∀ᶠ z in 𝓝 (0:ℝ×ℝ), HasSum (fun m => p m (fun _ => z)) (F (inverseLogParam k n z))) ∧
      HasLogLayers (actualLogProfile hk n f) (twoLogPolynomial p) := by
  have hG : AnalyticAt ℝ (fun p => F (inverseLogParam k n p)) 0 := by
    apply AnalyticAt.comp (f:=inverseLogParam k n)
    · simpa [inverseLogParam,inverseGeneratorGerm_zero] using hF
    · exact inverseGeneratorGerm_analytic _ _ _
  obtain ⟨p,hp,hr⟩ := two_scale_analytic_remainder hG
  refine ⟨p,hp,fun N => ?_⟩
  rw [show (fun ell : ℝ => ell^N*‖actualLogProfile hk n f ell-logLayerSum (twoLogPolynomial p) N ell‖)=
    fun ell => ell^N*‖actualLogProfile hk n f ell-p.partialSum (N+1) (logInputs ell)‖ by
      funext ell; rw [twoLogPolynomial_sum]]
  obtain ⟨C,hC,hb⟩ := hr (N+1)
  have hsmall : Tendsto (fun ell : ℝ => ell^N*‖F (inverseLogParam k n (logInputs ell))-
      p.partialSum (N+1) (logInputs ell)‖) atTop (𝓝 0) := by
    have ht := (logInputs_norm_pow_small N).const_mul C
    simp only [mul_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
    filter_upwards [logInputs_tendsto.eventually hb,eventually_ge_atTop (0:ℝ)] with x hh hx
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hx N)).trans_eq (by ring)
  have hh := (actualLogProfile_flat hk hn hF hf N).add hsmall
  simp only [add_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (pow_nonneg hx N)

def relativeDistance {k : ℝ} (hk : 0<k) (n : ℕ) (y x : ℝ) : ℂ :=
  continuedDistance k hk.le n x y/((scaledGenerator k hk.le n).distance x:ℂ)

def relativeJacobian {k : ℝ} (hk : 0<k) (n : ℕ) (y x : ℝ) : ℂ :=
  Jplus k n (shifted y x)/((scaledGenerator k hk.le n).D x:ℂ)

theorem shift_div_eq (y : ℝ) {x : ℝ} (hx : 0<x) :
    shifted y x/(x:ℂ)=1+(y:ℂ)*I*(x⁻¹:ℝ) := by
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  unfold shifted
  push_cast
  field_simp [hx0]

theorem relativeDistance_flat {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) (N : ℕ) :
    Tendsto (fun x : ℝ => x^N*‖relativeDistance hk n y x-distanceRatioGerm n y x⁻¹‖)
      atTop (𝓝 0) := by
  apply ((stripFlat_distance_ratio hk hn (abs_nonneg y)).fixed_norm (le_refl |y|) N).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [hy,mul_one,relativeDistance,distanceRatioGerm,shift_div_eq y hx,inv_pow]

theorem relativeJacobian_flat {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) (N : ℕ) :
    Tendsto (fun x : ℝ => x^N*‖relativeJacobian hk n y x-jacobianRatioGerm k n y x⁻¹‖)
      atTop (𝓝 0) := by
  apply ((stripFlat_jacobian_ratio hk hn (abs_nonneg y)).fixed_norm (le_refl |y|) N).congr'
  obtain ⟨R,hR,hr⟩ := strip_regular_right_estimates hk hn |y|
  filter_upwards [eventually_ge_atTop R] with x hx
  have hx0 := hR.trans_le hx
  have houter : (x:ℂ)∈outer k n := lt_of_lt_of_le (by norm_num)
    (hr x (by simpa using hx) (by simp)).2.1
  have he : ((x⁻¹:ℝ):ℂ)/(1+(y:ℂ)*I*(x⁻¹:ℝ))=(shifted y x)⁻¹ := by
    rw [← shift_div_eq y hx0,ofReal_inv,div_eq_mul_inv,inv_div]
    have hne : (x:ℂ)≠0 := by exact_mod_cast hx0.ne'
    rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  push_cast at he
  simp only [hy,mul_one,relativeJacobian,jacobianRatioGerm,distanceRatioGerm,he,ofReal_inv,
    shift_div_eq y hx0,inv_pow,Jplus_real k hk.le n hx0 houter]

theorem relativeDistance_log_layers {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) :
    ∃! Q : ℕ→ℂ[X], (∀ m, (Q m).natDegree≤m) ∧
      HasLogLayers (actualLogProfile hk n (relativeDistance hk n y)) Q := by
  obtain ⟨p,_,h⟩ := actualLogProfile_layers hk hn (distanceRatioGerm_analytic n y) (relativeDistance_flat hk hn hy)
  exact ⟨twoLogPolynomial p,⟨twoLogPolynomial_degree p,h⟩,fun Q hQ => logLayers_unique hQ.2 h⟩

theorem relativeJacobian_log_layers {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) :
    ∃! Q : ℕ→ℂ[X], (∀ m, (Q m).natDegree≤m) ∧
      HasLogLayers (actualLogProfile hk n (relativeJacobian hk n y)) Q := by
  obtain ⟨p,_,h⟩ := actualLogProfile_layers hk hn (jacobianRatioGerm_analytic hk hn y) (relativeJacobian_flat hk hn hy)
  exact ⟨twoLogPolynomial p,⟨twoLogPolynomial_degree p,h⟩,fun Q hQ => logLayers_unique hQ.2 h⟩

end M15.Normalized.ComplexGeometry
