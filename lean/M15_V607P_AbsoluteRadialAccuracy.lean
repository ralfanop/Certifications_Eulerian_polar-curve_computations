import M15_V607P_AbsoluteRayApprox

/-! A mixed radial/logarithmic remainder for the actual nonprincipal
outgoing solution, with all local coefficient arrays fixed in advance. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

theorem relativeJacobian_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) {y : ℝ}
    (hy : phase k n y=1) : Tendsto (relativeJacobian hk n y) atTop (𝓝 1) := by
  have H := Jplus_shift_ratio hk hn y
  change Tendsto _ atTop (𝓝 (phase k n y)) at H
  rw [hy] at H
  obtain ⟨R,hR,hr⟩ := strip_regular_right_estimates hk hn |y|
  apply H.congr'
  filter_upwards [eventually_ge_atTop R] with x hx
  have houter : (x:ℂ)∈outer k n := lt_of_lt_of_le (by norm_num)
    (hr x (by simpa using hx) (by simp)).2.1
  rw [relativeJacobian,Jplus_real k hk.le n (hR.trans_le hx) houter]

theorem sheetScaledJacobian_close_uniform {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, ‖sheetScaledJacobian hk n y x v-1‖≤1/4 := by
  have h := (relativeJacobian_limit hk hn hy).eventually (Metric.ball_mem_nhds (1:ℂ) (by norm_num : 0<(1/4:ℝ)))
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ)] with x hx hx0
  intro v
  have H := hT _ (hx.trans (sheetScaledPoint_ge (scaledGenerator k hk.le n) hx0 v))
  exact (by simpa [Metric.mem_ball,dist_eq_norm,relativeJacobian,sheetScaledJacobian] using H :
    ‖sheetScaledJacobian hk n y x v-1‖<1/4).le

theorem absoluteRadialApprox_accuracy {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) (L : ℕ) :
    ∃ H : ℕ→ℝ, (∀ i, 0≤H i) ∧ ∀ᶠ x : ℝ in atTop,
      ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R<x →
      ∀ i : ℕ, ∀ s≥1,
        ‖sheetRadialCoefficient hk n c y x i s-absoluteRadialApprox hk hn c hy x (L+1) i s‖≤
          H i/(Real.log ((scaledGenerator k hk.le n).distance x))^(L+1) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨C,hC,hC'⟩ := actualSourceApprox_uniform_bound hk hn c hy (L+1)
  let H := fun i => kernelErrorBound 1 C i*(3+2*C)
  refine ⟨H,fun i => mul_nonneg (kernelErrorBound_nonneg zero_le_one hC.le i) (by positivity),?_⟩
  filter_upwards [hC',sheetScaledJacobian_close_uniform hk hn hy,absoluteJacobianApprox_error hk hn hy (L+1),
    absoluteSourceApprox_error hk hn c hy (L+1),eventually_gt_atTop (0:ℝ),
    (log_distance_tendsto hk n).eventually (eventually_ge_atTop (4:ℝ))] with x hp hj herrJ herrP hx hell
  intro d hd i s hs
  let ell := Real.log (g.distance x)
  let ε := 1/ell^(L+1)
  let J := sheetScaledJacobian hk n y x
  let J' := absoluteJacobianApprox hk hn hy x (L+1)
  let p := sheetScaledPotential hk n c y x
  let p' := absoluteSourceApprox hk hn c hy x (L+1)
  let K := integratedPhase J
  let K' := integratedPhase J'
  let W := fun v => (2:ℂ)*fixedWeight v
  let μ := volume.restrict (Ioi (1:ℝ))
  have he0 : 0<ell := by dsimp [ell,g]; linarith
  have he : 0≤ε := by dsimp [ε]; positivity
  have he1 : ε≤1/4 := by
    have hell' : 4≤ell := hell
    have h := pow_le_pow_right₀ (show 1≤ell by linarith) (show 1≤L+1 by omega)
    rw [pow_one] at h
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) (hell'.trans h))
  have hJcont : Continuous J := d.sheetScaledJacobian_cont hx hd.le
  have hJ'cont : Continuous J' := translatedLogArray_cont _ _ he0
  have hpn : StronglyMeasurable p := (d.sheetScaledProfiles_meas hx hd.le).2
  have hp'n : StronglyMeasurable p' := (translatedLogArray_cont _ _ he0).stronglyMeasurable
  have hJn (v : ℝ) : ‖J v-1‖≤1/4 := hj v
  have hJ'n (v : ℝ) : ‖J' v-1‖≤1/2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub (J' v) (J v) 1).trans ?_
    rw [norm_sub_rev (J' v)]
    linarith [herrJ v,hJn v,he1]
  have hJbound (v : ℝ) : ‖J v‖≤2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (J v) 1 0
    simp only [sub_zero,norm_one] at h
    linarith [hJn v]
  have hJ'bound (v : ℝ) : ‖J' v‖≤2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (J' v) 1 0
    simp only [sub_zero,norm_one] at h
    linarith [hJ'n v]
  have hJre (u : ℝ) (_hu : 1≤u) : (1/2:ℝ)≤(J u).re := by
    have h := (abs_re_le_norm (J u-1)).trans (hJn u)
    rw [sub_re,one_re] at h
    linarith [neg_abs_le ((J u).re-1)]
  have hJ're (u : ℝ) (_hu : 1≤u) : (1/2:ℝ)≤(J' u).re := by
    have h := (abs_re_le_norm (J' u-1)).trans (hJ'n u)
    rw [sub_re,one_re] at h
    linarith [neg_abs_le ((J' u).re-1)]
  have hKm := integratedPhase_meas hJcont
  have hKm' := integratedPhase_meas hJ'cont
  have hKb := integratedPhase_bound hJcont hJre
  have hKb' := integratedPhase_bound hJ'cont hJ're
  have hKclose := integratedPhase_error hJcont hJ'cont hJre hJ're he (fun u _ => herrJ u)
  have hcut (s v : ℝ) (h : ¬s<v) : K s v=0 ∧ K' s v=0 := by simp [K,K',integratedPhase,h]
  have hSource (v : ℝ) (hv : 1≤v) : ‖sourceOfPhase K p v‖≤C :=
    (sourceOfPhase_bound hKm hpn (fun s v h => (hcut s v h).1) hKb hC.le
      (fun u _ => (hp u).1) hv).trans (by linarith)
  have hSource' (v : ℝ) (hv : 1≤v) : ‖sourceOfPhase K' p' v‖≤C :=
    (sourceOfPhase_bound hKm' hp'n (fun s v h => (hcut s v h).2) hKb' hC.le
      (fun u _ => (hp u).2) hv).trans (by linarith)
  have hE : 0≤(3+2*C)*ε := by positivity
  have hSourceClose (v : ℝ) (hv : 1≤v) : ‖sourceOfPhase K p v-sourceOfPhase K' p' v‖≤(3+2*C)*ε := by
    refine (sourceOfPhase_error hKm hKm' hpn hp'n hcut hKb hKb' hC.le (by positivity : 0≤2*ε) he
      (fun u _ => (hp u).1) (fun u _ => (hp u).2) (fun u _ => herrP u) hKclose hv).trans ?_
    nlinarith [mul_nonneg hC.le he]
  have hKnorm := normalizedPhaseKernel_norm (fun s v h => (hcut s v h).1) hKb hJbound
  have hKnorm' := normalizedPhaseKernel_norm (fun s v h => (hcut s v h).2) hKb' hJ'bound
  have hKnclose (t : ℝ) (_ht : t∈Ici (1:ℝ)) (u : ℝ) (_hu : u∈Ici (1:ℝ)) :
      ‖normalizedPhaseKernel K J t u-normalizedPhaseKernel K' J' t u‖≤(3+2*C)*ε :=
    (normalizedPhaseKernel_error hcut hKb hJ'bound he hKclose herrJ t u).trans (by nlinarith [mul_nonneg hC.le he])
  have hw : Integrable W μ := fixedWeight_mass.1.const_mul 2
  have hwm : StronglyMeasurable W := stronglyMeasurable_const.mul fixedWeight_meas
  have hmass : (∫ u,‖W u‖ ∂μ)≤1 := by
    unfold W
    simp only [norm_mul,Complex.norm_ofNat,integral_const_mul]
    change 2*(∫ u in Ioi (1:ℝ),‖fixedWeight u‖)≤1
    rw [fixedWeight_mass.2]
    norm_num
  have hset : ∀ᵐ u ∂μ, u∈Ici (1:ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show 1<u from hu).le
  have H' := radialCoefficient_causal_stability μ (normalizedPhaseKernel K J) (normalizedPhaseKernel K' J') W
    (sourceOfPhase K p) (sourceOfPhase K' p') (Ici 1)
    (normalizedPhaseKernel_meas hKm hJcont.stronglyMeasurable)
    (normalizedPhaseKernel_meas hKm' hJ'cont.stronglyMeasurable) hKnorm hKnorm' hwm hw hset
    (sourceOfPhase_meas hKm hpn) (sourceOfPhase_meas hKm' hp'n)
    zero_le_one hC.le hE hmass hSource hSource' hSourceClose hKnclose i s hs
  have hphase : sheetScaledPhase hk n y x=K := d.sheetScaledPhase_integrated hx hd
  have hsource : sheetScaledSource hk n c y x=sourceOfPhase K p := by
    unfold sheetScaledSource sourceOfPhase
    rw [hphase]
  unfold sheetRadialCoefficient absoluteRadialApprox
  dsimp only
  rw [hsource]
  have heq := radialCoefficient_kernel_weight_congr μ (sheetScaledKernel hk n y x)
    (normalizedPhaseKernel K J) (sheetScaledWeight hk n y x) W (sourceOfPhase K p)
    (fun t u => by unfold sheetScaledKernel sheetScaledWeight normalizedPhaseKernel J W
                   rw [hphase]; ring) i s
  rw [heq]
  exact H'.trans_eq (by dsimp [H,ε,ell,g]; ring)

end M15.Normalized.ComplexGeometry
