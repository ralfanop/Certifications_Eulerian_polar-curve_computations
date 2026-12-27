import M15_V607P_IntegratedPhase
import M15_V607P_AbsoluteProfileArrays

/-! Fully specified logarithmic approximations to the nonlinear radial
coefficients. All local profile coefficients are independent of frequency;
their evaluation at the moving log distance precedes phase integration. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

def sourceOfPhase (K : ℝ→ℝ→ℂ) (p : ℝ→ℂ) (s : ℝ) : ℂ :=
  (fixedScale s:ℂ)^3*applyKernel (volume.restrict (Ioi (1:ℝ))) K fixedDensity p s

theorem sourceOfPhase_meas {K : ℝ→ℝ→ℂ} {p : ℝ→ℂ}
    (hK : StronglyMeasurable (fun z : ℝ×ℝ => K z.1 z.2)) (hp : StronglyMeasurable p) :
    StronglyMeasurable (sourceOfPhase K p) :=
  ((Complex.continuous_ofReal.comp fixedScale_cont).pow 3).stronglyMeasurable.mul
    (applyKernel_meas _ _ _ _ hK fixedDensity_meas hp)

theorem sourceOfPhase_error {K K' : ℝ→ℝ→ℂ} {p p' : ℝ→ℂ}
    (hK : StronglyMeasurable (fun z : ℝ×ℝ => K z.1 z.2))
    (hK' : StronglyMeasurable (fun z : ℝ×ℝ => K' z.1 z.2))
    (hp : StronglyMeasurable p) (hp' : StronglyMeasurable p')
    (hcut : ∀ s v, ¬s<v → K s v=0 ∧ K' s v=0)
    (hKn : ∀ s v, ‖K s v‖≤1) (hKn' : ∀ s v, ‖K' s v‖≤1)
    {C E e : ℝ} (_hC : 0≤C) (hE : 0≤E) (_he : 0≤e)
    (hpb : ∀ v≥1, ‖p v‖≤C) (hpb' : ∀ v≥1, ‖p' v‖≤C)
    (hd : ∀ v≥1, ‖p v-p' v‖≤e)
    (hk : ∀ s v, ‖K s v-K' s v‖≤E) {s : ℝ} (hs : 1≤s) :
    ‖sourceOfPhase K p s-sourceOfPhase K' p' s‖≤(e+E*C)/3 := by
  let F := fun v => K s v*(fixedDensity v*p v)
  let G := fun v => K' s v*(fixedDensity v*p' v)
  have hFm : StronglyMeasurable F :=
    ((hK.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).mul (fixedDensity_meas.mul hp)
  have hGm : StronglyMeasurable G :=
    ((hK'.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).mul (fixedDensity_meas.mul hp')
  have heF : F=(Ioi s).indicator F := by
    funext v
    by_cases h : s<v
    · simp [h]
    · simp [F,h,(hcut s v h).1]
  have heG : G=(Ioi s).indicator G := by
    funext v
    by_cases h : s<v
    · simp [h]
    · simp [G,h,(hcut s v h).2]
  have hdomF (v : ℝ) (hv : v∈Ioi s) : ‖F v‖≤C/v^4 := by
    have hv' := hs.trans (show s<v from hv).le
    unfold F
    rw [norm_mul,norm_mul,fixedDensity_norm hv']
    exact (mul_le_mul (hKn s v) (mul_le_mul_of_nonneg_left (hpb v hv') (by positivity))
      (by positivity) zero_le_one).trans_eq (by ring)
  have hdomG (v : ℝ) (hv : v∈Ioi s) : ‖G v‖≤C/v^4 := by
    have hv' := hs.trans (show s<v from hv).le
    unfold G
    rw [norm_mul,norm_mul,fixedDensity_norm hv']
    exact (mul_le_mul (hKn' s v) (mul_le_mul_of_nonneg_left (hpb' v hv') (by positivity))
      (by positivity) zero_le_one).trans_eq (by ring)
  have hI := inverse_fourth_integrable (zero_lt_one.trans_le hs) C
  have hFi : IntegrableOn F (Ioi s) := hI.mono' hFm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono hdomF)
  have hGi : IntegrableOn G (Ioi s) := hI.mono' hGm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono hdomG)
  have hInt (f : ℝ→ℂ) (hf : f=(Ioi s).indicator f) :
      (∫ v in Ioi (1:ℝ),f v)=∫ v in Ioi s,f v := by
    conv_lhs => rw [hf]
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Ioi_subset_Ioi hs)]
  have hd' (v : ℝ) (hv : v∈Ioi s) : ‖F v-G v‖≤(e+E*C)/v^4 := by
    have hv' := hs.trans (show s<v from hv).le
    change ‖K s v*(fixedDensity v*p v)-K' s v*(fixedDensity v*p' v)‖≤_
    rw [show K s v*(fixedDensity v*p v)-K' s v*(fixedDensity v*p' v)=
      fixedDensity v*(K s v*p v-K' s v*p' v) by ring,norm_mul,fixedDensity_norm hv']
    exact (mul_le_mul_of_nonneg_left (product_difference_bound (hKn s v) (hpb' v hv') (hk s v) (hd v hv')
      zero_le_one hE) (by positivity)).trans_eq (by ring)
  have hmass : ‖∫ v in Ioi s,F v-G v‖≤(e+E*C)/(3*s^3) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← inverse_fourth_mass (zero_lt_one.trans_le hs) (e+E*C)]
    exact integral_mono_ae (hFi.sub hGi).norm (inverse_fourth_integrable (zero_lt_one.trans_le hs) _)
      ((ae_restrict_mem measurableSet_Ioi).mono hd')
  unfold sourceOfPhase applyKernel
  change ‖(fixedScale s:ℂ)^3*(∫ v in Ioi (1:ℝ),F v)-
    (fixedScale s:ℂ)^3*(∫ v in Ioi (1:ℝ),G v)‖≤_
  rw [hInt F heF,hInt G heG,← mul_sub,← integral_sub hFi hGi,norm_mul,norm_pow,fixedScale_eq hs,
    Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hs)]
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq
    (by field_simp [(zero_lt_one.trans_le hs).ne'] <;> ring)

theorem sourceOfPhase_bound {K : ℝ→ℝ→ℂ} {p : ℝ→ℂ}
    (hK : StronglyMeasurable (fun z : ℝ×ℝ => K z.1 z.2)) (hp : StronglyMeasurable p)
    (hcut : ∀ s v, ¬s<v → K s v=0) (hKn : ∀ s v, ‖K s v‖≤1)
    {C : ℝ} (hC : 0≤C) (hp' : ∀ v≥1, ‖p v‖≤C) {s : ℝ} (hs : 1≤s) :
    ‖sourceOfPhase K p s‖≤C/3 := by
  have h := sourceOfPhase_error (p':=fun _ => (0:ℂ)) hK hK hp stronglyMeasurable_const (fun s v hv => ⟨hcut s v hv,hcut s v hv⟩)
    hKn hKn hC (E:=0) (e:=C) le_rfl hC hp' (fun v _ => by simpa using hC)
    (fun v hv => by simpa using hp' v hv) (fun s v => by simp) hs
  simpa [sourceOfPhase,applyKernel] using h

def normalizedPhaseKernel (K : ℝ→ℝ→ℂ) (J : ℝ→ℂ) (s v : ℝ) : ℂ :=
  K s v*((fixedScale s:ℂ)/(fixedScale v:ℂ))^3*(J v/2)

theorem normalizedPhaseKernel_meas {K : ℝ→ℝ→ℂ} {J : ℝ→ℂ}
    (hK : StronglyMeasurable (fun z : ℝ×ℝ => K z.1 z.2)) (hJ : StronglyMeasurable J) :
    StronglyMeasurable (fun z : ℝ×ℝ => normalizedPhaseKernel K J z.1 z.2) := by
  unfold normalizedPhaseKernel
  simp only [div_eq_mul_inv]
  exact (hK.mul (((Complex.continuous_ofReal.comp (fixedScale_cont.comp continuous_fst)).measurable.div
    (Complex.continuous_ofReal.comp (fixedScale_cont.comp continuous_snd)).measurable).stronglyMeasurable.pow 3)).mul
      ((hJ.measurable.comp measurable_snd).stronglyMeasurable.mul stronglyMeasurable_const)

theorem normalizedPhaseKernel_norm {K : ℝ→ℝ→ℂ} {J : ℝ→ℂ}
    (hcut : ∀ s v, ¬s<v → K s v=0) (hK : ∀ s v, ‖K s v‖≤1)
    (hJ : ∀ v, ‖J v‖≤2) (s v : ℝ) : ‖normalizedPhaseKernel K J s v‖≤1 := by
  by_cases hsv : s<v
  · have h1 : ‖((fixedScale s:ℂ)/(fixedScale v:ℂ))^3‖≤1 := by
      rw [norm_pow,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (fixedScale_pos s).le,
        Real.norm_of_nonneg (fixedScale_pos v).le]
      exact pow_le_one₀ (div_nonneg (fixedScale_pos s).le (fixedScale_pos v).le) ((div_le_one (fixedScale_pos v)).mpr (max_le_max_left _ hsv.le))
    rw [normalizedPhaseKernel,norm_mul,norm_mul,norm_div,Complex.norm_ofNat]
    have h2 : ‖J v‖/2≤1 := by linarith [hJ v]
    exact (mul_le_mul (mul_le_mul (hK s v) h1 (norm_nonneg _) zero_le_one) h2 (by positivity) (by norm_num)).trans_eq (by norm_num)
  · simp [normalizedPhaseKernel,hcut s v hsv]

theorem normalizedPhaseKernel_error {K K' : ℝ→ℝ→ℂ} {J J' : ℝ→ℂ}
    (hcut : ∀ s v, ¬s<v → K s v=0 ∧ K' s v=0)
    (hK : ∀ s v, ‖K s v‖≤1) (hJ' : ∀ v, ‖J' v‖≤2)
    {ε : ℝ} (hε : 0≤ε) (hK' : ∀ s v, ‖K s v-K' s v‖≤2*ε)
    (hJ : ∀ v, ‖J v-J' v‖≤ε) (s v : ℝ) :
    ‖normalizedPhaseKernel K J s v-normalizedPhaseKernel K' J' s v‖≤3*ε := by
  by_cases hsv : s<v
  · let a := ((fixedScale s:ℂ)/(fixedScale v:ℂ))^3
    have ha : ‖a‖≤1 := by
      rw [show a=((fixedScale s:ℂ)/(fixedScale v:ℂ))^3 from rfl,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (fixedScale_pos s).le,Real.norm_of_nonneg (fixedScale_pos v).le]
      exact pow_le_one₀ (div_nonneg (fixedScale_pos s).le (fixedScale_pos v).le) ((div_le_one (fixedScale_pos v)).mpr (max_le_max_left _ hsv.le))
    change ‖K s v*a*(J v/2)-K' s v*a*(J' v/2)‖≤_
    rw [show K s v*a*(J v/2)-K' s v*a*(J' v/2)=a*(K s v*J v-K' s v*J' v)/2 by ring,
      norm_div,norm_mul,Complex.norm_ofNat]
    have H := product_difference_bound (hK s v) (hJ' v) (hK' s v) (hJ v) zero_le_one (by positivity)
    have H' := mul_le_mul ha H (norm_nonneg _) zero_le_one
    linarith
  · simp [normalizedPhaseKernel,(hcut s v hsv).1,(hcut s v hsv).2,hε]

def absoluteRadialApprox {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ)
    {y : ℝ} (hy : phase k n y=1) (x : ℝ) (L i : ℕ) (s : ℝ) : ℂ :=
  let J := absoluteJacobianApprox hk hn hy x L
  let p := absoluteSourceApprox hk hn c hy x L
  let K := integratedPhase J
  radialCoefficient (volume.restrict (Ioi (1:ℝ))) (normalizedPhaseKernel K J)
    (fun v => 2*fixedWeight v) (sourceOfPhase K p) i s

end M15.Normalized.ComplexGeometry
