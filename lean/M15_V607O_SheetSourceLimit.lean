import M15_V607O_RadialLimit

/-! A uniform integrable majorant for rescaled sources, including
sources multiplied by an inverse-log normalization. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

def sheetSourceOf {k : ℝ} (hk : 0<k) (n : ℕ) (y x : ℝ) (p : ℝ→ℂ) (s : ℝ) : ℂ :=
  (fixedScale s:ℂ)^3*applyKernel (volume.restrict (Ioi (1:ℝ)))
    (sheetScaledPhase hk n y x) fixedDensity p s

theorem sheetSourceOf_eq {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y x : ℝ) :
    sheetSourceOf hk n y x (sheetScaledPotential hk n c y x)=sheetScaledSource hk n c y x := rfl

theorem sheetSourceOf_meas {k : ℝ} {n : ℕ} {c : ℂ} {y x : ℝ} {hk : 0<k}
    (d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)))
    (hx : 0<x) (hd : d.R≤x) {p : ℝ→ℂ} (hp : StronglyMeasurable p) :
    StronglyMeasurable (sheetSourceOf hk n y x p) :=
  ((Complex.continuous_ofReal.comp fixedScale_cont).pow 3).stronglyMeasurable.mul
    (applyKernel_meas _ _ _ _ (d.sheetScaledPhase_regular hx hd).1 fixedDensity_meas hp)

theorem fixedDensity_norm {v : ℝ} (hv : 1≤v) :
    ‖fixedDensity v‖=1/v^4 := by
  rw [fixedDensity,fixedScale_eq hv,norm_div,norm_pow,norm_one,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hv)]

theorem inverse_fourth_integrable {s : ℝ} (hs : 0<s) (C : ℝ) :
    IntegrableOn (fun v : ℝ => C/v^4) (Ioi s) := by
  have h := (integrableOn_Ioi_rpow_of_lt (a:=(-4:ℝ)) (by norm_num) hs).const_mul C
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.rpow_neg (hs.trans hv).le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  ring

theorem inverse_fourth_mass {s : ℝ} (hs : 0<s) (C : ℝ) :
    (∫ v in Ioi s, C/v^4)=C/(3*s^3) := by
  have he : (fun v : ℝ => C/v^4) =ᵐ[volume.restrict (Ioi s)] fun v => C*v^(-4:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.rpow_neg (hs.trans hv).le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    ring
  rw [integral_congr_ae he,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hs]
  norm_num
  rw [Real.rpow_neg hs.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  field_simp [hs.ne'] <;> simp [mul_comm]

theorem sheetSourceOf_bound {k : ℝ} {n : ℕ} {c : ℂ} {y x : ℝ} {hk : 0<k}
    (d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)))
    (hx : 0<x) (hd : d.R≤x) {p : ℝ→ℂ} (hp : StronglyMeasurable p)
    {C : ℝ} (_hC : 0≤C) (hb : ∀ v≥1, ‖p v‖≤C) {s : ℝ} (hs : 1≤s) :
    ‖sheetSourceOf hk n y x p s‖≤C/3 := by
  let F := fun v => sheetScaledPhase hk n y x s v*(fixedDensity v*p v)
  have hsm : StronglyMeasurable F :=
    (((d.sheetScaledPhase_regular hx hd).1.measurable.comp
      (measurable_const.prodMk measurable_id)).stronglyMeasurable).mul (fixedDensity_meas.mul hp)
  have he : F=(Ioi s).indicator F := by
    funext v
    by_cases h : s<v
    · simp [h]
    · simp [F,sheetScaledPhase,h]
  have hdom (v : ℝ) (hv : v∈Ioi s) : ‖F v‖≤C/v^4 := by
    have hv' := hs.trans (show s<v from hv).le
    have hpos : 0≤1/v^4 := by positivity
    dsimp only [F]
    rw [norm_mul,norm_mul,fixedDensity_norm hv']
    exact (mul_le_mul ((d.sheetScaledPhase_regular hx hd).2 s v) (mul_le_mul_of_nonneg_left (hb v hv') hpos)
      (by positivity) zero_le_one).trans_eq (by ring)
  have hI := inverse_fourth_integrable (zero_lt_one.trans_le hs) C
  have hFi : IntegrableOn F (Ioi s) :=
    hI.mono' hsm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono hdom)
  have hmass : ‖∫ v in Ioi s,F v‖≤C/(3*s^3) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← inverse_fourth_mass (zero_lt_one.trans_le hs) C]
    exact integral_mono_ae hFi.norm hI ((ae_restrict_mem measurableSet_Ioi).mono hdom)
  unfold sheetSourceOf applyKernel
  change ‖(fixedScale s:ℂ)^3*∫ v in Ioi (1:ℝ),F v‖≤_
  have hInt : (∫ v in Ioi (1:ℝ),F v)=∫ v in Ioi s,F v := by
    conv_lhs => rw [he]
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Ioi_subset_Ioi hs)]
  rw [hInt,norm_mul,norm_pow,fixedScale_eq hs,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hs)]
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq
    (by field_simp [(zero_lt_one.trans_le hs).ne'] <;> ring)

theorem sheetSourceOf_limit {k : ℝ} {n : ℕ} {y : ℝ} {hk : 0<k}
    (hn : 0<n) (hy : phase k n y=1)
    (p : ℝ→ℝ→ℂ) (a : ℂ) {C : ℝ} (_hC : 0≤C)
    (hreg : ∀ᶠ x : ℝ in atTop,
      StronglyMeasurable (fun z : ℝ×ℝ => sheetScaledPhase hk n y x z.1 z.2) ∧
      (∀ s v, ‖sheetScaledPhase hk n y x s v‖≤1) ∧ StronglyMeasurable (p x) ∧
      ∀ v≥1, ‖p x v‖≤C)
    (hp : ∀ v≥1, Tendsto (fun x => p x v) atTop (𝓝 a))
    {s : ℝ} (hs : 1≤s) :
    Tendsto (fun x => sheetSourceOf hk n y x (p x) s) atTop (𝓝 (fixedSource (fun _ => a) s)) := by
  unfold sheetSourceOf fixedSource applyKernel
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun v => C/v^4)
  · filter_upwards [hreg] with x hx
    have hsm : StronglyMeasurable (fun v => sheetScaledPhase hk n y x s v) :=
      (hx.1.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    exact (hsm.mul (fixedDensity_meas.mul hx.2.2.1)).aestronglyMeasurable
  · filter_upwards [hreg] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' := (show 1<v from hv).le
    rw [norm_mul,norm_mul,fixedDensity_norm hv']
    exact (mul_le_mul (hx.2.1 s v) (mul_le_mul_of_nonneg_left (hx.2.2.2 v hv') (by positivity))
      (by positivity) zero_le_one).trans_eq (by ring)
  · exact inverse_fourth_integrable zero_lt_one C
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' := (show 1<v from hv).le
    exact (sheetScaledPhase_limit hk hn hy hs hv').mul ((hp v hv').const_mul (fixedDensity v))

end M15.Normalized.ComplexGeometry
