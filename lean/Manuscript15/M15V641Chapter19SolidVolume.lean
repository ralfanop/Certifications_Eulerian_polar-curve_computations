import M15V641Chapter19RadialGeometry
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Chapter 19: Lebesgue volume of the actual three-dimensional lens,
represented by the product of the Euclidean complex plane and the axial real
coordinate. Fubini and the polar Jacobian identify the annular kernel. -/
open Complex Set MeasureTheory
open scoped Topology Interval
namespace M15V641.Chapter19.SolidVolume
noncomputable section
set_option maxHeartbeats 600000

def h (v : ℝ) : ℝ := (1-v)/(1+v)
def height (a r : ℝ) : ℝ := a * h ((r/a)^2)
def annulus (a u : ℝ) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ∈ Icc (a*Real.sqrt u) a ∧ |p.2| ≤ height a ‖p.1‖ / 2}

theorem height_continuous (a : ℝ) : Continuous (height a) := by
  unfold height h
  apply continuous_const.mul
  exact (by fun_prop : Continuous (fun r : ℝ => 1-(r/a)^2)).div
    (by fun_prop) (fun r => by positivity)

theorem height_le (a r : ℝ) (ha : 0 ≤ a) : height a r ≤ a := by
  unfold height h
  have hn : 0 ≤ (r/a)^2 := sq_nonneg _
  have hr : (1-(r/a)^2)/(1+(r/a)^2) ≤ 1 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  exact mul_le_of_le_one_right ha hr

theorem height_nonneg (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hr' : r ≤ a) :
    0 ≤ height a r := by
  have hr0 := div_nonneg hr ha.le
  have hr1 : r/a ≤ 1 := (div_le_iff₀ ha).2 (by simpa using hr')
  have hn : 0 ≤ 1-(r/a)^2 := by nlinarith
  unfold height h
  positivity

theorem annulus_measurable (a u : ℝ) : MeasurableSet (annulus a u) := by
  exact (measurableSet_le measurable_const measurable_fst.norm).inter
    (measurableSet_le measurable_fst.norm measurable_const) |>.inter
      (measurableSet_le (_root_.continuous_abs.comp continuous_snd).measurable
        (((height_continuous a).measurable.comp measurable_fst.norm).div_const 2))

theorem annulus_finite (a u : ℝ) (ha : 0 ≤ a) : volume (annulus a u) < ⊤ := by
  let B : Set (ℂ × ℝ) := Metric.closedBall 0 a ×ˢ Icc (-a/2) (a/2)
  have hBc : IsCompact B := (isCompact_closedBall (0:ℂ) a).prod isCompact_Icc
  have hsub : annulus a u ⊆ B := by
    intro p hp
    change ‖p.1‖ ∈ Icc (a*Real.sqrt u) a ∧ |p.2| ≤ height a ‖p.1‖/2 at hp
    have hh := height_le a ‖p.1‖ ha
    refine ⟨?_,?_⟩
    · simpa [Metric.mem_closedBall,dist_zero_right] using hp.1.2
    · obtain ⟨h1,h2⟩ := abs_le.mp (hp.2.trans (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)))
      exact ⟨by linarith,h2⟩
  exact (measure_mono hsub).trans_lt hBc.measure_lt_top

def radialSection (a u r : ℝ) : ℝ :=
  (Icc (a*Real.sqrt u) a).indicator (height a) r

theorem annulus_slice (a u : ℝ) (ha : 0 < a) (p : ℂ) :
    (∫ t : ℝ, (annulus a u).indicator (fun _ => (1:ℝ)) (p,t)) =
      radialSection a u ‖p‖ := by
  by_cases hp : ‖p‖ ∈ Icc (a*Real.sqrt u) a
  · have hh := height_nonneg a ‖p‖ ha (norm_nonneg _) hp.2
    have he : (fun t : ℝ => (annulus a u).indicator (fun _ => (1:ℝ)) (p,t)) =
        (Icc (-(height a ‖p‖/2)) (height a ‖p‖/2)).indicator (fun _ => (1:ℝ)) := by
      funext t
      by_cases ht : |t| ≤ height a ‖p‖/2
      · rw [indicator_of_mem (show (p,t) ∈ annulus a u from ⟨hp,ht⟩),
          indicator_of_mem (show t ∈ Icc (-(height a ‖p‖/2)) (height a ‖p‖/2) from abs_le.mp ht)]
      · rw [indicator_of_not_mem (show (p,t) ∉ annulus a u from fun hh' => ht hh'.2),
          indicator_of_not_mem (show t ∉ Icc (-(height a ‖p‖/2)) (height a ‖p‖/2) from fun h' => ht (abs_le.mpr h'))]
    rw [he,integral_indicator measurableSet_Icc,integral_const,radialSection,indicator_of_mem hp]
    simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (show 0 ≤ height a ‖p‖/2 - -(height a ‖p‖/2) by linarith)]
    linarith [hh]
  · have he : (fun t : ℝ => (annulus a u).indicator (fun _ => (1:ℝ)) (p,t)) = fun _ => 0 := by
      funext t
      exact indicator_of_not_mem (show (p,t) ∉ annulus a u from fun hh => hp hh.1) _
    rw [he,radialSection,indicator_of_not_mem hp,integral_zero]

theorem volume_Fubini (a u : ℝ) (ha : 0 < a) :
    volume.real (annulus a u) = ∫ z : ℂ, radialSection a u ‖z‖ := by
  have hI : Integrable ((annulus a u).indicator (fun _ => (1:ℝ))) := by
    rw [integrable_indicator_iff (annulus_measurable a u)]
    exact integrableOn_const.2 (Or.inr (annulus_finite a u ha.le))
  calc
    _ = ∫ p : ℂ × ℝ, (annulus a u).indicator (fun _ => (1:ℝ)) p := by
      rw [integral_indicator (annulus_measurable a u),integral_const]
      simp
    _ = ∫ z : ℂ, ∫ t : ℝ, (annulus a u).indicator (fun _ => (1:ℝ)) (z,t) :=
      integral_prod _ hI
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (annulus_slice a u ha))

theorem volume_polar (a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    volume.real (annulus a u) =
      2*Real.pi * (∫ r in (a*Real.sqrt u)..a, r * height a r) := by
  have hR : 0 ≤ a*Real.sqrt u := by positivity
  have hRa : a*Real.sqrt u ≤ a := mul_le_of_le_one_right ha.le (Real.sqrt_le_one.mpr hu')
  rw [volume_Fubini a u ha,← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • radialSection a u ‖Complex.polarCoord.symm p‖) = _
  have he : (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • radialSection a u ‖Complex.polarCoord.symm p‖) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 * radialSection a u p.1) * (1:ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    change p.1 • radialSection a u ‖Complex.polarCoord.symm p‖ = p.1*radialSection a u p.1*1
    rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1,smul_eq_mul,mul_one]
  rw [he]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (fun r => r*radialSection a u r) p.1 * (fun _ : ℝ => (1:ℝ)) p.2 ∂(volume:Measure ℝ).prod volume) = _
  rw [setIntegral_prod_mul (fun r : ℝ => r*radialSection a u r) (fun _ : ℝ => (1:ℝ)) (Ioi 0) (Ioo (-Real.pi) Real.pi)]
  have hangle : (∫ _ : ℝ in Ioo (-Real.pi) Real.pi, (1:ℝ)) = 2*Real.pi := by
    simp only [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [hangle,mul_comm _ (2*Real.pi)]
  congr 1
  have hr : (fun r : ℝ => r * radialSection a u r) =
      (Icc (a*Real.sqrt u) a).indicator (fun r => r * height a r) := by
    funext r
    by_cases hr : r ∈ Icc (a*Real.sqrt u) a <;> simp [radialSection,hr]
  rw [hr,setIntegral_indicator measurableSet_Icc]
  have hset : (Ioi (0:ℝ) ∩ Icc (a*Real.sqrt u) a : Set ℝ) =ᵐ[volume] Icc (a*Real.sqrt u) a := by
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with r hr
    change (0 < r ∧ a*Real.sqrt u ≤ r ∧ r ≤ a) = (a*Real.sqrt u ≤ r ∧ r ≤ a)
    apply propext
    exact ⟨fun h => h.2,fun h => ⟨lt_of_le_of_ne (hR.trans h.1) (Ne.symm hr),h⟩⟩
  rw [setIntegral_congr_set hset,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hRa]

theorem normalized_radial_integral (a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (2*Real.pi * ∫ r in (a*Real.sqrt u)..a, r * height a r) =
      Real.pi*a^3 * ∫ v in u..1, h v := by
  let f : ℝ → ℝ := fun r => (r/a)^2
  have hder (r : ℝ) : HasDerivAt f (2*r/a^2) r := by
    have hh := ((hasDerivAt_id r).div_const a).pow 2
    have he : (2:ℝ)*(r/a)*(1/a) = 2*r/a^2 := by ring
    simpa only [f,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,he] using hh
  have hcont : ContinuousOn h (f '' uIcc (a*Real.sqrt u) a) := by
    unfold h
    apply (show ContinuousOn (fun x : ℝ => 1-x) _ by fun_prop).div (by fun_prop)
    rintro x ⟨r,hr,rfl⟩
    dsimp [f]
    positivity
  have hI := intervalIntegral.integral_comp_mul_deriv' (f := f)
    (f' := fun r => 2*r/a^2) (g := h) (a := a*Real.sqrt u) (b := a)
    (fun r _ => hder r) (by fun_prop) hcont
  have hfa : f a = 1 := by simp [f,ha.ne']
  have hfδ : f (a*Real.sqrt u) = u := by
    unfold f; rw [mul_div_cancel_left₀ _ ha.ne',Real.sq_sqrt hu]
  rw [hfa,hfδ] at hI
  rw [← hI,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  simp only [Function.comp_apply,f,height]
  field_simp
  ring

theorem normalized_volume (a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    volume.real (annulus a u) / (Real.pi*a^3) = ∫ v in u..1, h v := by
  rw [volume_polar a u ha hu hu',normalized_radial_integral a u ha hu hu']
  field_simp

/-- The normalized three-dimensional Lebesgue volume is the already
certified actual closed radial integral, including u=0. -/
theorem volume_eq_closedVolume (a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((volume.real (annulus a u)/(Real.pi*a^3):ℝ):ℂ) =
      M15V641.Chapter19.RadialGeometry.closedVolume 0 u := by
  rw [normalized_volume a u ha hu hu']
  unfold M15V641.Chapter19.RadialGeometry.closedVolume
  rw [indicator_of_mem (show u ∈ Icc (0:ℝ) 1 from ⟨hu,hu'⟩),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hu']
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  have hv0 : 0 < v := hu.trans_lt hv.1
  have hm : v ∈ Ioc (0:ℝ) 1 := ⟨hv0,hv.2⟩
  simp only [M15V641.Chapter19.Analysis.weightedLens,cpow_zero,one_mul,
    M15V641.Chapter19.Analysis.lens,indicator_of_mem hm,h]
  push_cast
  simp

theorem volume_formula (a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    volume.real (annulus a u)/(Real.pi*a^3) = u-1+2*Real.log (2/(1+u)) := by
  have he := volume_eq_closedVolume a u ha hu hu'
  rw [M15V641.Chapter19.RadialGeometry.closed_volume_formula u hu hu'] at he
  exact ofReal_injective he

theorem annulus_outside (a u : ℝ) (ha : 0 < a) (hu : 1 < u) : annulus a u = ∅ := by
  have hs : 1 < Real.sqrt u := by simpa using (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hu)
  apply eq_empty_iff_forall_not_mem.2
  intro p hp
  have hlt : a < a*Real.sqrt u := by simpa using mul_lt_mul_of_pos_left hs ha
  exact (not_le_of_gt hlt) (hp.1.1.trans hp.1.2)

theorem volume_outside (a u : ℝ) (ha : 0 < a) (hu : 1 < u) :
    volume.real (annulus a u)/(Real.pi*a^3) = 0 := by
  simp [annulus_outside a u ha hu]

/-- Exact geometric kernel, including the rim and the outside region. -/
theorem volume_piecewise (a u : ℝ) (ha : 0 < a) (hu : 0 ≤ u) :
    volume.real (annulus a u)/(Real.pi*a^3) =
      if u ≤ 1 then u-1+2*Real.log (2/(1+u)) else 0 := by
  split_ifs with hh
  · exact volume_formula a u ha hu hh
  · exact volume_outside a u ha (lt_of_not_ge hh)

theorem volume_eq_radial (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    ((volume.real (annulus a u)/(Real.pi*a^3):ℝ):ℂ) =
      M15V641.Chapter19.Analysis.radialVolume 0 u := by
  rw [← M15V641.Chapter19.RadialGeometry.closedVolume_positive 0 u hu]
  by_cases hh : u ≤ 1
  · exact volume_eq_closedVolume a u ha hu.le hh
  · rw [volume_outside a u ha (lt_of_not_ge hh),
      M15V641.Chapter19.RadialGeometry.closedVolume_outside 0 u (lt_of_not_ge hh),ofReal_zero]

end
end M15V641.Chapter19.SolidVolume

#print axioms M15V641.Chapter19.SolidVolume.h
#print axioms M15V641.Chapter19.SolidVolume.height
#print axioms M15V641.Chapter19.SolidVolume.annulus
#print axioms M15V641.Chapter19.SolidVolume.height_continuous
#print axioms M15V641.Chapter19.SolidVolume.height_le
#print axioms M15V641.Chapter19.SolidVolume.height_nonneg
#print axioms M15V641.Chapter19.SolidVolume.annulus_measurable
#print axioms M15V641.Chapter19.SolidVolume.annulus_finite
#print axioms M15V641.Chapter19.SolidVolume.radialSection
#print axioms M15V641.Chapter19.SolidVolume.annulus_slice
#print axioms M15V641.Chapter19.SolidVolume.volume_Fubini
#print axioms M15V641.Chapter19.SolidVolume.volume_polar
#print axioms M15V641.Chapter19.SolidVolume.normalized_radial_integral
#print axioms M15V641.Chapter19.SolidVolume.normalized_volume
#print axioms M15V641.Chapter19.SolidVolume.volume_eq_closedVolume
#print axioms M15V641.Chapter19.SolidVolume.volume_formula
#print axioms M15V641.Chapter19.SolidVolume.annulus_outside
#print axioms M15V641.Chapter19.SolidVolume.volume_outside
#print axioms M15V641.Chapter19.SolidVolume.volume_piecewise
#print axioms M15V641.Chapter19.SolidVolume.volume_eq_radial
