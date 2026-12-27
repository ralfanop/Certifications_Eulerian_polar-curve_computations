import M15V641Chapter19AnalyticBatch2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-! The exact closed-interval endpoint convention for the annular volume.
The earlier Ioc kernels are unchanged for positive arguments (and a.e.);
the endpoint zero is restored for pointwise geometric identities. -/
open Complex Set Filter MeasureTheory
namespace M15V641.Chapter19.RadialGeometry
noncomputable section
open M15V641.Chapter19.Analysis
set_option maxHeartbeats 500000

def closedVolume (b : ℝ) (u : ℝ) : ℂ :=
  (Icc (0:ℝ) 1).indicator (fun x => ∫ v in Icc x 1, weightedLens b v) u

theorem closedVolume_positive (b : ℝ) (u : ℝ) (hu : 0 < u) :
    closedVolume b u = radialVolume b u := by
  by_cases h : u ≤ 1
  · simp [closedVolume,radialVolume,volumeKernel,indicator_of_mem (show u ∈ Icc (0:ℝ) 1 from ⟨hu.le,h⟩),
      indicator_of_mem (show u ∈ Ioc (0:ℝ) 1 from ⟨hu,h⟩)]
  · have h₁ : u ∉ Icc (0:ℝ) 1 := fun h' => h h'.2
    have h₂ : u ∉ Ioc (0:ℝ) 1 := fun h' => h h'.2
    simp [closedVolume,radialVolume,volumeKernel,indicator_of_not_mem h₁,indicator_of_not_mem h₂]

theorem closedVolume_outside (b : ℝ) (u : ℝ) (hu : 1 < u) : closedVolume b u = 0 := by
  exact indicator_of_not_mem (fun h => (not_le_of_gt hu) h.2) _

theorem closed_adjacent_geometry (b : ℝ) (hb : 0 ≤ b) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    closedVolume b u + closedVolume (b+1) u =
      ∫ v in u..1, (v:ℂ)^(b:ℂ)*(1-(v:ℂ)) := by
  unfold closedVolume
  simp only [indicator_of_mem (show u ∈ Icc (0:ℝ) 1 from ⟨hu,hu'⟩)]
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hu']
  have hsub : Ioc u 1 ⊆ Ioc 0 1 := fun v hv => ⟨lt_of_le_of_lt hu hv.1,hv.2⟩
  have hi := (weightedLens_integrable b hb).mono_set hsub
  have hj := (weightedLens_integrable (b+1) (by linarith)).mono_set hsub
  rw [← integral_add hi hj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  have hv0 : 0 < v := lt_of_le_of_lt hu hv.1
  have hv1 : (1:ℂ)+(v:ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]; linarith
  unfold weightedLens lens
  simp only [indicator_of_mem (show v ∈ Ioc (0:ℝ) 1 from ⟨hv0,hv.2⟩),ofReal_add,ofReal_one,
    cpow_add _ _ (ofReal_ne_zero.2 hv0.ne'),cpow_one]
  field_simp
  ring

theorem closed_adjacent_explicit (b : ℝ) (hb : 0 ≤ b) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    closedVolume b u + closedVolume (b+1) u =
      1/(((b:ℂ)+1)*((b:ℂ)+2)) - (u:ℂ)^((b:ℂ)+1)/((b:ℂ)+1)
      + (u:ℂ)^((b:ℂ)+2)/((b:ℂ)+2) := by
  rw [closed_adjacent_geometry b hb u hu hu']
  have h1 : (b:ℂ) + 1 ≠ 0 := by
    rw [← ofReal_one,← ofReal_add,ofReal_ne_zero]; linarith
  have h2 : (b:ℂ) + 2 ≠ 0 := by
    rw [← ofReal_ofNat,← ofReal_add,ofReal_ne_zero]; linarith
  have ha : IntervalIntegrable (fun v : ℝ => (v:ℂ)^(b:ℂ)) volume u 1 :=
    intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  have hb' : IntervalIntegrable (fun v : ℝ => (v:ℂ)^((b:ℂ)+1)) volume u 1 :=
    intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  have he : (∫ v in u..1, (v:ℂ)^(b:ℂ)*(1-(v:ℂ))) =
      ∫ v in u..1, (v:ℂ)^(b:ℂ) - (v:ℂ)^((b:ℂ)+1) := by
    rw [intervalIntegral.integral_of_le hu',intervalIntegral.integral_of_le hu']
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    have hn : (v:ℂ) ≠ 0 := ofReal_ne_zero.2 (lt_of_le_of_lt hu hv.1).ne'
    change (v:ℂ)^(b:ℂ)*(1-(v:ℂ)) = (v:ℂ)^(b:ℂ) - (v:ℂ)^((b:ℂ)+1)
    rw [cpow_add _ _ hn, cpow_one]
    ring
  rw [he, intervalIntegral.integral_sub ha hb',
    integral_cpow (Or.inl (by simp; linarith)),
    integral_cpow (Or.inl (by simp; linarith))]
  simp only [ofReal_one,one_cpow]
  rw [show (b:ℂ)+1+1=(b:ℂ)+2 by ring]
  field_simp [h1,h2]
  ring

theorem closed_adjacent_quadratic (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    closedVolume 0 u + closedVolume 1 u = (1-(u:ℂ))^2/2 := by
  have h := closed_adjacent_explicit 0 (by norm_num) u hu hu'
  norm_num [cpow_one, cpow_natCast] at h
  rw [h]
  ring

theorem primitive_deriv (v : ℝ) (hv : 0 ≤ v) :
    HasDerivAt (fun x : ℝ => 2*Real.log (1+x)-x) ((1-v)/(1+v)) v := by
  have h0 : 1+v ≠ 0 := by linarith
  have h := ((((hasDerivAt_id v).const_add 1).log h0).const_mul 2).sub (hasDerivAt_id v)
  convert h using 1
  simp [id]
  field_simp
  ring

theorem closed_volume_formula (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    closedVolume 0 u = ((u-1+2*Real.log (2/(1+u)):ℝ):ℂ) := by
  let F : ℝ → ℂ := fun v => ((2*Real.log (1+v)-v:ℝ):ℂ)
  let f : ℝ → ℂ := fun v => (((1-v)/(1+v):ℝ):ℂ)
  have hc : ContinuousOn f (Icc u 1) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    apply (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
    intro v hv; change 1+v ≠ 0; linarith [hv.1]
  have hd : ∀ v ∈ uIcc u 1, HasDerivAt F (f v) v := by
    intro v hv
    rw [uIcc_of_le hu'] at hv
    exact (primitive_deriv v (hu.trans hv.1)).ofReal_comp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hu')
  have hEq : closedVolume 0 u = ∫ v in u..1, f v := by
    unfold closedVolume
    rw [indicator_of_mem (show u ∈ Icc (0:ℝ) 1 from ⟨hu,hu'⟩),
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hu']
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    unfold weightedLens lens f
    simp only [ofReal_zero,cpow_zero,one_mul,
      indicator_of_mem (show v ∈ Ioc (0:ℝ) 1 from ⟨lt_of_le_of_lt hu hv.1,hv.2⟩)]
    push_cast
    rfl
  rw [hEq,h]
  unfold F
  rw [← ofReal_sub,Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by linarith : 1+u ≠ 0)]
  congr 1
  norm_num
  ring

theorem closed_volume_total : closedVolume 0 0 = ((Real.log 4-1:ℝ):ℂ) := by
  rw [closed_volume_formula 0 le_rfl zero_le_one]
  congr 1
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  ring

end
end M15V641.Chapter19.RadialGeometry

#print axioms M15V641.Chapter19.RadialGeometry.closedVolume
#print axioms M15V641.Chapter19.RadialGeometry.closedVolume_positive
#print axioms M15V641.Chapter19.RadialGeometry.closedVolume_outside
#print axioms M15V641.Chapter19.RadialGeometry.closed_adjacent_geometry
#print axioms M15V641.Chapter19.RadialGeometry.closed_adjacent_explicit
#print axioms M15V641.Chapter19.RadialGeometry.closed_adjacent_quadratic
#print axioms M15V641.Chapter19.RadialGeometry.primitive_deriv
#print axioms M15V641.Chapter19.RadialGeometry.closed_volume_formula
#print axioms M15V641.Chapter19.RadialGeometry.closed_volume_total
