import Manuscript13.EulerianThroatApplications20261216
/-! Ratio-normalized cross-throat mass, comparison and reciprocal scales. -/
open MeasureTheory Set
open scoped NNReal
namespace Manuscript13.EulerianThroatRatio20261217
noncomputable section
open Manuscript13.CrossThroatAGM20261129
open Manuscript13.CrossThroatElliptic20261125
open Manuscript13.EulerianThroatApplications20261216

def ratioMass (c : ℝ≥0) : ℝ := 2*overlap 1 c/Real.pi

theorem ratioMass_agm (c : ℝ≥0) (hc : 0<c) :
    ratioMass c = (c:ℝ)/(NNReal.agm 1 c:ℝ) := by
  rw [ratioMass,overlap_agm 1 c (by norm_num) hc]
  have h : (NNReal.agm 1 c:ℝ) ≠ 0 := by exact_mod_cast (NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc).ne'
  field_simp [Real.pi_ne_zero,h] <;> ring

theorem ratioMass_positive (c : ℝ≥0) (hc : 0<c) : 0<ratioMass c := by
  unfold ratioMass
  exact div_pos (mul_pos (by norm_num) (overlap_positive 1 c (by norm_num) hc)) Real.pi_pos

theorem ratioMass_one : ratioMass 1 = 1 := by
  rw [ratioMass,show overlap 1 (↑(1:ℝ≥0))=Real.pi/2 from overlap_diagonal 1 (by norm_num)]
  field_simp [Real.pi_ne_zero] <;> ring

theorem ratioMass_small_lower (c : ℝ≥0) (hc : 0<c) (h : c≤1) :
    (c:ℝ) ≤ ratioMass c := by
  unfold ratioMass
  apply (le_div_iff₀ Real.pi_pos).2
  linarith [overlap_lower_small 1 c (by norm_num) (by exact_mod_cast hc) (by exact_mod_cast h)]

theorem ratioMass_small_upper (c : ℝ≥0) (hc : 0<c) (h : c≤1) :
    ratioMass c ≤ 1 := by
  unfold ratioMass
  apply (div_le_iff₀ Real.pi_pos).2
  linarith [overlap_upper_small 1 c (by norm_num) (by exact_mod_cast hc) (by exact_mod_cast h)]

theorem ratioMass_large_lower (c : ℝ≥0) (h : 1≤c) : 1≤ratioMass c := by
  unfold ratioMass
  apply (le_div_iff₀ Real.pi_pos).2
  linarith [overlap_lower_large 1 c (by norm_num) (by exact_mod_cast h)]

theorem ratioMass_large_upper (c : ℝ≥0) (h : 1≤c) : ratioMass c≤(c:ℝ) := by
  unfold ratioMass
  apply (div_le_iff₀ Real.pi_pos).2
  linarith [overlap_upper_large 1 c (by norm_num) (by exact_mod_cast h)]

theorem ratioMass_reciprocal_agm (c : ℝ≥0) (hc : 0<c) :
    NNReal.agm 1 c⁻¹ = c⁻¹ * NNReal.agm 1 c := by
  have h := NNReal.agm_mul_distrib (k := c⁻¹) (x := c) (y := 1)
  rw [inv_mul_cancel₀ hc.ne',mul_one,show NNReal.agm c 1 = NNReal.agm 1 c from NNReal.agm_comm] at h
  exact h

theorem ratioMass_reciprocal (c : ℝ≥0) (hc : 0<c) :
    ratioMass c = (c:ℝ)*ratioMass c⁻¹ := by
  rw [ratioMass_agm c hc,ratioMass_agm _ (inv_pos.mpr hc),ratioMass_reciprocal_agm c hc]
  push_cast
  have h : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hm : (NNReal.agm 1 c:ℝ) ≠ 0 := by exact_mod_cast (NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc).ne'
  field_simp [h,hm]

theorem ratioMass_am_lower (c : ℝ≥0) (hc : 0<c) :
    2*(c:ℝ)/(1+(c:ℝ)) ≤ ratioMass c := by
  rw [ratioMass_agm c hc]
  have h := NNReal.agm_le_agmSequences_snd (x := 1) (y := c) 0
  rw [NNReal.agmSequences_zero] at h
  have hr : (NNReal.agm 1 c:ℝ) ≤ (1+(c:ℝ))/2 := by exact_mod_cast h
  have hp : 0<(NNReal.agm 1 c:ℝ) := by exact_mod_cast NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc
  apply (div_le_div_iff₀ (by positivity) hp).2
  nlinarith [mul_nonneg (show 0≤(c:ℝ) by positivity) (sub_nonneg.mpr hr)]

theorem ratioMass_gm_upper (c : ℝ≥0) (hc : 0<c) : ratioMass c ≤ Real.sqrt (c:ℝ) := by
  rw [ratioMass_agm c hc]
  have h := NNReal.agmSequences_fst_le_agm (x := 1) (y := c) 0
  rw [NNReal.agmSequences_zero,one_mul] at h
  change NNReal.sqrt c ≤ NNReal.agm 1 c at h
  have hr : Real.sqrt (c:ℝ) ≤ (NNReal.agm 1 c:ℝ) := by
    change ((NNReal.sqrt c : ℝ≥0) : ℝ) ≤ ((NNReal.agm 1 c : ℝ≥0) : ℝ)
    exact_mod_cast h
  have hp : 0<(NNReal.agm 1 c:ℝ) := by exact_mod_cast NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc
  apply (div_le_iff₀ hp).2
  nlinarith [Real.sq_sqrt (show 0≤(c:ℝ) by positivity),mul_nonneg (Real.sqrt_nonneg (c:ℝ)) (sub_nonneg.mpr hr)]

def symmetricMass (c : ℝ≥0) : ℝ := ratioMass c/Real.sqrt (c:ℝ)

theorem symmetricMass_pos (c : ℝ≥0) (hc : 0<c) : 0<symmetricMass c :=
  div_pos (ratioMass_positive c hc) (Real.sqrt_pos.2 (by exact_mod_cast hc))

theorem symmetricMass_upper (c : ℝ≥0) (hc : 0<c) : symmetricMass c≤1 := by
  unfold symmetricMass
  exact (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hc))).2 (by simpa using ratioMass_gm_upper c hc)

theorem symmetricMass_one : symmetricMass 1=1 := by simp [symmetricMass,ratioMass_one]

theorem symmetricMass_lower (c : ℝ≥0) (hc : 0<c) :
    2*Real.sqrt (c:ℝ)/(1+(c:ℝ)) ≤ symmetricMass c := by
  unfold symmetricMass
  have hs : 0<Real.sqrt (c:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hc)
  apply (le_div_iff₀ hs).2
  have he : 2*Real.sqrt (c:ℝ)/(1+(c:ℝ))*Real.sqrt (c:ℝ) = 2*(c:ℝ)/(1+(c:ℝ)) := by
    field_simp [show 1+(c:ℝ) ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (show 0≤(c:ℝ) by positivity)]
  rw [he]
  exact ratioMass_am_lower c hc

theorem ratioMass_actual (a : ℝ) (c : ℝ≥0) (ha : 0<a) (hc : 0<c) :
    overlap a c = Real.pi/2*ratioMass c := by
  rw [ratioMass,overlap_scale_independent a 1 c ha (by norm_num) (by exact_mod_cast hc)]
  field_simp [Real.pi_ne_zero] <;> ring

theorem overlap_reciprocal (a : ℝ) (c : ℝ≥0) (ha : 0<a) (hc : 0<c) :
    overlap a c = (c:ℝ)*overlap a (↑c⁻¹) := by
  rw [ratioMass_actual a c ha hc,ratioMass_actual a c⁻¹ ha (inv_pos.mpr hc),ratioMass_reciprocal c hc]
  ring

theorem overlap_am_lower (a : ℝ) (c : ℝ≥0) (ha : 0<a) (hc : 0<c) :
    Real.pi*(c:ℝ)/(1+(c:ℝ)) ≤ overlap a c := by
  rw [ratioMass_actual a c ha hc]
  have h := mul_le_mul_of_nonneg_left (ratioMass_am_lower c hc) (show 0≤Real.pi/2 by positivity)
  convert h using 1 <;> ring

theorem overlap_gm_upper (a : ℝ) (c : ℝ≥0) (ha : 0<a) (hc : 0<c) :
    overlap a c ≤ Real.pi*Real.sqrt (c:ℝ)/2 := by
  rw [ratioMass_actual a c ha hc]
  have h := mul_le_mul_of_nonneg_left (ratioMass_gm_upper c hc) (show 0≤Real.pi/2 by positivity)
  convert h using 1 <;> ring

theorem mass_deficit_nonneg (c : ℝ≥0) (hc : 0<c) : 0≤1-symmetricMass c :=
  sub_nonneg.mpr (symmetricMass_upper c hc)

theorem mass_deficit_bound (c : ℝ≥0) (hc : 0<c) :
    1-symmetricMass c ≤ (Real.sqrt (c:ℝ)-1)^2/(1+(c:ℝ)) := by
  have h := symmetricMass_lower c hc
  have he : (Real.sqrt (c:ℝ)-1)^2/(1+(c:ℝ)) = 1-2*Real.sqrt (c:ℝ)/(1+(c:ℝ)) := by
    field_simp [show 1+(c:ℝ) ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (show 0≤(c:ℝ) by positivity)]
  rw [he]
  linarith

theorem ratioMass_bracket (c : ℝ≥0) (hc : 0<c) :
    2*(c:ℝ)/(1+(c:ℝ)) ≤ ratioMass c ∧ ratioMass c≤Real.sqrt (c:ℝ) :=
  ⟨ratioMass_am_lower c hc,ratioMass_gm_upper c hc⟩

theorem actual_mass_bracket (a : ℝ) (c : ℝ≥0) (ha : 0<a) (hc : 0<c) :
    Real.pi*(c:ℝ)/(1+(c:ℝ)) ≤ overlap a c ∧ overlap a c≤Real.pi*Real.sqrt (c:ℝ)/2 :=
  ⟨overlap_am_lower a c ha hc,overlap_gm_upper a c ha hc⟩

end
end Manuscript13.EulerianThroatRatio20261217
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_agm
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_positive
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_one
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_small_lower
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_small_upper
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_large_lower
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_large_upper
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_reciprocal_agm
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_reciprocal
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_am_lower
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_gm_upper
#print axioms Manuscript13.EulerianThroatRatio20261217.symmetricMass
#print axioms Manuscript13.EulerianThroatRatio20261217.symmetricMass_pos
#print axioms Manuscript13.EulerianThroatRatio20261217.symmetricMass_upper
#print axioms Manuscript13.EulerianThroatRatio20261217.symmetricMass_one
#print axioms Manuscript13.EulerianThroatRatio20261217.symmetricMass_lower
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_actual
#print axioms Manuscript13.EulerianThroatRatio20261217.overlap_reciprocal
#print axioms Manuscript13.EulerianThroatRatio20261217.overlap_am_lower
#print axioms Manuscript13.EulerianThroatRatio20261217.overlap_gm_upper
#print axioms Manuscript13.EulerianThroatRatio20261217.mass_deficit_nonneg
#print axioms Manuscript13.EulerianThroatRatio20261217.mass_deficit_bound
#print axioms Manuscript13.EulerianThroatRatio20261217.ratioMass_bracket
#print axioms Manuscript13.EulerianThroatRatio20261217.actual_mass_bracket
