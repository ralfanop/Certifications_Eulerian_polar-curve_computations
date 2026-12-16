import Manuscript13.CrossThroatAGM20261129
import Manuscript13.CrossThroatElliptic20261125

/-! The concrete normalized cross-throat overlap, with the already
certified AGM period. No new proof of Gauss's classical identity.
The M12 binary-quartic identification remains a separate input. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace Manuscript13.EulerianThroatApplications20261216
noncomputable section
open Manuscript13.CrossThroatAGM20261129
open Manuscript13.CrossThroatElliptic20261125

def overlap (a c : ℝ) : ℝ := (1/a)*(∫ u in Ioi (0:ℝ), weight a c u)

theorem overlap_period (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    overlap a c = c*period 1 c := by
  unfold overlap
  rw [overlap_scale a c ha hc]
  unfold period
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  rw [scaledWeight_formula c x hc]
  unfold periodIntegrand
  ring_nf

theorem overlap_scale_independent (a d c : ℝ) (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) :
    overlap a c = overlap d c := by
  rw [overlap_period a c ha hc,overlap_period d c hd hc]

theorem overlap_agm (a : ℝ) (c : ℝ≥0) (ha : 0 < a) (hc : 0 < c) :
    overlap a c = (c : ℝ)*Real.pi/(2*(NNReal.agm 1 c : ℝ)) := by
  rw [overlap_period a c ha (by exact_mod_cast hc)]
  rw [show period 1 (c : ℝ) = Real.pi/(2*(NNReal.agm 1 c : ℝ)) from
    period_agm_exact (1:ℝ≥0) c (by norm_num) hc]
  ring

theorem overlap_diagonal (a : ℝ) (ha : 0 < a) : overlap a 1 = Real.pi/2 := by
  rw [overlap_period a 1 ha (by norm_num),period_diagonal 1 (by norm_num)]
  ring

theorem overlap_positive (a : ℝ) (c : ℝ≥0) (ha : 0 < a) (hc : 0 < c) :
    0 < overlap a c := by
  rw [overlap_agm a c ha hc]
  have h : 0 < (NNReal.agm 1 c : ℝ) := by exact_mod_cast NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  positivity

theorem overlap_lower_small (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1) :
    c*Real.pi/2 ≤ overlap a c := by
  rw [overlap_period a c ha hc]
  have h := period_antitone 1 c 1 1 (by norm_num) hc le_rfl hc1
  rw [period_diagonal 1 (by norm_num)] at h
  calc
    c*Real.pi/2 = c*(Real.pi/(2*1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hc.le

theorem overlap_upper_small (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1) :
    overlap a c ≤ Real.pi/2 := by
  rw [overlap_period a c ha hc]
  have h := period_antitone c c 1 c hc hc hc1 le_rfl
  rw [period_diagonal c hc] at h
  calc
    _ ≤ c*(Real.pi/(2*c)) := mul_le_mul_of_nonneg_left h hc.le
    _ = _ := by field_simp [hc.ne'] <;> ring

theorem overlap_lower_large (a c : ℝ) (ha : 0 < a) (hc : 1 ≤ c) :
    Real.pi/2 ≤ overlap a c := by
  have hp : 0 < c := lt_of_lt_of_le (by norm_num) hc
  rw [overlap_period a c ha hp]
  have h := period_antitone 1 c c c (by norm_num) hp hc le_rfl
  rw [period_diagonal c hp] at h
  calc
    Real.pi/2 = c*(Real.pi/(2*c)) := by field_simp [hp.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

theorem overlap_upper_large (a c : ℝ) (ha : 0 < a) (hc : 1 ≤ c) :
    overlap a c ≤ c*Real.pi/2 := by
  have hp : 0 < c := lt_of_lt_of_le (by norm_num) hc
  rw [overlap_period a c ha hp]
  have h := period_antitone 1 1 1 c (by norm_num) (by norm_num) le_rfl hc
  rw [period_diagonal 1 (by norm_num)] at h
  calc
    _ ≤ c*(Real.pi/(2*1)) := mul_le_mul_of_nonneg_left h hp.le
    _ = _ := by ring

theorem normalized_throat_agm (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hb1 : b < 1) :
    overlap a (complementary b) =
      complementary b*Real.pi/(2*(NNReal.agm 1 ⟨complementary b,(complementary_pos b hb hb1).le⟩ : ℝ)) := by
  exact overlap_agm a ⟨complementary b,(complementary_pos b hb hb1).le⟩ ha
    (by exact_mod_cast complementary_pos b hb hb1)

theorem complementary_le_one (b : ℝ) : complementary b ≤ 1 := by
  unfold complementary
  calc
    Real.sqrt (1-b^2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
    _ = 1 := Real.sqrt_one

theorem throat_upper (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hb1 : b < 1) :
    overlap a (complementary b) ≤ Real.pi/2 :=
  overlap_upper_small a _ ha (complementary_pos b hb hb1) (complementary_le_one b)

theorem throat_lower (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hb1 : b < 1) :
    complementary b*Real.pi/2 ≤ overlap a (complementary b) :=
  overlap_lower_small a _ ha (complementary_pos b hb hb1) (complementary_le_one b)

theorem throat_elliptic_agm (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    ellipticK b = Real.pi/(2*(NNReal.agm 1 ⟨complementary b,(complementary_pos b hb hb1).le⟩ : ℝ)) := by
  have h := normalized_throat_agm 1 b (by norm_num) hb hb1
  have he : overlap 1 (complementary b) = complementary b*ellipticK b :=
    actual_throat_period 1 b (by norm_num) hb hb1
  rw [he,mul_div_assoc] at h
  exact mul_left_cancel₀ (complementary_pos b hb hb1).ne' h

theorem throat_zero_modulus (a : ℝ) (ha : 0 < a) :
    overlap a (complementary 0) = Real.pi/2 := by
  have h : complementary 0 = 1 := by norm_num [complementary]
  rw [h,overlap_diagonal a ha]

theorem elliptic_lower (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    Real.pi/2 ≤ ellipticK b := by
  have h := throat_lower 1 b (by norm_num) hb hb1
  have he : overlap 1 (complementary b) = complementary b*ellipticK b :=
    actual_throat_period 1 b (by norm_num) hb hb1
  rw [he,mul_div_assoc] at h
  exact le_of_mul_le_mul_left h (complementary_pos b hb hb1)

theorem elliptic_upper (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    ellipticK b ≤ Real.pi/(2*complementary b) := by
  have h := throat_upper 1 b (by norm_num) hb hb1
  have he : overlap 1 (complementary b) = complementary b*ellipticK b :=
    actual_throat_period 1 b (by norm_num) hb hb1
  rw [he] at h
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (complementary_pos b hb hb1))).2
  nlinarith

theorem throat_integral_mass (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    (∫ u in Ioi (0:ℝ), weight a c u) = a*c*period 1 c := by
  have h := overlap_period a c ha hc
  unfold overlap at h
  field_simp [ha.ne'] at h
  linarith

theorem throat_quartic_agm_compatibility (b Z : ℝ) (hb : 0 ≤ b) (hb1 : b < 1)
    (hZ : ellipticK b = Real.sqrt (2*Real.pi/5)*Z) :
    Real.sqrt (2*Real.pi/5)*Z =
      Real.pi/(2*(NNReal.agm 1 ⟨complementary b,(complementary_pos b hb hb1).le⟩ : ℝ)) := by
  rw [← hZ,throat_elliptic_agm b hb hb1]

end
end Manuscript13.EulerianThroatApplications20261216
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_period
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_scale_independent
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_agm
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_diagonal
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_positive
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_lower_small
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_upper_small
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_lower_large
#print axioms Manuscript13.EulerianThroatApplications20261216.overlap_upper_large
#print axioms Manuscript13.EulerianThroatApplications20261216.normalized_throat_agm
#print axioms Manuscript13.EulerianThroatApplications20261216.complementary_le_one
#print axioms Manuscript13.EulerianThroatApplications20261216.throat_upper
#print axioms Manuscript13.EulerianThroatApplications20261216.throat_lower
#print axioms Manuscript13.EulerianThroatApplications20261216.throat_elliptic_agm
#print axioms Manuscript13.EulerianThroatApplications20261216.throat_zero_modulus
#print axioms Manuscript13.EulerianThroatApplications20261216.elliptic_lower
#print axioms Manuscript13.EulerianThroatApplications20261216.elliptic_upper
#print axioms Manuscript13.EulerianThroatApplications20261216.throat_integral_mass
#print axioms Manuscript13.EulerianThroatApplications20261216.throat_quartic_agm_compatibility
