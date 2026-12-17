import Manuscript13.CrossThroatAGM20261129
import Manuscript13.CrossThroatElliptic20261125

/-! Symmetric quartic normalization of the concrete cross-throat weight:
the dimensionless quartic is x^4+(c+c^(-1))*x^2+1. This gives an
exact analytic bridge to the existing AGM period, not a reproof of
the Gauss identity. A separate bibliographic crosswalk is still needed
for any alternative M12 quartic notation. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace Manuscript13.EulerianSymmetricQuartic20261216
noncomputable section
open Manuscript13.CrossThroatAGM20261129
open Manuscript13.CrossThroatElliptic20261125

def quarticCoefficient (c : ℝ) : ℝ := c+1/c

def symmetricQuartic (c x : ℝ) : ℝ := x^4+quarticCoefficient c*x^2+1

def quarticIntegrand (c x : ℝ) : ℝ := 1/Real.sqrt (symmetricQuartic c x)

def quarticPeriod (c : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), quarticIntegrand c x

theorem quarticCoefficient_ge_two (c : ℝ) (hc : 0 < c) : 2 ≤ quarticCoefficient c := by
  unfold quarticCoefficient
  have h : 0 ≤ (c-1)^2 := sq_nonneg _
  have hh : 2*c ≤ c*c+1 := by nlinarith
  have hdiv : 2 ≤ (c*c+1)/c := (le_div_iff₀ hc).2 hh
  rw [add_div,mul_div_cancel_right₀ _ hc.ne'] at hdiv
  exact hdiv

theorem quarticCoefficient_reciprocal (c : ℝ) (hc : 0 < c) :
    quarticCoefficient (1/c) = quarticCoefficient c := by
  unfold quarticCoefficient
  field_simp [hc.ne'] <;> ring

theorem symmetricQuartic_factor (c x : ℝ) (hc : 0 < c) :
    symmetricQuartic c x = (x^2+c)*(x^2+1/c) := by
  unfold symmetricQuartic quarticCoefficient
  field_simp [hc.ne'] <;> ring

theorem symmetricQuartic_positive (c x : ℝ) (hc : 0 < c) :
    0 < symmetricQuartic c x := by
  rw [symmetricQuartic_factor c x hc]
  positivity

theorem symmetricQuartic_even (c x : ℝ) :
    symmetricQuartic c (-x) = symmetricQuartic c x := by
  unfold symmetricQuartic
  ring

theorem symmetricQuartic_reciprocal (c x : ℝ) (hc : 0 < c) :
    symmetricQuartic (1/c) x = symmetricQuartic c x := by
  unfold symmetricQuartic
  rw [quarticCoefficient_reciprocal c hc]

theorem symmetricQuartic_selfreciprocal (c x : ℝ) (hx : x ≠ 0) :
    x^4*symmetricQuartic c (1/x) = symmetricQuartic c x := by
  unfold symmetricQuartic
  field_simp [hx] <;> ring

theorem quarticIntegrand_period (c x : ℝ) (hc : 0 < c) :
    quarticIntegrand c x = periodIntegrand (Real.sqrt c) (1/Real.sqrt c) x := by
  unfold quarticIntegrand periodIntegrand
  rw [symmetricQuartic_factor c x hc,Real.sq_sqrt hc.le,div_pow,one_pow,Real.sq_sqrt hc.le]

theorem quarticIntegrand_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (quarticIntegrand c) := by
  have he : quarticIntegrand c = periodIntegrand (Real.sqrt c) (1/Real.sqrt c) :=
    funext (fun x => quarticIntegrand_period c x hc)
  rw [he]
  exact period_integrable _ _ (Real.sqrt_pos.2 hc) (by positivity)

theorem quarticPeriod_identity (c : ℝ) (hc : 0 < c) :
    quarticPeriod c = period (Real.sqrt c) (1/Real.sqrt c) := by
  unfold quarticPeriod period
  apply integral_congr_ae
  filter_upwards [] with x
  exact quarticIntegrand_period c x hc

theorem quarticPeriod_reciprocal (c : ℝ) (hc : 0 < c) :
    quarticPeriod (1/c) = quarticPeriod c := by
  unfold quarticPeriod
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [quarticIntegrand,symmetricQuartic_reciprocal c x hc]

theorem period_scale_NN (a b k : ℝ≥0) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    period (↑(k*a)) (↑(k*b)) = period a b / (k : ℝ) := by
  rw [period_agm_exact (k*a) (k*b) (mul_pos hk ha) (mul_pos hk hb),
    period_agm_exact a b ha hb,NNReal.agm_mul_distrib]
  push_cast
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm : (NNReal.agm a b : ℝ) ≠ 0 := by exact_mod_cast (NNReal.agm_pos ha hb).ne'
  field_simp [hkr,hm] <;> ring

theorem period_scale_real (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    period (k*a) (k*b) = period a b/k := by
  exact period_scale_NN ⟨a,ha.le⟩ ⟨b,hb.le⟩ ⟨k,hk.le⟩
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hk)

theorem quarticPeriod_scaled (c : ℝ) (hc : 0 < c) :
    quarticPeriod c = Real.sqrt c * period 1 c := by
  rw [quarticPeriod_identity c hc,period_symm]
  have hp := Real.sqrt_pos.2 hc
  have hs : Real.sqrt c*Real.sqrt c = c := by nlinarith [Real.sq_sqrt hc.le]
  have h := period_scale_real (1/Real.sqrt c) (Real.sqrt c) (Real.sqrt c)
    (by positivity) hp hp
  have he : Real.sqrt c*(1/Real.sqrt c)=1 := by field_simp [hp.ne']
  rw [he,hs] at h
  calc
    period (1/Real.sqrt c) (Real.sqrt c) = (period (1/Real.sqrt c) (Real.sqrt c)/Real.sqrt c)*Real.sqrt c := by field_simp [hp.ne']
    _ = period 1 c*Real.sqrt c := by rw [← h]
    _ = _ := mul_comm _ _

theorem quarticPeriod_one : quarticPeriod 1 = Real.pi/2 := by
  rw [quarticPeriod_identity 1 (by norm_num)]
  norm_num
  exact (period_diagonal 1 (by norm_num)).trans (by ring)

theorem quarticPeriod_AGM (c : ℝ≥0) (hc : 0 < c) :
    quarticPeriod c = (Real.sqrt (c : ℝ))*Real.pi/(2*(NNReal.agm 1 c : ℝ)) := by
  rw [quarticPeriod_scaled _ (by exact_mod_cast hc)]
  rw [show period 1 (c : ℝ) = Real.pi/(2*(NNReal.agm 1 c : ℝ)) from period_agm_exact (1:ℝ≥0) c (by norm_num) hc]
  ring

theorem quarticPeriod_positive (c : ℝ≥0) (hc : 0 < c) :
    0 < quarticPeriod c := by
  rw [quarticPeriod_AGM c hc]
  have hm : 0 < (NNReal.agm 1 c : ℝ) := by exact_mod_cast NNReal.agm_pos (by norm_num : (0:ℝ≥0)<1) hc
  have hcr : 0 < (c:ℝ) := by exact_mod_cast hc
  positivity

theorem quarticIntegrand_upper (c x : ℝ) (hc : 0 < c) :
    quarticIntegrand c x ≤ 1/(1+x^2) := by
  unfold quarticIntegrand
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.sqrt_sq (show 0 ≤ 1+x^2 by positivity)]
  apply Real.sqrt_le_sqrt
  unfold symmetricQuartic
  nlinarith [mul_nonneg (sub_nonneg.mpr (quarticCoefficient_ge_two c hc)) (sq_nonneg x)]

theorem quarticPeriod_upper (c : ℝ) (hc : 0 < c) :
    quarticPeriod c ≤ Real.pi/2 := by
  have he : period 1 1 = Real.pi/2 := by simpa using period_diagonal 1 (by norm_num)
  rw [← he]
  unfold quarticPeriod period
  apply integral_mono (quarticIntegrand_integrable c hc).integrableOn
    (period_integrable 1 1 (by norm_num) (by norm_num)).integrableOn
  intro x
  have h := quarticIntegrand_upper c x hc
  have he : periodIntegrand 1 1 x = 1/(1+x^2) := by
    unfold periodIntegrand
    norm_num
    rw [← pow_two,Real.sqrt_sq (by positivity : 0 ≤ x^2+1)]
    rw [add_comm]
  rwa [he]

theorem quarticPeriod_monotone_coefficient (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (h : quarticCoefficient c ≤ quarticCoefficient d) :
    quarticPeriod d ≤ quarticPeriod c := by
  unfold quarticPeriod
  apply integral_mono (quarticIntegrand_integrable d hd).integrableOn
    (quarticIntegrand_integrable c hc).integrableOn
  intro x
  unfold quarticIntegrand
  apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (symmetricQuartic_positive c x hc))
  apply Real.sqrt_le_sqrt
  unfold symmetricQuartic
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem actual_throat_symmetric_quartic (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hb1 : b < 1) :
    (1/a)*(∫ u in Ioi (0:ℝ), weight a (complementary b) u) =
      Real.sqrt (complementary b)*quarticPeriod (complementary b) := by
  let c := complementary b
  have hc : 0 < c := complementary_pos b hb hb1
  rw [overlap_scale a c ha hc]
  have h : (∫ x in Ioi (0:ℝ), scaledWeight c x) = c*period 1 c := by
    unfold period
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    rw [scaledWeight_formula c x hc]
    unfold periodIntegrand
    ring
  rw [h,quarticPeriod_scaled c hc,← mul_assoc,← pow_two,Real.sq_sqrt hc.le]

end
end Manuscript13.EulerianSymmetricQuartic20261216
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticCoefficient
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.symmetricQuartic
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticIntegrand
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticCoefficient_ge_two
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticCoefficient_reciprocal
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.symmetricQuartic_factor
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.symmetricQuartic_positive
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.symmetricQuartic_even
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.symmetricQuartic_reciprocal
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.symmetricQuartic_selfreciprocal
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticIntegrand_period
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticIntegrand_integrable
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod_identity
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod_reciprocal
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.period_scale_NN
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.period_scale_real
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod_scaled
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod_one
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod_AGM
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod_positive
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticIntegrand_upper
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod_upper
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.quarticPeriod_monotone_coefficient
#print axioms Manuscript13.EulerianSymmetricQuartic20261216.actual_throat_symmetric_quartic
