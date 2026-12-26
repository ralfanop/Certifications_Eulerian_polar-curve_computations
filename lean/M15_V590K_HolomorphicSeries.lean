import M15_V590K_HolomorphicIntegral

/-! Uniformly convergent holomorphic Volterra/Neumann series on a
translation-stable open complex domain. The contraction is used only
on a sufficiently far tail, with no truncation of the infinite integral. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology MeasureTheory Complex
namespace M15.HolomorphicVolterra

def μtail : Measure ℝ := volume.restrict (Ioi (0:ℝ))

structure TailKernel where
  domain : Set ℂ
  domain_open : IsOpen domain
  stable : ∀ z ∈ domain, ∀ t : ℝ, 0 ≤ t → z+(t:ℂ) ∈ domain
  ker : ℂ → ℝ → ℂ
  major : ℝ → ℝ
  major_integrable : Integrable major μtail
  major_nonneg : ∀ t > 0, 0 ≤ major t
  ker_bound : ∀ t > 0, ∀ z ∈ domain, ‖ker z t‖ ≤ major t
  ker_analytic : ∀ t > 0, AnalyticOnNhd ℂ (fun z => ker z t) domain
  ker_meas : ∀ z ∈ domain, AEStronglyMeasurable (ker z) μtail
  small : (∫ t, major t ∂μtail) < 1

namespace TailKernel
variable (d : TailKernel)

def mass : ℝ := ∫ t, d.major t ∂μtail

theorem mass_nonneg : 0 ≤ d.mass := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact d.major_nonneg t ht

theorem mass_lt_one : d.mass < 1 := d.small

def applyOp (f : ℂ → ℂ) (z : ℂ) : ℂ :=
    ∫ t, d.ker z t*f (z+(t:ℂ)) ∂μtail

theorem translated_meas (f : ℂ → ℂ) (hf : ContinuousOn f d.domain)
    {z : ℂ} (hz : z ∈ d.domain) :
    AEStronglyMeasurable (fun t : ℝ => f (z+(t:ℂ))) μtail := by
  have hc : Continuous (fun t : ℝ => z+(t:ℂ)) := continuous_const.add Complex.continuous_ofReal
  exact (hf.comp hc.continuousOn (fun t ht => d.stable z hz t ht.le)).aestronglyMeasurable measurableSet_Ioi

theorem integrand_meas (f : ℂ → ℂ) (hf : ContinuousOn f d.domain) {z : ℂ} (hz : z ∈ d.domain) :
    AEStronglyMeasurable (fun t => d.ker z t*f (z+(t:ℂ))) μtail :=
  (d.ker_meas z hz).mul (d.translated_meas f hf hz)

theorem integrand_bound (f : ℂ → ℂ) {B : ℝ} (_hB : 0 ≤ B) (hb : ∀ z ∈ d.domain, ‖f z‖ ≤ B)
    {z : ℂ} (hz : z ∈ d.domain) {t : ℝ} (ht : 0 < t) :
    ‖d.ker z t*f (z+(t:ℂ))‖ ≤ d.major t*B := by
  rw [norm_mul]
  exact mul_le_mul (d.ker_bound t ht z hz) (hb _ (d.stable z hz t ht.le)) (norm_nonneg _) (d.major_nonneg t ht)

theorem integrand_integrable (f : ℂ → ℂ) (hf : ContinuousOn f d.domain) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ z ∈ d.domain, ‖f z‖ ≤ B) {z : ℂ} (hz : z ∈ d.domain) :
    Integrable (fun t => d.ker z t*f (z+(t:ℂ))) μtail := by
  apply (d.major_integrable.mul_const B).mono' (d.integrand_meas f hf hz)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact d.integrand_bound f hB hb hz ht

theorem applyOp_bound (f : ℂ → ℂ) (hf : ContinuousOn f d.domain) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ z ∈ d.domain, ‖f z‖ ≤ B) {z : ℂ} (hz : z ∈ d.domain) :
    ‖d.applyOp f z‖ ≤ d.mass*B := by
  unfold applyOp
  calc
    _ ≤ ∫ t, ‖d.ker z t*f (z+(t:ℂ))‖ ∂μtail := norm_integral_le_integral_norm _
    _ ≤ ∫ t, d.major t*B ∂μtail := by
      apply integral_mono_ae (d.integrand_integrable f hf hB hb hz).norm (d.major_integrable.mul_const B)
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      exact d.integrand_bound f hB hb hz ht
    _ = _ := by rw [integral_mul_const,mass]

theorem applyOp_analytic (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f d.domain) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ z ∈ d.domain, ‖f z‖ ≤ B) :
    AnalyticOnNhd ℂ (d.applyOp f) d.domain := by
  unfold applyOp
  apply integral_holomorphic d.domain_open (b:=fun t => d.major t*B)
  · exact fun z hz => d.integrand_meas f hf.continuousOn hz
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    intro z hz
    have hshift : AnalyticAt ℂ (fun w : ℂ => w+(t:ℂ)) z := analyticAt_id.add analyticAt_const
    have hfa : AnalyticAt ℂ (fun w => f (w+(t:ℂ))) z :=
      (hf (z+(t:ℂ)) (d.stable z hz t ht.le)).comp (f:=fun w : ℂ => w+(t:ℂ)) (x:=z) hshift
    exact ((d.ker_analytic t ht z hz).mul hfa).differentiableAt.differentiableWithinAt
  · exact d.major_integrable.mul_const B
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact fun z hz => d.integrand_bound f hB hb hz ht

def iter : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | m+1 => d.applyOp (iter m)

theorem iter_analytic_bound (m : ℕ) :
    AnalyticOnNhd ℂ (d.iter m) d.domain ∧ ∀ z ∈ d.domain, ‖d.iter m z‖ ≤ d.mass^m := by
  induction m with
  | zero =>
    exact ⟨fun _ _ => analyticAt_const,fun _ _ => by simp [iter]⟩
  | succ m ih =>
    refine ⟨d.applyOp_analytic _ ih.1 (pow_nonneg d.mass_nonneg _) ih.2,?_⟩
    intro z hz
    rw [iter,pow_succ']
    exact d.applyOp_bound _ ih.1.continuousOn (pow_nonneg d.mass_nonneg _) ih.2 hz

theorem mass_summable : Summable (fun m : ℕ => d.mass^m) :=
  summable_geometric_of_lt_one d.mass_nonneg d.mass_lt_one

def solution (z : ℂ) : ℂ := ∑' m : ℕ, d.iter m z

theorem solution_summable {z : ℂ} (hz : z ∈ d.domain) : Summable (fun m => ‖d.iter m z‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => (d.iter_analytic_bound m).2 z hz) d.mass_summable

theorem solution_analytic : AnalyticOnNhd ℂ d.solution d.domain := by
  rw [Complex.analyticOnNhd_iff_differentiableOn d.domain_open]
  exact Complex.differentiableOn_tsum_of_summable_norm d.mass_summable
    (fun m => (d.iter_analytic_bound m).1.differentiableOn) d.domain_open (fun m => (d.iter_analytic_bound m).2)

theorem solution_bound {z : ℂ} (hz : z ∈ d.domain) :
    ‖d.solution z‖ ≤ ∑' m : ℕ, d.mass^m :=
  (norm_tsum_le_tsum_norm (d.solution_summable hz)).trans
    (Summable.tsum_le_tsum (fun m => (d.iter_analytic_bound m).2 z hz) (d.solution_summable hz) d.mass_summable)

theorem solution_integral_tsum {z : ℂ} (hz : z ∈ d.domain) :
    d.applyOp d.solution z = ∑' m : ℕ, d.applyOp (d.iter m) z := by
  unfold applyOp
  have hi (m : ℕ) : Integrable (fun t => d.ker z t*d.iter m (z+(t:ℂ))) μtail :=
    d.integrand_integrable _ (d.iter_analytic_bound m).1.continuousOn
      (pow_nonneg d.mass_nonneg _) (d.iter_analytic_bound m).2 hz
  have hsum : Summable (fun m : ℕ => ∫ t, ‖d.ker z t*d.iter m (z+(t:ℂ))‖ ∂μtail) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      (d.mass_summable.mul_left d.mass)
    intro m
    calc
      _ ≤ ∫ t, d.major t*d.mass^m ∂μtail := by
        apply integral_mono_ae (hi m).norm (d.major_integrable.mul_const _)
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
        exact d.integrand_bound _ (pow_nonneg d.mass_nonneg _) (d.iter_analytic_bound m).2 hz ht
      _ = _ := by rw [integral_mul_const,mass]
  rw [integral_tsum_of_summable_integral_norm hi hsum]
  apply integral_congr_ae
  filter_upwards [] with t
  unfold solution
  exact (tsum_mul_left).symm

theorem solution_equation {z : ℂ} (hz : z ∈ d.domain) :
    d.solution z = 1+d.applyOp d.solution z := by
  rw [d.solution_integral_tsum hz]
  unfold solution
  rw [(d.solution_summable hz).of_norm.tsum_eq_zero_add]
  rfl

end TailKernel
end M15.HolomorphicVolterra
