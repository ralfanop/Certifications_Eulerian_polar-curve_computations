import M15_V590K_PhysicalOverlap

/-! Parameter-holomorphy of the full infinite Volterra series, with fixed
spatial domain and a uniform integrable majorant. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
namespace M15.HolomorphicVolterra

structure SpectralFamily where
  spectral : Set ℂ
  spectral_open : IsOpen spectral
  spatial : Set ℂ
  family : ℂ → TailKernel
  domains : ∀ q ∈ spectral, (family q).domain = spatial
  major : ℝ → ℝ
  major_integrable : Integrable major μtail
  major_nonneg : ∀ t > 0, 0 ≤ major t
  small : (∫ t, major t ∂μtail) < 1
  bound : ∀ q ∈ spectral, ∀ t > 0, ∀ z ∈ spatial, ‖(family q).ker z t‖ ≤ major t
  analytic : ∀ t > 0, ∀ z ∈ spatial, AnalyticOnNhd ℂ (fun q => (family q).ker z t) spectral

namespace SpectralFamily
variable (d : SpectralFamily)
def mass : ℝ := ∫ t, d.major t ∂μtail

theorem mass_nonneg : 0 ≤ d.mass := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact d.major_nonneg t ht

theorem mass_summable : Summable (fun m : ℕ => d.mass^m) :=
  summable_geometric_of_lt_one d.mass_nonneg d.small

theorem shift_mem {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) {t : ℝ} (ht : 0 ≤ t) :
    z+(t:ℂ) ∈ d.spatial := by
  rw [← d.domains q hq] at hz ⊢
  exact (d.family q).stable z hz t ht

theorem family_mem {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) :
    z ∈ (d.family q).domain := by rw [d.domains q hq]; exact hz

theorem iter_uniform (m : ℕ) :
    ∀ z ∈ d.spatial, (AnalyticOnNhd ℂ (fun q => (d.family q).iter m z) d.spectral) ∧
      ∀ q ∈ d.spectral, ‖(d.family q).iter m z‖ ≤ d.mass^m := by
  induction m with
  | zero =>
    exact fun _ _ => ⟨fun _ _ => analyticAt_const,fun _ _ => by simp [TailKernel.iter]⟩
  | succ m ih =>
    intro z hz
    have hshift {t : ℝ} (ht : 0 < t) (q : ℂ) (hq : q ∈ d.spectral) :=
      ih (z+(t:ℂ)) (d.shift_mem hq hz ht.le)
    have hmeas (q : ℂ) (hq : q ∈ d.spectral) :
        AEStronglyMeasurable (fun t => (d.family q).ker z t*(d.family q).iter m (z+(t:ℂ))) μtail :=
      (d.family q).integrand_meas _ ((d.family q).iter_analytic_bound m).1.continuousOn (d.family_mem hq hz)
    have hb (q : ℂ) (hq : q ∈ d.spectral) (t : ℝ) (ht : 0 < t) :
        ‖(d.family q).ker z t*(d.family q).iter m (z+(t:ℂ))‖ ≤ d.major t*d.mass^m := by
      rw [norm_mul]
      exact mul_le_mul (d.bound q hq t ht z hz) ((hshift ht q hq).2 q hq)
        (norm_nonneg _) (d.major_nonneg t ht)
    constructor
    · change AnalyticOnNhd ℂ (fun q => ∫ t, (d.family q).ker z t*(d.family q).iter m (z+(t:ℂ)) ∂μtail) d.spectral
      apply integral_holomorphic d.spectral_open (b:=fun t => d.major t*d.mass^m)
      · exact hmeas
      · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
        intro q hq
        exact (((d.analytic t ht z hz) q hq).mul ((hshift ht q hq).1 q hq)).differentiableAt.differentiableWithinAt
      · exact d.major_integrable.mul_const _
      · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
        exact fun q hq => hb q hq t ht
    · intro q hq
      change ‖∫ t, (d.family q).ker z t*(d.family q).iter m (z+(t:ℂ)) ∂μtail‖ ≤ _
      have hi := (d.family q).integrand_integrable _ ((d.family q).iter_analytic_bound m).1.continuousOn
        (pow_nonneg (d.family q).mass_nonneg _) ((d.family q).iter_analytic_bound m).2 (d.family_mem hq hz)
      calc
        _ ≤ ∫ t, ‖(d.family q).ker z t*(d.family q).iter m (z+(t:ℂ))‖ ∂μtail := norm_integral_le_integral_norm _
        _ ≤ ∫ t, d.major t*d.mass^m ∂μtail := by
          apply integral_mono_ae hi.norm (d.major_integrable.mul_const _)
          filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
          exact hb q hq t ht
        _ = _ := by rw [integral_mul_const,← mass,pow_succ']

theorem solution_analytic {z : ℂ} (hz : z ∈ d.spatial) :
    AnalyticOnNhd ℂ (fun q => (d.family q).solution z) d.spectral := by
  rw [Complex.analyticOnNhd_iff_differentiableOn d.spectral_open]
  exact Complex.differentiableOn_tsum_of_summable_norm d.mass_summable
    (fun m => ((d.iter_uniform m z hz).1).differentiableOn) d.spectral_open
    (fun m q hq => (d.iter_uniform m z hz).2 q hq)

end SpectralFamily
end M15.HolomorphicVolterra
