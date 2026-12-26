import M15_V590R_NoHolomorphic
import M15_V590R_ReciprocalLaurent
import Mathlib.Analysis.Meromorphic.Order

noncomputable section
set_option maxHeartbeats 600000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold

theorem radial_to_punctured :
    Tendsto (fun r : ℝ => (r:ℂ)*I) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h.mul_const I
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero (by exact_mod_cast hr.ne') I_ne_zero

theorem meromorphic_bounded_radial_removable (F : ℂ → ℂ) (a : ℂ)
    (hF : MeromorphicAt F 0)
    (hr : Tendsto (fun r : ℝ => F ((r:ℂ)*I)) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), F z=G z := by
  have ho : 0 ≤ hF.order := by
    by_contra! hn
    have ht := hF.tendsto_cobounded_of_order_neg hn
    rw [← tendsto_norm_atTop_iff_cobounded] at ht
    exact not_tendsto_atTop_of_tendsto_nhds hr.norm (ht.comp radial_to_punctured)
  by_cases htop : hF.order=⊤
  · exact ⟨fun _ => 0,analyticAt_const,hF.order_eq_top_iff.mp htop⟩
  · obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp htop
    have hmn : 0 ≤ m := by simpa [← hm] using ho
    obtain ⟨G,hG,_,he⟩ := hF.order_eq_int_iff.mp hm.symm
    lift m to ℕ using hmn
    refine ⟨fun z => z^m • G z,?_,?_⟩
    · exact (analyticAt_id.pow m).smul hG
    · simpa only [sub_zero,zpow_natCast] using he

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem uncoupled_zeroA_ne : g.zeroA 0 ≠ 0 := by
  rw [zeroA,uncoupled_laplaceA_sigma]
  intro h
  have hp := positive_laplaceA_one_le g.generator.scatteringProfile le_rfl
  rw [h,Complex.zero_re] at hp
  norm_num at hp

theorem uncoupled_impedance_radial_limit :
    Tendsto (fun r : ℝ => g.impedance 0 (thresholdChart r)) (𝓝[>] (0:ℝ)) (𝓝 (g.zeroB 0/g.zeroA 0)) := by
  exact (g.chart_centerB_limit 0).div (g.chart_centerA_limit 0) g.uncoupled_zeroA_ne

theorem uncoupled_impedance_no_meromorphic_extension :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), F ((r:ℂ)*I)=g.impedance 0 (thresholdChart r) := by
  rintro ⟨F,hF,hmatch⟩
  have hf := g.uncoupled_impedance_radial_limit.congr' (hmatch.mono fun _ h => h.symm)
  obtain ⟨G,hG,hFG⟩ := meromorphic_bounded_radial_removable F _ hF hf
  apply g.uncoupled_impedance_no_holomorphic_extension
  refine ⟨G,hG,?_⟩
  filter_upwards [radial_to_punctured.eventually hFG,hmatch] with r hr h
  exact hr.symm.trans h

theorem uncoupled_admittance_no_meromorphic_extension :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), F ((r:ℂ)*I)=g.admittance 0 (thresholdChart r) := by
  rintro ⟨F,hF,hmatch⟩
  apply g.uncoupled_impedance_no_meromorphic_extension
  refine ⟨fun z => (F z)⁻¹,hF.inv,?_⟩
  filter_upwards [hmatch] with r hr
  rw [hr,admittance,reciprocal_mutual,← impedance]

end M15.Normalized.ComplexGeometry.LogGeometry
