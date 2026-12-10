import UniformLanczos.Theorem515CommonHolomorphic20261206
import UniformLanczos.Theorem516Contract20261205

noncomputable section
open Set Filter Metric
open scoped Topology
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12FollowupR4

/-- Arbitrary holomorphic extensions agreeing on the canonical real
interval agree on the shared convex domain. No global equality
outside that intersection is required. -/
theorem common_convex_extension_agreement (q : ℕ)
    (F G : ℂ → ℂ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUc : Convex ℝ U) (hVc : Convex ℝ V)
    (h0U : (0:ℂ)∈U) (h0V : (0:ℂ)∈V)
    (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G V)
    (hFr : ∀ x∈Ioo (-(1/2):ℝ) (1/2), F (x:ℂ)=(canonicalF q x:ℂ))
    (hGr : ∀ x∈Ioo (-(1/2):ℝ) (1/2), G (x:ℂ)=(canonicalF q x:ℂ)) :
    EqOn F G (U∩V) := by
  let W := U∩V
  have hW : IsOpen W := hU.inter hV
  have h0 : (0:ℂ)∈W := ⟨h0U,h0V⟩
  have hconn : IsPreconnected W := (hUc.inter hVc).isPreconnected
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hI : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), x∈Ioo (-(1/2):ℝ) (1/2) :=
    isOpen_Ioo.mem_nhds (by norm_num)
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] (0:ℝ), F (x:ℂ)=G (x:ℂ) := by
    filter_upwards [hI.filter_mono nhdsWithin_le_nhds] with x hx
    exact (hFr x hx).trans (hGr x hx).symm
  have hf : ∃ᶠ z in 𝓝[≠] (0:ℂ), F z=G z := ht.frequently hev.frequently
  exact (hF.mono Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    (hG.mono Set.inter_subset_right) hconn h0 hf

end UniformLanczos.M12FollowupR4
#print axioms UniformLanczos.M12FollowupR4.common_convex_extension_agreement
