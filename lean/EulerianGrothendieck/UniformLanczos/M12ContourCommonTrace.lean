import UniformLanczos.M12FollowupR4

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.M12FollowupR4
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12ContourCommonTrace

/-- Equality of arbitrary canonical extensions on a shared contour
is sufficient for equality of every genuine recursive coefficient,
without requiring equality of the extensions off their common domain. -/
theorem contour_common_trace (b : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N q : ℕ) (hq : q<N) (a : ℝ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V) (hUc : Convex ℝ U) (hVc : Convex ℝ V)
    (h0U : (0:ℂ)∈U) (h0V : (0:ℂ)∈V)
    (hF : ∀ k<N,AnalyticOnNhd ℂ (f k) U)
    (hG : ∀ k<N,AnalyticOnNhd ℂ (g k) V)
    (hFr : ∀ k<N,∀ x∈Ioo (-(1/2):ℝ) (1/2),f k (x:ℂ)=(canonicalF k x:ℂ))
    (hGr : ∀ k<N,∀ x∈Ioo (-(1/2):ℝ) (1/2),g k (x:ℂ)=(canonicalF k x:ℂ))
    (htrace : ∀ t∈Icc (0:ℝ) 1, γ a t∈U∩V) :
    contourG f γ b a q=contourG g γ b a q := by
  unfold contourG
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := by simpa [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
  apply congrArg (fun z : ℂ => z*deriv (γ a) t)
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k<N := by have := mem_range.mp hk; omega
  have he := common_convex_extension_agreement k (f k) (g k) U V
    hU hV hUc hVc h0U h0V (hF k hkN) (hG k hkN) (hFr k hkN) (hGr k hkN)
  rw [he (htrace t ht')]

end UniformLanczos.M12ContourCommonTrace
#print axioms UniformLanczos.M12ContourCommonTrace.contour_common_trace
