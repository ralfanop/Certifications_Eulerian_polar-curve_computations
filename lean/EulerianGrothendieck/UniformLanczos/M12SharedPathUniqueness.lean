import UniformLanczos.M12ContourCommonTrace
import UniformLanczos.Theorem516Conditional20261207

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.Theorem516Conditional20261207
open UniformLanczos.M12ContourCommonTrace
namespace UniformLanczos.M12SharedPathUniqueness

/-- The contour transport premise is discharged for different
canonical extensions on the same admissible path. The convex
domains may differ and no global extension equality is asserted. -/
theorem shared_path_contour_transport (b c : Profiles)
    (f g : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) (N : ℕ)
    (hb : ProfileConditions b f γ N) (hc : ProfileConditions c g γ N) :
    ∀ (d : Profiles) (a : ℝ), 0<a → ∀ q<N,
      contourG f γ d a q=contourG g γ d a q := by
  obtain ⟨_,hb0,hFr,hba,_,_,_⟩ := hb
  obtain ⟨_,hc0,hGr,hca,_,_,_⟩ := hc
  intro d a ha q hq
  obtain ⟨U,hU,hUc,hUb,hF,_,_,_,hUtrace,_⟩ := hba a ha
  obtain ⟨V,hV,hVc,hVb,hG,_,_,_,hVtrace,_⟩ := hca a ha
  have hbnon : 0≤b 0 a := by rw [hb0 a ha]; positivity
  have hcnon : 0≤c 0 a := by rw [hc0 a ha]; positivity
  have h0U : (0:ℂ)∈U := by
    have hz : (0:ℝ)∈Icc (-2*b 0 a) (2*b 0 a) := ⟨by linarith,by linarith⟩
    simpa using hUb 0 hz
  have h0V : (0:ℂ)∈V := by
    have hz : (0:ℝ)∈Icc (-2*c 0 a) (2*c 0 a) := ⟨by linarith,by linarith⟩
    simpa using hVb 0 hz
  exact contour_common_trace d f g γ N q hq a U V hU hV hUc hVc h0U h0V
    hF hG hFr hGr (fun t ht => ⟨(hUtrace t ht).1,(hVtrace t ht).1⟩)

/-- Full finite-order uniqueness for a common path but arbitrary
holomorphic canonical extensions. The remaining R4 obligation is
transport between genuinely different paths. -/
theorem recursive_unique_shared_path (b c : Profiles)
    (f g : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) (N : ℕ)
    (hb : ProfileConditions b f γ N) (hc : ProfileConditions c g γ N) :
    ∀ q<N, EqOn (b q) (c q) (Ioi 0) :=
  recursive_unique_contour_transport b c f g γ γ N hb hc
    (shared_path_contour_transport b c f g γ N hb hc)

end UniformLanczos.M12SharedPathUniqueness
#print axioms UniformLanczos.M12SharedPathUniqueness.shared_path_contour_transport
#print axioms UniformLanczos.M12SharedPathUniqueness.recursive_unique_shared_path
