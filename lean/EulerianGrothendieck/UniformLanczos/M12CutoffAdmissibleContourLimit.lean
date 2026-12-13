import UniformLanczos.M12CutoffMetricContourLimit
import UniformLanczos.M12CutoffRecursiveGrowth
import UniformLanczos.M12CompactContourMajorant
import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import UniformLanczos.KreinMetric521Contract
import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.ActualLocalizedRemainder20261205
import UniformLanczos.Theorem516Contract20261205

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.M12CutoffMetricContourLimit
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.M12CompactContourMajorant
namespace UniformLanczos.M12CutoffAdmissibleContourLimit


theorem cutoff_admissible_contour_limit (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a t : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a)
    (Q q : ℕ) (hq : q≤Q) :
    Tendsto (fun R : ℕ => (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
      ∫ v in (0:ℝ)..1, Complex.exp (((2*t:ℝ):ℂ)*γ a v)*cutoffJet b a (γ a v) Q R q 0 0*deriv (γ a) v)
      atTop (𝓝 (contourCoefficient b γ a t q)) := by
  obtain ⟨A,c,hA,hc,hdec⟩ := admissible_uniform_frozen_decay b f γ N a ha hb hγ
  obtain ⟨U,ho,hconv,hband,hf,hcd,hcont,hclose,havoid,hw⟩ := hγ
  let V : Set ℂ := (γ a) '' Set.Icc (0:ℝ) 1
  have hpath : MapsTo (γ a) (Set.Icc (0:ℝ) 1) V := fun v hv => Set.mem_image_of_mem _ hv
  have hK : ∀ z∈V, ∀ i m, ‖frozenKernel (b 0 a) z i m‖≤A*Real.exp (-c*d i m) := by
    intro z hz i m
    obtain ⟨v,hv,rfl⟩ := hz
    exact hdec v hv i m
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a≤1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  have hsub : V ⊆ frozenDomain (b 0 a) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := hz
    intro hm
    obtain ⟨x,hx,he⟩ := hm
    exact (havoid v hv).2 x hx he.symm
  exact cutoff_metric_contour_limit b a t (γ a) hcd V hpath A c hA hc hK
    (fun i j => (frozen_kernel_holomorphic (b 0 a) h0 h1 i j).mono hsub) Q q hq

end UniformLanczos.M12CutoffAdmissibleContourLimit
#print axioms UniformLanczos.M12CutoffAdmissibleContourLimit.cutoff_admissible_contour_limit
