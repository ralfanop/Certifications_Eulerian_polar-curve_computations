import UniformLanczos.M12FullContourIntegrability
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.KreinMetric521Contract
namespace UniformLanczos.M12MetricContourIntegrability

/-- The actual metric contour integral is integrable at all orders,
not just at the canonical Freud insertions. Entire exponential
weights do not require any extension hypothesis. -/
theorem metric_contour_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N q : ℕ) (a t : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a) :
    IntervalIntegrable (fun v => Complex.exp (((2*t:ℝ):ℂ)*γ a v)*
      resolventJet b a (γ a v) q 0 0*deriv (γ a) v) volume 0 1 := by
  obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hw⟩ := hγ
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a≤1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  have hz : MapsTo (γ a) (Icc 0 1) (frozenDomain (b 0 a)) := by
    intro v hv hm
    obtain ⟨x,hx,he⟩ := hm
    exact (havoid v hv).2 x hx he.symm
  have hex : ContinuousOn (fun v => Complex.exp (((2*t:ℝ):ℂ)*γ a v)) (Icc 0 1) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont)
  have hj := (actual_resolvent_jet_holomorphic b a h0 h1 q 0 0).continuousOn.comp hcont hz
  exact ((hex.mul hj).mul hs.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc (by norm_num)

theorem metric_profile_contour_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N q : ℕ) (a t : ℝ) (ha : 0<a)
    (h : ProfileConditions b f γ N) :
    IntervalIntegrable (fun v => Complex.exp (((2*t:ℝ):ℂ)*γ a v)*
      resolventJet b a (γ a v) q 0 0*deriv (γ a) v) volume 0 1 :=
  metric_contour_integrable b f γ N q a t ha ((h.2.1 a ha).trans (leading_sqrt ha).symm) (h.2.2.2.1 a ha)

end UniformLanczos.M12MetricContourIntegrability
#print axioms UniformLanczos.M12MetricContourIntegrability.metric_contour_integrable
#print axioms UniformLanczos.M12MetricContourIntegrability.metric_profile_contour_integrable
