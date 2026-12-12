import UniformLanczos.M12FollowupR2

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFrozenHolomorphicDomain20261208
namespace UniformLanczos.M12AdmissibleIntegrability

/-- The contour integrals of the genuine recursively defined resolvent
jets are ordinary integrals, not artifacts of totalized integration. -/
theorem admissible_jet_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N q : ℕ) (hq : q<N) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a) (i j : ℤ) :
    IntervalIntegrable (fun t => f q (γ a t)*resolventJet b a (γ a t) q i j*
      deriv (γ a) t) volume 0 1 := by
  obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hw⟩ := hγ
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a≤1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  have hz : MapsTo (γ a) (Icc 0 1) (frozenDomain (b 0 a)) := by
    intro t ht hm
    obtain ⟨x,hx,he⟩ := hm
    exact (havoid t ht).2 x hx he.symm
  have hU : MapsTo (γ a) (Icc 0 1) U := fun t ht => (havoid t ht).1
  have hfc : ContinuousOn (fun t => f q (γ a t)) (Icc 0 1) :=
    ((hf q hq).continuousOn).comp hcont hU
  have hj : ContinuousOn (fun t => resolventJet b a (γ a t) q i j) (Icc 0 1) :=
    (actual_resolvent_jet_holomorphic b a h0 h1 q i j).continuousOn.comp hcont hz
  have hd := hs.continuous_deriv_one.continuousOn (s:=Icc (0:ℝ) 1)
  exact ((hfc.mul hj).mul hd).intervalIntegrable_of_Icc (by norm_num)

end UniformLanczos.M12AdmissibleIntegrability
#print axioms UniformLanczos.M12AdmissibleIntegrability.admissible_jet_integrable
