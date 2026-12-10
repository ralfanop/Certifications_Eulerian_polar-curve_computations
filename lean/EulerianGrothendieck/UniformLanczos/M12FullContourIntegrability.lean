import UniformLanczos.M12AdmissibleIntegrability
import UniformLanczos.ActualContourAffine20261205

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualContourAffine20261205 UniformLanczos.M12AdmissibleIntegrability
namespace UniformLanczos.M12FullContourIntegrability

/-- Every term of the actual all-order recursive contour integrand
is integrable, and hence so is the complete finite sum. -/
theorem actual_contour_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N q : ℕ) (hq : q<N) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a) :
    IntervalIntegrable (contourIntegrand f γ b a q) volume 0 1 := by
  have hterm (k : ℕ) (hk : k∈range (q+1)) :
      IntervalIntegrable (fun t => f k (γ a t)*resolventJet b a (γ a t) (q-k) 0 (-1)*
        deriv (γ a) t) volume 0 1 := by
    obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hw⟩ := hγ
    have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
    have h1 : b 0 a≤1/2 := by
      rw [hb]
      exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
    have hz : MapsTo (γ a) (Icc 0 1) (UniformLanczos.ActualFrozenHolomorphicDomain20261208.frozenDomain (b 0 a)) := by
      intro t ht hm
      obtain ⟨x,hx,he⟩ := hm
      exact (havoid t ht).2 x hx he.symm
    have hU : MapsTo (γ a) (Icc 0 1) U := fun t ht => (havoid t ht).1
    have hkN : k<N := by have := mem_range.mp hk; omega
    have hfc := (hf k hkN).continuousOn.comp hcont hU
    have hj := (UniformLanczos.ActualFrozenHolomorphicDomain20261208.actual_resolvent_jet_holomorphic
      b a h0 h1 (q-k) 0 (-1)).continuousOn.comp hcont hz
    exact ((hfc.mul hj).mul hs.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hsum (s : Finset ℕ) (hs : s⊆range (q+1)) :
      IntervalIntegrable (fun t => ∑ k∈s, f k (γ a t)*
        resolventJet b a (γ a t) (q-k) 0 (-1)*deriv (γ a) t) volume 0 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hk' := hs (mem_insert_self _ _)
      have hs' : s⊆range (q+1) := fun l hl => hs (mem_insert_of_mem hl)
      simp only [sum_insert hk]
      exact (hterm k hk').add (ih hs')
  unfold contourIntegrand
  simpa only [sum_mul] using hsum (range (q+1)) (by intro k hk; exact hk)

end UniformLanczos.M12FullContourIntegrability
#print axioms UniformLanczos.M12FullContourIntegrability.actual_contour_integrable
