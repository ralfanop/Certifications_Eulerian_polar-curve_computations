import UniformLanczos.M12FullContourIntegrability
import UniformLanczos.ActualFourierCauchy20261205
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
namespace UniformLanczos.M12RecursiveContourDecomposition

theorem recursive_contour_finite_decomposition (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N q : ℕ) (hq : q<N) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a) :
    contourG f γ b a q =
      ∑ k∈range (q+1), contourApply (f k) (γ a)
        (fun z => resolventJet b a z (q-k) 0 (-1)) := by
  obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hw⟩ := hγ
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a≤1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  have hz : MapsTo (γ a) (Set.Icc (0:ℝ) 1) (frozenDomain (b 0 a)) := by
    intro v hv hm
    obtain ⟨x,hx,he⟩ := hm
    exact (havoid v hv).2 x hx he.symm
  have hU : MapsTo (γ a) (Set.Icc (0:ℝ) 1) U := fun v hv => (havoid v hv).1
  let F : ℕ → ℝ → ℂ := fun k v =>
    f k (γ a v)*resolventJet b a (γ a v) (q-k) 0 (-1)*deriv (γ a) v
  have hi (k : ℕ) (hk : k∈range (q+1)) : IntervalIntegrable (F k) volume 0 1 := by
    have hkN : k<N := by have := Finset.mem_range.mp hk; omega
    have hfc := (hf k hkN).continuousOn.comp hcont hU
    have hj := (actual_resolvent_jet_holomorphic b a h0 h1 (q-k) 0 (-1)).continuousOn.comp hcont hz
    exact ((hfc.mul hj).mul hs.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  unfold contourG contourApply contourNorm
  have he : (fun v => (∑ k∈range (q+1), f k (γ a v)*
      resolventJet b a (γ a v) (q-k) 0 (-1))*deriv (γ a) v) =
      fun v => ∑ k∈range (q+1), F k v := by
    funext v
    simp only [F,Finset.sum_mul]
  rw [he, intervalIntegral.integral_finset_sum hi, Finset.mul_sum]

end UniformLanczos.M12RecursiveContourDecomposition
#print axioms UniformLanczos.M12RecursiveContourDecomposition.recursive_contour_finite_decomposition
