import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12AdmissibilityOrderDescent

theorem profile_conditions_order_descent (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N K : ℕ) (hKN : K≤N)
    (hp : ProfileConditions b f γ N) : ProfileConditions b f γ K := by
  obtain ⟨ha,hb,hr,hγ,hs,him,hrec⟩ := hp
  refine ⟨fun q hq => ha q (hq.trans_le hKN),hb,
    fun q hq => hr q (hq.trans_le hKN),?_,?_,?_,?_⟩
  · intro a hap
    obtain ⟨U,ho,hc,hband,hf,hd,hcont,hclose,hpath,hindex⟩ := hγ a hap
    exact ⟨U,ho,hc,hband,fun q hq => hf q (hq.trans_le hKN),
      hd,hcont,hclose,hpath,hindex⟩
  · intro a hap t ht q hq k hk hkq i j
    exact hs a hap t ht q (hq.trans_le hKN) k hk hkq i j
  · intro a hap q hq
    exact him a hap q (hq.trans_le hKN)
  · intro a hap q hq
    exact hrec a hap q (hq.trans_le hKN)

end UniformLanczos.M12AdmissibilityOrderDescent
#print axioms UniformLanczos.M12AdmissibilityOrderDescent.profile_conditions_order_descent
