import M12Perturb
import M12Resolvent
import UniformLanczos.M12MetricAssemblyFromCutoff
import UniformLanczos.M12CutoffExponentialTaylorTransfer

noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open M12BilateralJacobi M12JacobiPropagation
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.M12CutoffPerturbationNorm
open UniformLanczos.M12CutoffActualTaylor
open UniformLanczos.M12CutoffActualResolventJet
open UniformLanczos.M12CutoffCFCTransfer
open UniformLanczos.M12CutoffExponentialTaylorTransfer
open UniformLanczos.M12MetricAssemblyFromCutoff
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12Closure
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000

theorem finiteCutoff : FiniteCutoffIdentity := by
  intro b f γ N q hq a t ha hp
  have hb : b 0 a=leading a := (hp.2.1 a ha).trans (leading_sqrt ha).symm
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a≤1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  refine Eventually.of_forall fun R => ?_
  have hγ := hp.2.2.2.1 a ha
  have he := perturbed_exponential_contour b f γ N q R a t h0 h1 hγ
  obtain ⟨U,_,_,_,_,hcd,_,hclose,havoid,hw⟩ := hγ
  have H := M12Winding.spectral_transfer (γ a) hcd hclose (-2*b 0 a) (2*b 0 a)
    (by linarith) contourNorm (fun x hx v hv => (havoid v hv).2 x hx)
    (fun x hx => (hw x hx).2)
    (fun h => spectrum ℂ (cutoffComplexOperator b a q R (h:ℂ)))
    (perturbationBound b a q R)
    (fun h ε => real_cutoff_spectrum_enlarged b a h ε q R h0 h1)
  have hs : ∀ᶠ x : ℝ in 𝓝 0, ∀ v ∈ Icc (0:ℝ) 1,
      γ a v ∉ spectrum ℂ (cutoffComplexOperator b a q R (x:ℂ)) :=
    H.mono fun x hx v hv hz => (hx _ hz).1 v hv rfl
  have hk (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : γ a v ∈ frozenDomain (b 0 a) := by
    intro hm
    obtain ⟨x,hx,heq⟩ := hm
    exact (havoid v hv).2 x hx heq.symm
  exact M12Joint.resolvent_coefficient (cutoffComplexOperator b a q R) (γ a)
    ((2*t:ℝ):ℂ) contourNorm q (entryMap 0 0)
    (fun v => cutoffJet b a (γ a v) q R q 0 0)
    ((∑' l,cutTerm b a t q R l:ℝ):ℂ) (cutoff_operator_analytic b a q R)
    hcd hs he (fun v hv => actual_taylor_cutoff_jet b a q R q (γ a v) h0 h1 (hk v hv) le_rfl 0 0)
    (actual_exponential_taylor_walk_series b a t q R)

theorem kreinMetric521 : UniformLanczos.KreinMetric521Contract.FinalStatement :=
  metric_from_cutoff_identity finiteCutoff
#print axioms finiteCutoff
#print axioms kreinMetric521
end UniformLanczos.M12Closure
