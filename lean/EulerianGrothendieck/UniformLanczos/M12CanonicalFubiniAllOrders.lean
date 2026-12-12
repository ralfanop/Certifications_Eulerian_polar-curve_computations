import UniformLanczos.Theorem516ExplicitWalksContract
import UniformLanczos.Theorem516CommonContour20261206

set_option maxHeartbeats 6000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualFourierCauchy20261205 UniformLanczos.Theorem516ExplicitWalksContract
open UniformLanczos.Theorem516CommonContour20261206 UniformLanczos.ActualFrozenHolomorphicDomain20261208
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12CanonicalFubiniAllOrders

theorem canonical_product_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ)
    (hγa : AdmissibleAt f γ b N a) (hb : 0≤b 0 a) (k : ℕ) (hk : k < N) (p : ℕ) (w : ℝ → ℂ)
    (hw : Continuous w) :
    IntegrableOn
      (Function.uncurry (fun (t θ : ℝ) =>
        (contourNorm*f k (γ a t)*deriv (γ a) t)*
          (fourierNorm*(w θ/(γ a t-symbol (b 0 a) θ)^p))))
      (uIoc (0:ℝ) 1 ×ˢ uIoc (-Real.pi) Real.pi) volume := by
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hγa
  let K : Set (ℝ × ℝ) := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi
  have hγ : Continuous (fun v : ℝ × ℝ => γ a v.1) :=
    hcd.continuous.comp continuous_fst
  have hfγ : ContinuousOn (fun v : ℝ × ℝ => f k (γ a v.1)) K :=
    (hf k hk).continuousOn.comp hγ.continuousOn
      (fun v hv => (hpath v.1 hv.1).1)
  have hd : Continuous (fun v : ℝ × ℝ => deriv (γ a) v.1) :=
    (hcd.continuous_deriv (by norm_num)).comp continuous_fst
  have hsym : Continuous (fun v : ℝ × ℝ => symbol (b 0 a) v.2) := by
    unfold symbol
    fun_prop
  have hden : ∀ v ∈ K, (γ a v.1-symbol (b 0 a) v.2)^p ≠ 0 := by
    intro v hv
    have hdom : γ a v.1 ∈ frozenDomain (b 0 a) := by
      intro hz
      obtain ⟨y,hy,he⟩ := hz
      exact (hpath v.1 hv.1).2 y hy he.symm
    exact pow_ne_zero _ (sub_ne_zero.mpr
      (frozen_domain_avoids_symbol (b 0 a) hb (γ a v.1) hdom v.2))
  have hnum : Continuous (fun v : ℝ × ℝ => w v.2) :=
    hw.comp continuous_snd
  have hc : ContinuousOn
      (Function.uncurry (fun (t θ : ℝ) =>
        (contourNorm*f k (γ a t)*deriv (γ a) t)*
          (fourierNorm*(w θ/(γ a t-symbol (b 0 a) θ)^p)))) K := by
    change ContinuousOn (fun v : ℝ × ℝ =>
      (contourNorm*f k (γ a v.1)*deriv (γ a) v.1)*
        (fourierNorm*(w v.2/(γ a v.1-symbol (b 0 a) v.2)^p))) K
    exact ((continuousOn_const.mul hfγ).mul hd.continuousOn).mul
      (continuousOn_const.mul
        (hnum.continuousOn.div (((hγ.sub hsym).pow p).continuousOn) hden))
  have hKcompact : IsCompact K := by
    dsimp only [K]
    exact isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn _ K volume :=
    hc.integrableOn_compact hKcompact
  apply hi.mono_set
  intro v hv
  exact ⟨by simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using
      (uIoc_subset_uIcc hv.1),
    by simpa only [uIcc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
      using (uIoc_subset_uIcc hv.2)⟩

theorem canonical_multiplier_exchange (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hγ : AdmissibleAt f γ b N a)
    (hb : 0≤b 0 a) (k p : ℕ) (hk : k<N) (w : ℝ → ℂ) (hw : Continuous w) :
    contourApply (f k) (γ a) (multiplierEntry (b 0 a) p w) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi, w θ*scalarCauchy (f k) (γ a) (b 0 a) θ p := by
  apply literal_cauchy_exchange
  exact canonical_product_integrable b f γ N a hγ hb k hk p w hw

end UniformLanczos.M12CanonicalFubiniAllOrders
#print axioms UniformLanczos.M12CanonicalFubiniAllOrders.canonical_product_integrable
#print axioms UniformLanczos.M12CanonicalFubiniAllOrders.canonical_multiplier_exchange
