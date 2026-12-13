import UniformLanczos.M12MetricFrozenDiagonal
import UniformLanczos.Theorem516CommonContour20261206

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205 UniformLanczos.Theorem516CommonContour20261206
namespace UniformLanczos.M12MetricFourierIntegrable

/-- Product integrability for the exponential on ANY admissible
path, with all Fourier modes and finite pole orders. -/
theorem metric_fourier_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N p : ℕ) (a t : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) (w : ℝ → ℂ)
    (hw : ContinuousOn w (Icc (-Real.pi) Real.pi)) :
    IntegrableOn
      (Function.uncurry (fun (v θ : ℝ) =>
        (contourNorm*Complex.exp (((2*t:ℝ):ℂ)*γ a v)*deriv (γ a) v)*
          (fourierNorm*(w θ/(γ a v-symbol (b 0 a) θ)^p))))
      (uIoc (0:ℝ) 1 ×ˢ uIoc (-Real.pi) Real.pi) volume := by
  obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hwinding⟩ := hγ
  let K : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hg : ContinuousOn (fun v : ℝ × ℝ => γ a v.1) K :=
    hcont.comp continuous_fst.continuousOn (fun v hv => hv.1)
  have hd : ContinuousOn (fun v : ℝ × ℝ => deriv (γ a) v.1) K :=
    (hs.continuous_deriv_one.comp continuous_fst).continuousOn
  have hsym : Continuous (fun v : ℝ × ℝ => symbol (b 0 a) v.2) := by
    unfold symbol
    fun_prop
  have hex : ContinuousOn (fun v : ℝ × ℝ =>
      Complex.exp (((2*t:ℝ):ℂ)*γ a v.1)) K :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hg)
  have hw' : ContinuousOn (fun v : ℝ × ℝ => w v.2) K :=
    hw.comp continuous_snd.continuousOn (fun v hv => hv.2)
  have hn : ∀ v ∈ K, (γ a v.1-symbol (b 0 a) v.2)^p ≠ 0 := by
    intro v hv
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    unfold symbol
    apply (havoid v.1 hv.1).2
    simpa only [neg_mul] using symbol_in_band (b 0 a) (2*b 0 a) v.2 hb le_rfl
  have hi : ContinuousOn
      (Function.uncurry (fun (v θ : ℝ) =>
        (contourNorm*Complex.exp (((2*t:ℝ):ℂ)*γ a v)*deriv (γ a) v)*
          (fourierNorm*(w θ/(γ a v-symbol (b 0 a) θ)^p)))) K := by
    exact ((continuousOn_const.mul hex).mul hd).mul
      (continuousOn_const.mul (hw'.div ((hg.sub hsym.continuousOn).pow p) hn))
  apply (hi.integrableOn_compact hk).mono_set
  rw [uIoc_of_le (by norm_num : (0:ℝ)≤1),
      uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)]
  exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

end UniformLanczos.M12MetricFourierIntegrable
#print axioms UniformLanczos.M12MetricFourierIntegrable.metric_fourier_integrable
