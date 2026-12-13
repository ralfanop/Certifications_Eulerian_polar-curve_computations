import UniformLanczos.M12CutoffRecursiveLimit
import UniformLanczos.M12CutoffJetHolomorphy
import UniformLanczos.ActualInfiniteJetHolomorphy20261208
import UniformLanczos.ActualResolventAssembly20261205
import UniformLanczos.M12SpatialCutoff02
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ActualLocalizedAffine20261205
open UniformLanczos.ActualResolventAssembly20261205
open UniformLanczos.ActualInfiniteJetHolomorphy20261208
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.M12CutoffRecursiveLimit
open UniformLanczos.M12CutoffJetHolomorphy
namespace UniformLanczos.M12CutoffMetricContourLimit

theorem cutoff_metric_contour_limit (b : Profiles) (a t : ℝ)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (U : Set ℂ) (hpath : MapsTo γ (Set.Icc (0:ℝ) 1) U)
    (A c : ℝ) (hA : 0≤A) (hc : 0<c)
    (hK : ∀ z∈U, ∀ i m, ‖frozenKernel (b 0 a) z i m‖≤A*Real.exp (-c*d i m))
    (hhol : ∀ i j, DifferentiableOn ℂ (fun z => frozenKernel (b 0 a) z i j) U)
    (Q q : ℕ) (hq : q≤Q) :
    Tendsto (fun R : ℕ => (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
      ∫ v in (0:ℝ)..1, Complex.exp (((2*t:ℝ):ℂ)*γ v)*cutoffJet b a (γ v) Q R q 0 0*deriv γ v)
      atTop (𝓝 (contourCoefficient b (fun _ => γ) a t q)) := by
  obtain ⟨D,hD,hg⟩ := M12CutoffRecursiveGrowth.cutoff_jet_growth b a U A c Q hA hc hK 0
  let F : ℕ → ℝ → ℂ := fun R v =>
    Complex.exp (((2*t:ℝ):ℂ)*γ v)*cutoffJet b a (γ v) Q R q 0 0*deriv γ v
  let G : ℝ → ℂ := fun v =>
    Complex.exp (((2*t:ℝ):ℂ)*γ v)*resolventJet b a (γ v) q 0 0*deriv γ v
  have hcont (R : ℕ) : ContinuousOn (F R) (Set.Icc (0:ℝ) 1) := by
    have hE : Continuous (fun v => Complex.exp (((2*t:ℝ):ℂ)*γ v)) :=
      Complex.continuous_exp.comp (continuous_const.mul hγ.continuous)
    have hJ : ContinuousOn (fun v => cutoffJet b a (γ v) Q R q 0 0) (Set.Icc (0:ℝ) 1) :=
      (cutoff_jet_holomorphic b a U hhol Q R q hq 0 0).continuousOn.comp hγ.continuous.continuousOn hpath
    simpa only [F] using (hE.continuousOn.mul hJ).mul hγ.continuous_deriv_one.continuousOn
  let bound : ℝ → ℝ := fun v => ‖Complex.exp (((2*t:ℝ):ℂ)*γ v)‖*(D*W 0^q)*‖deriv γ v‖
  have hbc : Continuous bound := by
    dsimp only [bound]
    exact ((Complex.continuous_exp.comp (continuous_const.mul hγ.continuous)).norm.mul continuous_const).mul hγ.continuous_deriv_one.norm
  have hi (R : ℕ) : IntervalIntegrable (F R) volume 0 1 :=
    (hcont R).intervalIntegrable_of_Icc (by norm_num)
  have hb (R : ℕ) (v : ℝ) (hv : v∈Set.Icc (0:ℝ) 1) : ‖F R v‖≤bound v := by
    simp only [F,bound,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg q hq R (γ v) (hpath hv) 0) (norm_nonneg _)) (norm_nonneg _)
  have hl (v : ℝ) (hv : v∈Set.Icc (0:ℝ) 1) : Tendsto (fun R => F R v) atTop (𝓝 (G v)) := by
    have hleft : Tendsto (fun _ : ℕ => Complex.exp (((2*t:ℝ):ℂ)*γ v)) atTop
        (𝓝 (Complex.exp (((2*t:ℝ):ℂ)*γ v))) := tendsto_const_nhds
    have hright : Tendsto (fun _ : ℕ => deriv γ v) atTop (𝓝 (deriv γ v)) := tendsto_const_nhds
    simpa only [F,G] using (hleft.mul (cutoff_jet_limit b a (γ v) A c hA hc (hK _ (hpath hv)) Q q hq 0 0)).mul hright
  have ht : (0:ℝ)≤1 := by norm_num
  have hI : Tendsto (fun R => ∫ v in (0:ℝ)..1, F R v) atTop (𝓝 (∫ v in (0:ℝ)..1, G v)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
    · exact Filter.Eventually.of_forall (fun R => by
        simpa only [uIoc_of_le ht] using (hi R).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall (fun R => Filter.Eventually.of_forall (fun v hv => hb R v (by simpa only [uIcc_of_le ht] using (uIoc_subset_uIcc hv))))
    · exact hbc.intervalIntegrable _ _
    · exact Filter.Eventually.of_forall (fun v hv => hl v (by simpa only [uIcc_of_le ht] using (uIoc_subset_uIcc hv)))
  change Tendsto (fun R : ℕ => (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
    (∫ v in (0:ℝ)..1, F R v)) atTop
    (𝓝 ((2*(Real.pi:ℂ)*Complex.I)⁻¹ * (∫ v in (0:ℝ)..1, G v)))
  exact tendsto_const_nhds.mul hI

end UniformLanczos.M12CutoffMetricContourLimit
#print axioms UniformLanczos.M12CutoffMetricContourLimit.cutoff_metric_contour_limit
