import UniformLanczos.M12MetricContourIntegrability
import UniformLanczos.M12FollowupR2
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.ActualAffineResponse20261205
open UniformLanczos.M12MetricContourIntegrability UniformLanczos.M12FollowupR2
namespace UniformLanczos.M12MetricDiagonalAffine

theorem metric_diagonal_affine (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N n : ℕ) (a t : ℝ) (ha : 0 < a)
    (hb : b 0 a = leading a) (hγ : AdmissibleAt f γ b N a) :
    contourCoefficient b γ a t (n+1) -
      contourCoefficient (withoutTop b (n+1)) γ a t (n+1) =
      (b (n+1) a:ℂ) * ((2*(Real.pi:ℂ)*I)⁻¹ *
        ∫ v in (0:ℝ)..1, Complex.exp (((2*t:ℝ):ℂ)*γ a v) *
          shiftResponse (b 0 a) (γ a v) 0 0 * deriv (γ a) v) := by
  let c := withoutTop b (n+1)
  have h0 : c 0 a = b 0 a := by simp [c,withoutTop]
  have hc : AdmissibleAt f γ c N a := by
    unfold AdmissibleAt at hγ ⊢
    rw [h0]
    exact hγ
  have hp : ∀ k<n+1,b k=c k := by
    intro k hk
    simp [c,withoutTop,ne_of_lt hk]
  have hsum (d : Profiles) (hd : d 0 a=leading a) (hg : AdmissibleAt f γ d N a)
      (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      Summable (topTerm d a (γ a v) (n+1) 0 0) := by
    have h := admissible_insertion_summable d f γ N a ha hd hg v hv (n+1) (n+1) 0 0
    simpa only [Nat.sub_self,resolvent_zero,topTerm] using h
  have hi := metric_contour_integrable b f γ N (n+1) a t ha hb hγ
  have hj := metric_contour_integrable c f γ N (n+1) a t ha (h0.trans hb) hc
  change (2*(Real.pi:ℂ)*I)⁻¹ * (∫ v in (0:ℝ)..1,
      Complex.exp (((2*t:ℝ):ℂ)*γ a v)*resolventJet b a (γ a v) (n+1) 0 0*deriv (γ a) v) -
    (2*(Real.pi:ℂ)*I)⁻¹ * (∫ v in (0:ℝ)..1,
      Complex.exp (((2*t:ℝ):ℂ)*γ a v)*resolventJet c a (γ a v) (n+1) 0 0*deriv (γ a) v) = _
  rw [← mul_sub, ← intervalIntegral.integral_sub hi hj]
  have he : (∫ v in (0:ℝ)..1,
    Complex.exp (((2*t:ℝ):ℂ)*γ a v)*resolventJet b a (γ a v) (n+1) 0 0*deriv (γ a) v -
    Complex.exp (((2*t:ℝ):ℂ)*γ a v)*resolventJet c a (γ a v) (n+1) 0 0*deriv (γ a) v) =
    ∫ v in (0:ℝ)..1, (b (n+1) a:ℂ) *
      (Complex.exp (((2*t:ℝ):ℂ)*γ a v)*shiftResponse (b 0 a) (γ a v) 0 0*deriv (γ a) v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hv
    have h := resolvent_top_affine b c a (γ a v) n 0 0 hp
      (hsum b hb hγ v hv') (hsum c (h0.trans hb) hc v hv')
    have hz : c (n+1) a = 0 := by simp [c,withoutTop]
    rw [hz,sub_zero] at h
    dsimp only
    rw [← sub_mul,← mul_sub,h]
    ring
  rw [he,intervalIntegral.integral_const_mul]
  ring

end UniformLanczos.M12MetricDiagonalAffine
#print axioms UniformLanczos.M12MetricDiagonalAffine.metric_diagonal_affine
