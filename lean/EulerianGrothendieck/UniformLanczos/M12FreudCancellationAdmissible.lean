import UniformLanczos.ActualProfileFreudCancellation20261205
import UniformLanczos.M12AdmissibleTopAffine
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.ActualProfileFreudCancellation20261205
open UniformLanczos.ActualProfilePolynomial20261202
open UniformLanczos.ActualContourAffine20261205 UniformLanczos.ActualAffineResponse20261205
open UniformLanczos.M12AdmissibleTopAffine UniformLanczos.M12FullContourIntegrability
namespace UniformLanczos.M12FreudCancellationAdmissible

theorem admissible_freud_factor (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (a : ℝ) (N : ℕ) (ha : 0 < a) (hN : 0 < N)
    (hγ : AdmissibleAt f γ (actualProfile f γ) N a)
    (h0 : actualG f γ (actualProfile f γ) a 0 = quarterResponse (actualProfile f γ 0 a))
    (h1 : (responseContour f γ (actualProfile f γ 0 a) a).re =
      deriv quarterResponse (actualProfile f γ 0 a)) :
    ∃ R : Polynomial ℝ, profilePolynomial (actualProfile f γ) a N *
      spectralPolynomial f γ a N - Polynomial.C a = Polynomial.X^N*R := by
  apply actual_product_factor f γ a N ha hN h0
  intro n hn
  let b := actualProfile f γ
  let c := withoutTop b (n+1)
  have hb : b 0 a=leading a := by
    change profile (actualG f γ) 0 a = _
    rw [profile_zero]
  have hbase : c 0 a=b 0 a := by simp [c,withoutTop]
  have hc : AdmissibleAt f γ c N a := by
    unfold AdmissibleAt at hγ ⊢
    rw [hbase]
    exact hγ
  have hsum (d : Profiles) (hd : d 0 a=leading a) (hg : AdmissibleAt f γ d N a) :
      ∀ v∈uIcc (0:ℝ) 1, Summable (topTerm d a (γ a v) (n+1) 0 (-1)) := by
    intro v hv
    exact admissible_top_term_summable d f γ N (n+1) a ha hd hg v
      (by simpa only [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hv) 0 (-1)
  exact actual_profile_cancellation f γ a n ha
    (hsum b hb hγ) (hsum c (hbase.trans hb) hc)
    (actual_contour_integrable b f γ N (n+1) hn a ha hb hγ)
    (actual_contour_integrable c f γ N (n+1) hn a ha (hbase.trans hb) hc) h0 h1

end UniformLanczos.M12FreudCancellationAdmissible
#print axioms UniformLanczos.M12FreudCancellationAdmissible.admissible_freud_factor
