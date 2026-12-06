import UniformLanczos.Theorem515CanonicalParity20261206
import UniformLanczos.Theorem515HolomorphicCoefficients20261206
import UniformLanczos.ActualLogCoefficientExtraction20261204
import UniformLanczos.ActualManuscriptGaussianCoefficients20261204

noncomputable section
open Set Finset
open EulerianBridge.Saddle
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open EulerianBridge.Saddle.ActualCanonicalTruncation20261204
open EulerianBridge.Saddle.ActualLogCoefficientExtraction20261204
open EulerianBridge.Saddle.ActualLogSeriesTruncation20261204
open EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204
open UniformLanczos.Lemma56
open UniformLanczos.Theorem515CanonicalParity20261206
open UniformLanczos.Theorem515HolomorphicCoefficients20261206

namespace UniformLanczos.Theorem515Final20261206

/-- Assembly of the existing canonical-coefficient, exact Gaussian,
logarithmic extraction, parity and uniform remainder results.
The statement uses the actual potential and the finite-order scale. -/
theorem lemma_5_15 (N : ℕ) (hN : 2 ≤ N) {r : ℝ}
    (hr : r ∈ Ioo 0 (1/2:ℝ)) :
    (∀ q : ℕ, AnalyticOnNhd ℝ (canonicalF q) (Ioo (-(1/2):ℝ) (1/2))) ∧
    (∀ q : ℕ, ∀ x ∈ Ioo (-(1/2):ℝ) (1/2),
      canonicalF q (-x) = -canonicalF q x) ∧
    (∀ x : ℝ, canonicalF 0 x = UL.Ip x) ∧
    (∀ x ∈ Ioo (-(1/2):ℝ) (1/2),
      canonicalF 1 x = deriv (fun y : ℝ => κ 2 (UL.Ip y)) x /
        (2*κ 2 (UL.Ip x))) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ x ∈ Ioo (-(1/2):ℝ) (1/2),
      canonicalF q x = -deriv (ell q (q-1)) x) ∧
    (∀ s : ℝ, ∀ k : ℕ, manuscriptD s k = canonicalD s k) ∧
    (∃ H : ℕ, 4 ≤ H ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, H ≤ M →
      ∀ x ∈ Icc (-r) r,
        |deriv (φM M) x - ∑ j ∈ range N, canonicalF j x*((M:ℝ)⁻¹)^j|
          ≤ C/(M:ℝ)^N) := by
  refine ⟨canonical_real_analytic, fun q x hx => canonical_coeff_odd q hx,
    canonical_f_zero, fun x hx => canonical_f_one_manuscript hx,
    fun q hq x hx => canonical_f_manuscript q hq hx, manuscript_d_exact, ?_⟩
  obtain ⟨H,hH,C,hC,h⟩ := uniform_canonical_derivative hr.2 (N-1) (by omega)
  refine ⟨H,hH,C,hC,?_⟩
  intro M hM x hx
  simpa only [show N-1+1=N by omega] using h M hM x hx

end UniformLanczos.Theorem515Final20261206
#print axioms UniformLanczos.Theorem515Final20261206.lemma_5_15
