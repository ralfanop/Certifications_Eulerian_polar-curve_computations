import UniformLanczos.ActualLogCoefficientExtraction20261204
import UniformLanczos.ActualCanonicalTruncation20261204
import UniformLanczos.Lemma56

noncomputable section
open Set Finset Polynomial
open EulerianBridge.Saddle
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open EulerianBridge.Saddle.ActualCanonicalTruncation20261204
open EulerianBridge.Saddle.ActualLogCoefficientExtraction20261204
open UniformLanczos.ActualProfilePolynomial20261202
open UniformLanczos.Lemma56
namespace UniformLanczos.Theorem515CanonicalParity20261206

/-- The exact potential derivative is odd. Comparing its two certified
finite expansions and applying the existing coefficient-uniqueness
theorem gives oddness of every literal canonical coefficient. -/
theorem canonical_coeff_odd (q : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)) :
    canonicalF q (-x) = -canonicalF q x := by
  let b : ℝ := (|x|+1/2)/2
  have habs : |x| < 1/2 := abs_lt.mpr hx
  have hb : b < 1/2 := by dsimp [b]; linarith
  have hxb : x ∈ Set.Icc (-b) b := abs_le.mp (by dsimp [b]; linarith)
  have hnb : -x ∈ Set.Icc (-b) b := ⟨by linarith [hxb.2],by linarith [hxb.1]⟩
  let N := q+1
  obtain ⟨H,hH,C,hC,h⟩ := uniform_canonical_derivative hb N (by dsimp [N]; omega)
  let p : ℝ[X] := profilePolynomial
    (fun j (_ : ℝ) => canonicalF j (-x)+canonicalF j x) 0 (N+1)
  have hp : ∀ M : ℕ,H≤M → 1≤M →
      |p.eval ((M:ℝ)⁻¹)| ≤ (2*C)/(M:ℝ)^(N+1) := by
    intro M hM hm
    have h1 := h M hM x hxb
    have h2 := h M hM (-x) hnb
    rw [deriv_φM_odd (by omega : 2≤M)] at h2
    let A := ∑ j ∈ range (N+1),canonicalF j x*((M:ℝ)⁻¹)^j
    let B := ∑ j ∈ range (N+1),canonicalF j (-x)*((M:ℝ)⁻¹)^j
    change |deriv (φM M) x-A|≤_ at h1
    change |-deriv (φM M) x-B|≤_ at h2
    have he : p.eval ((M:ℝ)⁻¹) = B+A := by
      unfold p
      rw [profile_eval]
      simp only [add_mul,Finset.sum_add_distrib]
      rfl
    rw [he,show B+A= -((-deriv (φM M) x-B)+(deriv (φM M) x-A)) by ring,abs_neg]
    calc
      _ ≤ |-deriv (φM M) x-B|+|deriv (φM M) x-A| := abs_add_le _ _
      _ ≤ C/(M:ℝ)^(N+1)+C/(M:ℝ)^(N+1) := add_le_add h2 h1
      _ = _ := by ring
  have hz := asymptotic_polynomial_uniqueness p (N+1) H (2*C) (by positivity)
    hp q (by dsimp [N]; omega)
  unfold p at hz
  rw [profile_coeff,if_pos (by dsimp [N]; omega : q<N+1)] at hz
  linarith

/-- The actual coefficients vanish at the symmetry center, at every
finite order. No symmetry of an auxiliary truncation is assumed. -/
theorem canonical_coeff_zero (q : ℕ) : canonicalF q 0 = 0 := by
  have h := canonical_coeff_odd q (x:=0) (by norm_num)
  rw [neg_zero] at h
  linarith

/-- The literal finite polynomial approximation preserves the odd
symmetry needed for the smooth Freud test function. -/
theorem canonical_truncation_odd (N : ℕ) (h : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)) :
    (∑ j ∈ range N,h^j*canonicalF j (-x)) =
      -(∑ j ∈ range N,h^j*canonicalF j x) := by
  simp_rw [canonical_coeff_odd _ hx,mul_neg]
  rw [Finset.sum_neg_distrib]

end UniformLanczos.Theorem515CanonicalParity20261206
#print axioms UniformLanczos.Theorem515CanonicalParity20261206.canonical_coeff_odd
#print axioms UniformLanczos.Theorem515CanonicalParity20261206.canonical_coeff_zero
#print axioms UniformLanczos.Theorem515CanonicalParity20261206.canonical_truncation_odd
