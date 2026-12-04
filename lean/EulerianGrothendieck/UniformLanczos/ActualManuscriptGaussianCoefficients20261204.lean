import UniformLanczos.ActualUniformLogDerivative20261203
import UniformLanczos.ActualExponentialJetOrder20261202

noncomputable section
open Complex Polynomial Finset MeasureTheory
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualGaussianExactTruncation20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
namespace EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204

/-- Literal exponent in (ul-saddle-d), with a zero summand at m=0.
The variable of the polynomial is epsilon, not z. -/
def manuscriptPhase (s z : ℝ) (K : ℕ) : ℂ[X] :=
  ∑ m ∈ range (K+1), C (if m=0 then 0 else
    ((κ (m+2) s / ((m+2).factorial:ℝ):ℝ):ℂ)*((z:ℂ)*I)^(m+2))*X^m

theorem manuscript_phase_eq (s z : ℝ) (K : ℕ) :
    manuscriptPhase s z K=phasePerturbation s z (K+1) := by
  -- Coefficientwise identification, including the removed constant.
  ext j
  unfold manuscriptPhase
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [perturbation_scaling s z K j,raw_coefficient]
  by_cases hj : j<K+1
  · rw [if_pos hj,Finset.sum_eq_single j]
    · by_cases hz : j=0
      · simp [hz]
      · simp [hz,ac_eq]
    · intro i hi hne
      simp [Ne.symm hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr hj)).elim
  · rw [if_neg hj,zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : j≠i := by have := Finset.mem_range.mp hi; omega
    simp [hn,Ne.symm hn]

/-- Gaussian-normalized formal expectation, with the exponential
truncated after degree 2k in its Taylor series. This truncation does
not alter the coefficient of epsilon^(2k). -/
def manuscriptD (s : ℝ) (k : ℕ) : ℂ :=
  (∫ z : ℝ, (Real.exp (-(κ 2 s*z^2)/2):ℂ)*
    (∑ m ∈ range (2*k+1), C ((m.factorial:ℂ)⁻¹)*
      manuscriptPhase s z (2*k)^m).coeff (2*k)) /
    (Real.sqrt (2*Real.pi/κ 2 s):ℂ)

def canonicalD (s : ℝ) (k : ℕ) : ℂ :=
  normalizedCoeff s (2*k) (2*k+1) 0 (2*k)

def canonicalA (s : ℝ) (k : ℕ) : ℂ :=
  normalizedCoeff s (2*k+1) (2*k+2) 1 (2*k+1)

theorem manuscript_d_exact (s : ℝ) (k : ℕ) :
    manuscriptD s k=canonicalD s k := by
  unfold manuscriptD canonicalD
  have he : (fun z : ℝ => (Real.exp (-(κ 2 s*z^2)/2):ℂ)*
      (∑ m ∈ range (2*k+1), C ((m.factorial:ℂ)⁻¹)*
        manuscriptPhase s z (2*k)^m).coeff (2*k)) =
      weightedCoeff s (2*k) (2*k+1) 0 (2*k) := by
    funext z
    rw [manuscript_phase_eq]
    simp [weightedCoeff,exponentialPolynomial]
  rw [he,weighted_coefficient_integral]
  have hpos : 0<Real.sqrt (2*Real.pi/κ 2 s) := by
    exact Real.sqrt_pos.mpr (div_pos (by positivity) (κ_two_pos s))
  have hn : (Real.sqrt (2*Real.pi/κ 2 s):ℂ)≠0 := by exact_mod_cast hpos.ne'
  field_simp [hn]

theorem denominator_coefficient (s : ℝ) (N j : ℕ) (hj : j≤N) :
    (denominatorJet s N).coeff j=normalizedCoeff s (2*N+1) (2*N+2) 0 (2*j) := by
  classical
  unfold denominatorJet
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

theorem numerator_coefficient (s : ℝ) (N j : ℕ) (hj : j≤N) :
    (numeratorJet s N).coeff j=normalizedCoeff s (2*N+1) (2*N+2) 1 (2*j+1) := by
  classical
  unfold numeratorJet
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

theorem denominator_canonical (s : ℝ) (N j : ℕ) (hj : j≤N) :
    (denominatorJet s N).coeff j=canonicalD s j := by
  rw [denominator_coefficient s N j hj]
  unfold canonicalD
  have he : 2*j+1+(2*N+2-(2*j+1))=2*N+2 := by omega
  have h := normalized_coeff_stable s (2*j) (2*N+1) (2*j+1)
    (2*N+2-(2*j+1)) 0 (2*j) (by omega) (by omega) (by omega)
  rw [he] at h
  exact h

theorem numerator_canonical (s : ℝ) (N j : ℕ) (hj : j≤N) :
    (numeratorJet s N).coeff j=canonicalA s j := by
  rw [numerator_coefficient s N j hj]
  unfold canonicalA
  have he : 2*j+2+(2*N+2-(2*j+2))=2*N+2 := by omega
  have h := normalized_coeff_stable s (2*j+1) (2*N+1) (2*j+2)
    (2*N+2-(2*j+2)) 1 (2*j+1) (by omega) (by omega) (by omega)
  rw [he] at h
  exact h

theorem canonical_d_zero (s : ℝ) : canonicalD s 0=1 := by
  exact normalized_zero_coefficient s 0 0

end EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204
#print axioms EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204.manuscript_phase_eq
#print axioms EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204.manuscript_d_exact
#print axioms EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204.denominator_coefficient
#print axioms EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204.numerator_coefficient
#print axioms EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204.denominator_canonical
#print axioms EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204.numerator_canonical
#print axioms EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204.canonical_d_zero
