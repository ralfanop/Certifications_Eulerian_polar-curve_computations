import UniformLanczos.ActualExponentialParity20261202
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open Complex MeasureTheory
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
open EulerianBridge.Saddle.ActualExponentialParity20261202
namespace EulerianBridge.Saddle.ActualGaussianParityIntegral20261202

def gaussianCoeff (s v : ℝ) (N L j : ℕ) (z : ℝ) : ℂ :=
  Complex.exp (-((v*z^2/2:ℝ):ℂ))*(exponentialPolynomial s z N L).coeff j

theorem gaussian_odd (s v : ℝ) (N L j : ℕ) (hj : Odd j) :
    ∀ z : ℝ, gaussianCoeff s v N L j (-z) = -gaussianCoeff s v N L j z := by
  intro z
  unfold gaussianCoeff
  rw [neg_sq,exponential_coeff_parity,hj.neg_one_pow]
  ring

/-- Odd exponential coefficients vanish in the full Gaussian integral. -/
theorem odd_full_integral_zero (s v : ℝ) (N L j : ℕ) (hj : Odd j) :
    (∫ z : ℝ, gaussianCoeff s v N L j z)=0 := by
  have he : (∫ z : ℝ, gaussianCoeff s v N L j (-z)) = ∫ z : ℝ, gaussianCoeff s v N L j z := by
    simpa using MeasureTheory.Measure.integral_comp_smul (volume : Measure ℝ) (gaussianCoeff s v N L j) (-1)
  simp_rw [gaussian_odd s v N L j hj] at he
  rw [integral_neg] at he
  have hz : (2:ℂ) * (∫ z : ℝ, gaussianCoeff s v N L j z) = 0 := by
    linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end EulerianBridge.Saddle.ActualGaussianParityIntegral20261202
#print axioms EulerianBridge.Saddle.ActualGaussianParityIntegral20261202.gaussian_odd
#print axioms EulerianBridge.Saddle.ActualGaussianParityIntegral20261202.odd_full_integral_zero
