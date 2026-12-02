import UniformLanczos.ActualSaddlepointCoefficients20261202

noncomputable section
open Complex Polynomial Finset
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
namespace EulerianBridge.Saddle.ActualPhaseParity20261202

/-- Parity of the actual centered cumulant monomials. -/
theorem bz_parity (n : ℕ) (s z : ℝ) :
    bz n s (-z)=(-1:ℂ)^n*bz n s z := by
  unfold bz
  rw [Complex.ofReal_neg]
  rw [show -(z:ℂ)*I=(-1:ℂ)*((z:ℂ)*I) by ring,mul_pow]
  ring

theorem phase_coefficient_parity (s z : ℝ) (N j : ℕ) :
    (phasePolynomial s (-z) N).coeff j =
      (-1:ℂ)^j*(phasePolynomial s z N).coeff j := by
  rw [phase_coeff,phase_coeff]
  by_cases h : j<N
  · rw [if_pos h,if_pos h,bz_parity,pow_add]
    norm_num
  · simp [h]

theorem perturbation_coefficient_parity (s z : ℝ) (N j : ℕ) :
    (phasePerturbation s (-z) N).coeff j =
      (-1:ℂ)^j*(phasePerturbation s z N).coeff j := by
  by_cases hj : j=0
  · subst j
    simp [phasePerturbation]
  · simp only [phasePerturbation,Polynomial.coeff_sub,Polynomial.coeff_C,
      if_neg hj,sub_zero]
    exact phase_coefficient_parity s z N j

end EulerianBridge.Saddle.ActualPhaseParity20261202
#print axioms EulerianBridge.Saddle.ActualPhaseParity20261202.bz_parity
#print axioms EulerianBridge.Saddle.ActualPhaseParity20261202.phase_coefficient_parity
#print axioms EulerianBridge.Saddle.ActualPhaseParity20261202.perturbation_coefficient_parity
