import UniformLanczos.ActualGaussianParityIntegral20261202
import Bridge.Saddle.Gauss

noncomputable section
open Complex Polynomial Finset MeasureTheory
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
namespace EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203

def rawPhase (s : ℝ) (N : ℕ) : ℂ[X] :=
  ∑ j ∈ range (N+1), C (if j=0 then 0 else ac (j+2) s)*X^j

theorem raw_coefficient (s : ℝ) (N j : ℕ) :
    (rawPhase s N).coeff j = if j<N+1 then (if j=0 then 0 else ac (j+2) s) else 0 := by
  classical
  unfold rawPhase
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j<N+1
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot (mem_range.mpr hj)).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : j≠i := by have := mem_range.mp hi; omega
    simp [hn,Ne.symm hn]

theorem perturbation_scaling (s z : ℝ) (N j : ℕ) :
    (phasePerturbation s z (N+1)).coeff j =
      (rawPhase s N).coeff j*((z:ℂ)*I)^(j+2) := by
  rw [raw_coefficient]
  by_cases hj : j=0
  · subst j
    simp [phasePerturbation]
  · simp only [phasePerturbation,Polynomial.coeff_sub,Polynomial.coeff_C,if_neg hj,sub_zero]
    rw [phase_coeff]
    by_cases h : j<N+1
    · simp [h,bz]
    · simp [h]

theorem power_coefficient_scaling (s z : ℝ) (N m j : ℕ) :
    (phasePerturbation s z (N+1)^m).coeff j =
      ((rawPhase s N)^m).coeff j*((z:ℂ)*I)^(j+2*m) := by
  induction m generalizing j with
  | zero =>
    by_cases hj : j=0
    · subst j; simp
    · simp [Polynomial.coeff_one,hj]
  | succ m ih =>
    rw [pow_succ,pow_succ,Polynomial.coeff_mul,Polynomial.coeff_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [ih a.1,perturbation_scaling s z N a.2]
    have he : a.1+2*m+(a.2+2)=j+2*(m+1) := by
      have := Finset.mem_antidiagonal.mp ha
      omega
    rw [← he,pow_add]
    ring

def weightedCoeff (s : ℝ) (N L r j : ℕ) (z : ℝ) : ℂ :=
  ((z:ℂ)*I)^r*(Real.exp (-(κ 2 s*z^2)/2):ℂ)*
    (exponentialPolynomial s z (N+1) L).coeff j

def normalizedCoeff (s : ℝ) (N L r j : ℕ) : ℂ :=
  ∑ m ∈ range L,(m.factorial:ℂ)⁻¹*((rawPhase s N)^m).coeff j*
    μ (κ 2 s) (r+j+2*m)

theorem weighted_coeff_sum (s z : ℝ) (N L r j : ℕ) :
    weightedCoeff s N L r j z =
      ∑ m ∈ range L, ((m.factorial:ℂ)⁻¹*((rawPhase s N)^m).coeff j)*
        (((z:ℂ)*I)^(r+j+2*m)*(Real.exp (-(κ 2 s*z^2)/2):ℂ)) := by
  unfold weightedCoeff exponentialPolynomial
  rw [Polynomial.finset_sum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul,power_coefficient_scaling,pow_add ((z:ℂ)*I) (r+j) (2*m),
    pow_add ((z:ℂ)*I) r j]
  rw [pow_add ((z:ℂ)*I) j (2*m)]
  ring

theorem weighted_coefficient_integrable (s : ℝ) (N L r j : ℕ) :
    Integrable (weightedCoeff s N L r j) := by
  have he : weightedCoeff s N L r j = fun z : ℝ =>
      ∑ m ∈ range L, ((m.factorial:ℂ)⁻¹*((rawPhase s N)^m).coeff j)*
        (((z:ℂ)*I)^(r+j+2*m)*(Real.exp (-(κ 2 s*z^2)/2):ℂ)) := by
    funext z
    exact weighted_coeff_sum s z N L r j
  rw [he]
  exact integrable_finset_sum _ (fun m _ =>
    (integrable_complex_moment (κ_two_pos s) (r+j+2*m)).const_mul _)

theorem weighted_coefficient_integral (s : ℝ) (N L r j : ℕ) :
    (∫ z : ℝ,weightedCoeff s N L r j z) =
      (Real.sqrt (2*Real.pi/κ 2 s):ℂ)*normalizedCoeff s N L r j := by
  simp_rw [weighted_coeff_sum]
  rw [integral_finset_sum _ (fun m _ =>
    (integrable_complex_moment (κ_two_pos s) (r+j+2*m)).const_mul _)]
  simp_rw [MeasureTheory.integral_const_mul,integral_complex_moment (κ_two_pos s)]
  unfold normalizedCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  ring

theorem normalized_coefficient_parity (s : ℝ) (N L r j : ℕ) (h : Odd (r+j)) :
    normalizedCoeff s N L r j=0 := by
  unfold normalizedCoeff
  apply Finset.sum_eq_zero
  intro m hm
  have ho : Odd (r+j+2*m) := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k+m,by omega⟩
  rw [μ_odd _ _ ho,mul_zero]

end EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
#print axioms EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203.raw_coefficient
#print axioms EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203.perturbation_scaling
#print axioms EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203.power_coefficient_scaling
#print axioms EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203.weighted_coeff_sum
#print axioms EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203.weighted_coefficient_integrable
#print axioms EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203.weighted_coefficient_integral
#print axioms EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203.normalized_coefficient_parity
