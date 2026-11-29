import Mathlib

/-!
Exact algebraic comparison of the discriminant -8 modular pair with the
imaginary moduli-space geodesic length in dimension six.
The input length formula is the one stated on slide 17 of Maldacena,
Maloney and McPeak, Eurostrings 2026; slides 86 and 91 specify D = 6.
This module does not derive the gravitational field equations, nor does
it claim invariance of the coefficient under the full modular group.
-/
namespace M12.ModularImaginaryLength
noncomputable section

def z0 : ℂ := Complex.I / (Real.sqrt 2 : ℂ)
def z1 : ℂ := Complex.I * (Real.sqrt 2 : ℂ)

theorem sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)))

theorem z0_sq : z0^2 = -(1/2:ℂ) := by
  rw [z0, div_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem z1_sq : z1^2 = -2 := by
  rw [z1, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem z0_ne_zero : z0 ≠ 0 := by
  exact div_ne_zero Complex.I_ne_zero sqrt_two_ne_zero

theorem modular_product : z0*z1 = -1 := by
  unfold z0 z1
  calc
    Complex.I / (Real.sqrt 2:ℂ) * (Complex.I * (Real.sqrt 2:ℂ)) =
        Complex.I * Complex.I := by
      field_simp [sqrt_two_ne_zero] <;> ring
    _ = -1 := by rw [← pow_two, Complex.I_sq]

theorem modular_inversion : z1 = -1/z0 := by
  apply (eq_div_iff z0_ne_zero).2
  rw [mul_comm, modular_product]

theorem modular_dilation : z1 = 2*z0 := by
  have h : (Real.sqrt 2:ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  unfold z1 z0
  rw [← mul_div_assoc]
  apply (eq_div_iff sqrt_two_ne_zero).2
  calc
    Complex.I * (Real.sqrt 2:ℂ) * (Real.sqrt 2:ℂ) =
        Complex.I * (Real.sqrt 2:ℂ)^2 := by ring
    _ = 2 * Complex.I := by rw [h]; ring

theorem modular_pair_square : z0^2+z1^2 = -(5/2:ℂ) := by
  rw [z0_sq,z1_sq]
  norm_num

theorem modular_coefficient : -(z0^2+z1^2)/4 = (5/8:ℂ) := by
  rw [modular_pair_square]
  norm_num

/-- Symmetry under the modular S-involution alone, not full modular invariance. -/
theorem inversion_symmetric (z : ℂ) (hz : z ≠ 0) :
    (-1/z)^2 + (-1/(-1/z))^2 = z^2 + (-1/z)^2 := by
  have h : (-1:ℂ)/z ≠ 0 := div_ne_zero (by norm_num) hz
  field_simp [hz,h] <;> ring

/-- Full imaginary geodesic length, in the moduli-space normalization of AOP.
The physical formula is an input definition here. -/
def aopLength (d : ℝ) : ℂ :=
  Complex.I * (Real.pi:ℂ) * (Real.sqrt (2*(d-1)/(d-2)):ℂ)

def ell : ℂ := aopLength 6

theorem ell_six : ell = Complex.I*(Real.pi:ℂ)*(Real.sqrt (5/2):ℂ) := by
  unfold ell aopLength
  norm_num

theorem ell_square : ell^2 = (Real.pi:ℂ)^2*(z0^2+z1^2) := by
  have h : (Real.sqrt (5/2):ℂ)^2 = (5/2:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2)]
    norm_num
  rw [ell_six, modular_pair_square, mul_pow,mul_pow,Complex.I_sq,h]
  ring

theorem ell_normalized_square : -(ell/(2*(Real.pi:ℂ)))^2 = (5/8:ℂ) := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : ell/(2*(Real.pi:ℂ)) = Complex.I*(Real.sqrt (5/2):ℂ)/2 := by
    rw [ell_six]
    field_simp [hp] <;> ring
  rw [he,div_pow,mul_pow,Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2)]
  norm_num

theorem half_length_normalization :
    -((ell/2)/(Real.pi:ℂ))^2 = (5/8:ℂ) := by
  rw [div_div, ell_normalized_square]

theorem radical_coefficient :
    ((1/2:ℝ)*Real.sqrt (5/2))^2 = 5/8 := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2)]
  norm_num

theorem modular_length_radical :
    -(ell/(2*(Real.pi:ℂ)))^2 =
      -(z0^2+z1^2)/4 ∧
      -(z0^2+z1^2)/4 = ((((1/2:ℝ)*Real.sqrt (5/2))^2):ℂ) := by
  rw [ell_normalized_square,modular_coefficient]
  constructor
  · rfl
  · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_pow] using
      congrArg Complex.ofReal radical_coefficient.symm

theorem ell_coefficient_real :
    (-(ell/(2*(Real.pi:ℂ)))^2).re = 5/8 := by
  rw [ell_normalized_square]
  norm_num

#print axioms sqrt_two_ne_zero
#print axioms z0_sq
#print axioms z1_sq
#print axioms z0_ne_zero
#print axioms modular_product
#print axioms modular_inversion
#print axioms modular_dilation
#print axioms modular_pair_square
#print axioms modular_coefficient
#print axioms inversion_symmetric
#print axioms ell_six
#print axioms ell_square
#print axioms ell_normalized_square
#print axioms half_length_normalization
#print axioms radical_coefficient
#print axioms modular_length_radical
#print axioms ell_coefficient_real
end
end M12.ModularImaginaryLength
