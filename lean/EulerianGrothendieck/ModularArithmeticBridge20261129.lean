import EulerianGrothendieck.ModularImaginaryLength20261129
import EulerianGrothendieck.QuadraticLFive20261129

namespace M12.ModularArithmeticBridge
noncomputable section
open M12.ModularImaginaryLength M12.QuadraticLFive

theorem modular_arithmetic_coefficient :
    -(z0^2+z1^2)/4 =
      (((1/2:ℝ)*(Real.log golden/(Lfive 1).re)^2):ℂ) := by
  rw [modular_coefficient]
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_pow] using
    congrArg Complex.ofReal eq403

theorem length_arithmetic_coefficient :
    -(ell/(2*(Real.pi:ℂ)))^2 =
      (((1/2:ℝ)*(Real.log golden/(Lfive 1).re)^2):ℂ) := by
  rw [modular_length_radical.1,modular_arithmetic_coefficient]

/-- Unsquared identity, fixing the positive imaginary branch of the length. -/
theorem length_arithmetic :
    ell = Complex.I*(Real.sqrt 2:ℂ)*(Real.pi:ℂ)*
      (Real.log golden:ℂ)/Lfive 1 := by
  have hlog : Real.log golden ≠ 0 := (Real.log_pos golden_bounds.1).ne'
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5)).ne'
  have hr : Real.sqrt (5/2) = Real.sqrt 2 * Real.sqrt 5 / 2 := by
    have hsq : (Real.sqrt 2 * Real.sqrt 5 / 2)^2 = (5/2:ℝ) := by
      rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
      norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2),
      Real.sqrt_nonneg (5/2), show 0 ≤ Real.sqrt 2 * Real.sqrt 5 / 2 by positivity]
  rw [ell_six,hr,Lfive_one]
  push_cast
  have hlogC : (Real.log golden:ℂ) ≠ 0 := by exact_mod_cast hlog
  have h5C : (Real.sqrt 5:ℂ) ≠ 0 := by exact_mod_cast h5
  field_simp [hlogC,h5C] <;> ring

#print axioms modular_arithmetic_coefficient
#print axioms length_arithmetic_coefficient
#print axioms length_arithmetic
end
end M12.ModularArithmeticBridge
