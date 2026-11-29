import EulerianGrothendieck.ModularImaginaryLength20261129
import EulerianGrothendieck.QuarticStieltjesLerchReflection20261129

namespace M12.ModularLerchBridge
noncomputable section
open M12.ModularImaginaryLength M12.QuarticStieltjesLerchReflection

/-- The actual Lerch increment estimate, with the imaginary length coefficient
in the specified dimension and normalization. -/
theorem lerch_imaginary_length (n : ℕ) (hn : 0 < n) (s : ℂ)
    (hs : -1 < s.re) :
    ‖lerchApprox (n+1) s-lerchApprox n s‖ ≤
      (-(ell/(2*(Real.pi:ℂ)))^2).re * ‖s*(s+1)‖ / (n:ℝ)^(2+s.re) := by
  rw [ell_coefficient_real, ← radical_coefficient]
  exact lerch_increment_bound_radical n hn s hs

theorem lerch_modular_pair (n : ℕ) (hn : 0 < n) (s : ℂ)
    (hs : -1 < s.re) :
    ‖lerchApprox (n+1) s-lerchApprox n s‖ ≤
      (-(z0^2+z1^2)/4).re * ‖s*(s+1)‖ / (n:ℝ)^(2+s.re) := by
  rw [← modular_length_radical.1]
  exact lerch_imaginary_length n hn s hs

#print axioms lerch_imaginary_length
#print axioms lerch_modular_pair
end
end M12.ModularLerchBridge
