import UniformLanczos.M12FollowupA2

noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.M12FollowupA2
namespace UniformLanczos.M12SuccessorAngular

/-- The angular product equation determines a unique bounded operator
on the original bilateral space, without a choice of inverse convention. -/
theorem angular_quotient_unique (u : Bonds) (V : Op) (t : ℝ) :
    ∃! P : Op, P*(exponential (polarModulus u) t +
      exponential (polarModulus u) (-t)) =
      V*(exponential (polarModulus u) t -
      exponential (polarModulus u) (-t)) := by
  let C : Op := exponential (polarModulus u) t + exponential (polarModulus u) (-t)
  let A : Op := V*(exponential (polarModulus u) t - exponential (polarModulus u) (-t))
  obtain ⟨U,hU⟩ : IsUnit C := modulus_cosh_unit u t
  refine ⟨A * (↑(U⁻¹):Op),?_,?_⟩
  · change (A * (↑(U⁻¹):Op))*C = A
    rw [← hU,mul_assoc,U.inv_val,mul_one]
  · intro Q hQ
    change Q*C = A at hQ
    calc
      Q = Q*(↑U:Op)*(↑(U⁻¹):Op) := by rw [mul_assoc,U.val_inv,mul_one]
      _ = A*(↑(U⁻¹):Op) := by rw [hU,hQ]

/-- The angular operator vanishes at the initial point. -/
theorem angular_initial (u : Bonds) (V P : Op)
    (h : P*(exponential (polarModulus u) 0 + exponential (polarModulus u) (-0)) =
      V*(exponential (polarModulus u) 0 - exponential (polarModulus u) (-0))) :
    P = 0 := by
  have hz : exponential (polarModulus u) 0 = 1 := by
    simp [exponential]
  rw [neg_zero,hz,sub_self,mul_zero,mul_add,mul_one] at h
  have h' : (2:ℕ) • P = 0 := by simpa only [two_nsmul] using h
  have h'' : (2:ℂ) • P = 0 := by simpa using h'
  exact (smul_eq_zero.mp h'').resolve_left (by norm_num)

end UniformLanczos.M12SuccessorAngular
#print axioms UniformLanczos.M12SuccessorAngular.angular_quotient_unique
#print axioms UniformLanczos.M12SuccessorAngular.angular_initial
