import Mathlib

/-! Manuscript 12 section 9.2. The normalized Eulerian row at n=3
has heights (1,4,1)/6 and spacing 1/4. Its apex is measured with
equal physical scales on the axes. No physical interpretation. -/
noncomputable section
namespace M12.AngularIdentity20261129

def omega (t : ℝ) : ℝ := 2 * Real.arctan t

def apexSlope : ℝ := ((4:ℝ)/6-1/6)/(1/4)
def alpha3 : ℝ := 2 * Real.arctan (1/apexSlope)

theorem apexSlope_eq : apexSlope=2 := by norm_num [apexSlope]

theorem alpha3_omega : alpha3=omega (1/2) := by
  rw [alpha3,apexSlope_eq,omega]

theorem omega_half_arctan : omega (1/2)=Real.arctan (4/3) := by
  unfold omega
  rw [two_mul,Real.arctan_add (by norm_num : (1/2:ℝ)*(1/2)<1)]
  congr 1
  norm_num

theorem arctan_four_thirds_arccos :
    Real.arctan (4/3)=Real.arccos (3/5) := by
  rw [Real.arctan_eq_arccos (by norm_num : (0:ℝ) ≤ 4/3)]
  have hs : Real.sqrt (1+(4/3:ℝ)^2)=5/3 := by
    rw [show 1+(4/3:ℝ)^2=(5/3:ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5/3)]
  rw [hs]
  congr 1
  norm_num

theorem alpha3_combined :
    alpha3=omega (1/2) ∧ omega (1/2)=Real.arctan (4/3) ∧
      Real.arctan (4/3)=Real.arccos (3/5) :=
  ⟨alpha3_omega,omega_half_arctan,arctan_four_thirds_arccos⟩

theorem alpha3_cos : Real.cos alpha3=3/5 := by
  rw [alpha3_omega,omega_half_arctan,arctan_four_thirds_arccos,
    Real.cos_arccos (by norm_num) (by norm_num)]

theorem alpha3_tan : Real.tan alpha3=4/3 := by
  rw [alpha3_omega,omega_half_arctan,Real.tan_arctan]

theorem alpha3_plouffe :
    alpha3=2*Real.pi*(Real.arctan (1/2)/Real.pi) := by
  rw [alpha3_omega,omega]
  field_simp [Real.pi_ne_zero]

theorem endpoint_distinct : omega (1/Real.pi)<alpha3 := by
  rw [alpha3_omega,omega,omega]
  have h : (1:ℝ)/Real.pi<1/2 := by
    apply (div_lt_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_three]
  linarith [Real.arctan_strictMono h]


/-- Principal real inverse cotangent, with range (0, π). -/
def arccot (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x

theorem arctan_four_thirds_arccot : Real.arctan (4/3:ℝ) = arccot (3/4) := by
  unfold arccot
  have h := Real.arctan_inv_of_pos (by norm_num : (0:ℝ) < 3/4)
  rw [show (3/4:ℝ)⁻¹ = 4/3 by norm_num] at h
  exact h

theorem arccos_three_fifths_arccot : Real.arccos (3/5:ℝ) = arccot (3/4) :=
  arctan_four_thirds_arccos.symm.trans arctan_four_thirds_arccot

theorem alpha3_combined_arccot :
    alpha3 = omega (1/2) ∧ omega (1/2) = Real.arctan (4/3) ∧
      Real.arctan (4/3) = Real.arccos (3/5) ∧
      Real.arccos (3/5) = arccot (3/4) :=
  ⟨alpha3_omega, omega_half_arctan, arctan_four_thirds_arccos,
    arccos_three_fifths_arccot⟩

end M12.AngularIdentity20261129

#print axioms M12.AngularIdentity20261129.apexSlope_eq
#print axioms M12.AngularIdentity20261129.alpha3_omega
#print axioms M12.AngularIdentity20261129.omega_half_arctan
#print axioms M12.AngularIdentity20261129.arctan_four_thirds_arccos
#print axioms M12.AngularIdentity20261129.alpha3_combined
#print axioms M12.AngularIdentity20261129.alpha3_cos
#print axioms M12.AngularIdentity20261129.alpha3_tan
#print axioms M12.AngularIdentity20261129.alpha3_plouffe
#print axioms M12.AngularIdentity20261129.endpoint_distinct

#print axioms M12.AngularIdentity20261129.arctan_four_thirds_arccot
#print axioms M12.AngularIdentity20261129.arccos_three_fifths_arccot
#print axioms M12.AngularIdentity20261129.alpha3_combined_arccot
