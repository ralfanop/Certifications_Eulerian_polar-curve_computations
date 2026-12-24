import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
M15, edition 502 pages, Proposition 20.1, p. 476–477.
Only the real scalar normalization is proved here. No Kerr dynamics,
irreducible mass inequality, Dirichlet continuation is assumed proved.
-/
namespace M15.KerrReversibleScalar

noncomputable def spinArgument (F : ℝ) : ℝ :=
  Real.log (1 + F^2) / (2 * Real.log 2)

noncomputable def kerrFraction (F : ℝ) : ℝ :=
  1 - 1 / Real.sqrt (1 + F^2)

noncomputable def principalFactor (s : ℝ) : ℝ := 1 - 1 / (2 : ℝ)^s

-- (2114): exact domain of the Dirichlet-factor argument.
theorem spinArgument_bounds (F : ℝ) (hF : |F| ≤ 1) :
    0 ≤ spinArgument F ∧ spinArgument F ≤ 1 / 2 := by
  have hpos : 0 < 1 + F^2 := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : F^2 ≤ 1 := by
    have habs := abs_le.mp hF
    nlinarith [mul_nonneg (sub_nonneg.mpr habs.2) (show 0 ≤ 1 + F by linarith [habs.1])]
  constructor
  · exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg F])) (by positivity)
  · unfold spinArgument
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)).2
    have hh := (Real.log_le_log_iff hpos (by norm_num : (0 : ℝ) < 2)).2 (by linarith : 1 + F^2 ≤ 2)
    linarith

-- Parameter identity, for all real F, without a finite sampling grid.
theorem power_spinArgument (F : ℝ) :
    (2 : ℝ)^spinArgument F = Real.sqrt (1 + F^2) := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity : 0 < 1 + F^2)]
  congr 1
  unfold spinArgument
  field_simp
  ring

-- (2115): scalar factor identity, not the analytic continuation of L₂/ζ.
theorem fraction_eq_principalFactor (F : ℝ) :
    kerrFraction F = principalFactor (spinArgument F) := by
  unfold kerrFraction principalFactor
  rw [power_spinArgument]

-- (2113): agreement with the complementary Agnesi scalar normalization.
theorem fraction_eq_agnesi (F : ℝ) :
    kerrFraction F = 1 - Real.sqrt (1 / (1 + F^2)) := by
  unfold kerrFraction
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]

-- (2116): extremal scalar specialization.
theorem extremal (F : ℝ) (hF : |F| = 1) :
    spinArgument F = 1/2 ∧
    kerrFraction F = 1 - 1 / Real.sqrt 2 ∧
    principalFactor (1/2) = 1 - 1 / Real.sqrt 2 := by
  have hsq : F^2 = 1 := by
    rw [← sq_abs, hF]
    norm_num
  have hs : spinArgument F = 1/2 := by
    unfold spinArgument
    rw [hsq, show (1:ℝ)+1=2 by norm_num]
    have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
    ring
  have hk : kerrFraction F = 1 - 1 / Real.sqrt 2 := by
    unfold kerrFraction
    rw [hsq, show (1:ℝ)+1=2 by norm_num]
  refine ⟨hs, hk, ?_⟩
  rw [← hs, ← fraction_eq_principalFactor, hk]

-- (2116), integral identity (true interval integral).
theorem extremal_integral :
    (∫ x in (0 : ℝ)..(Real.pi / 4), Real.sin x) =
      1 - 1 / Real.sqrt 2 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp : Real.sqrt 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  nlinarith

-- (2118): conformal expression; Omega(F) = 2 arctan F.
theorem conformal_fraction (F : ℝ) :
    kerrFraction F = 2 * Real.sin (2 * Real.arctan F / 4)^2 := by
  unfold kerrFraction
  rw [← Real.cos_arctan]
  have hh := Real.cos_two_mul (2 * Real.arctan F / 4)
  rw [show 2 * (2 * Real.arctan F / 4) = Real.arctan F by ring] at hh
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.arctan F / 4)]

-- (2119): scalar factor at |z₀| = 1/√2, all real s.
theorem factor_distinguishedMagnitude (s : ℝ) :
    principalFactor s = 1 - (1 / Real.sqrt 2)^(2*s) := by
  unfold principalFactor
  simp only [one_div]
  rw [Real.inv_rpow (by positivity : 0 ≤ Real.sqrt 2),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show (1 / (2:ℝ)) * (2*s) = s by ring]

#print axioms extremal_integral
#print axioms conformal_fraction
#print axioms factor_distinguishedMagnitude
#print axioms spinArgument_bounds
#print axioms power_spinArgument
#print axioms fraction_eq_principalFactor
#print axioms fraction_eq_agnesi
#print axioms extremal

end M15.KerrReversibleScalar
