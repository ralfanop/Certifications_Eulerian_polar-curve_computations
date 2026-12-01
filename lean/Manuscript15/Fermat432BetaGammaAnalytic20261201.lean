import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
Analytic Beta factors for the Fermat 432 period formulae of M15 §12.1.
These are actual interval integrals, not numerical interval comparisons.
The substitution from the geometric period contours to these integrals and
the independent modular L-value are separate obligations.
-/

namespace M15BetaGamma

theorem beta_one_sixth_half :
    (∫ x : ℝ in (0 : ℝ)..1,
      (x : ℂ) ^ ((1 : ℂ) / 6 - 1) *
        (1 - (x : ℂ)) ^ ((1 : ℂ) / 2 - 1)) =
      Complex.Gamma (1 / 6) * Complex.Gamma (1 / 2) /
        Complex.Gamma (2 / 3) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div
    ((1 : ℂ) / 6) ((1 : ℂ) / 2)
    (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  rw [show (1 : ℂ) / 6 + 1 / 2 = 2 / 3 by ring] at h
  simpa only [Complex.betaIntegral] using h

theorem beta_one_third_half :
    (∫ x : ℝ in (0 : ℝ)..1,
      (x : ℂ) ^ ((1 : ℂ) / 3 - 1) *
        (1 - (x : ℂ)) ^ ((1 : ℂ) / 2 - 1)) =
      Complex.Gamma (1 / 3) * Complex.Gamma (1 / 2) /
        Complex.Gamma (5 / 6) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div
    ((1 : ℂ) / 3) ((1 : ℂ) / 2)
    (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  rw [show (1 : ℂ) / 3 + 1 / 2 = 5 / 6 by ring] at h
  simpa only [Complex.betaIntegral] using h

theorem beta_one_third_sixth :
    (∫ x : ℝ in (0 : ℝ)..1,
      (x : ℂ) ^ ((1 : ℂ) / 3 - 1) *
        (1 - (x : ℂ)) ^ ((1 : ℂ) / 6 - 1)) =
      Complex.Gamma (1 / 3) * Complex.Gamma (1 / 6) /
        Complex.Gamma (1 / 2) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div
    ((1 : ℂ) / 3) ((1 : ℂ) / 6)
    (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  rw [show (1 : ℂ) / 3 + 1 / 6 = 1 / 2 by ring] at h
  simpa only [Complex.betaIntegral] using h

theorem beta_one_third_third :
    (∫ x : ℝ in (0 : ℝ)..1,
      (x : ℂ) ^ ((1 : ℂ) / 3 - 1) *
        (1 - (x : ℂ)) ^ ((1 : ℂ) / 3 - 1)) =
      Complex.Gamma (1 / 3) ^ 2 / Complex.Gamma (2 / 3) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div
    ((1 : ℂ) / 3) ((1 : ℂ) / 3)
    (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  rw [show (1 : ℂ) / 3 + 1 / 3 = 2 / 3 by ring] at h
  simpa only [Complex.betaIntegral, pow_two] using h

theorem beta_one_sixth_half_integrable :
    IntervalIntegrable (fun x : ℝ =>
      (x : ℂ) ^ ((1 : ℂ) / 6 - 1) *
        (1 - (x : ℂ)) ^ ((1 : ℂ) / 2 - 1))
      MeasureTheory.volume 0 1 :=
  Complex.betaIntegral_convergent
    (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])

theorem beta_one_third_half_integrable :
    IntervalIntegrable (fun x : ℝ =>
      (x : ℂ) ^ ((1 : ℂ) / 3 - 1) *
        (1 - (x : ℂ)) ^ ((1 : ℂ) / 2 - 1))
      MeasureTheory.volume 0 1 :=
  Complex.betaIntegral_convergent
    (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])

theorem beta_one_third_sixth_integrable :
    IntervalIntegrable (fun x : ℝ =>
      (x : ℂ) ^ ((1 : ℂ) / 3 - 1) *
        (1 - (x : ℂ)) ^ ((1 : ℂ) / 6 - 1))
      MeasureTheory.volume 0 1 :=
  Complex.betaIntegral_convergent
    (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])

end M15BetaGamma

#print axioms M15BetaGamma.beta_one_sixth_half
#print axioms M15BetaGamma.beta_one_third_half
#print axioms M15BetaGamma.beta_one_third_sixth
#print axioms M15BetaGamma.beta_one_third_third
#print axioms M15BetaGamma.beta_one_sixth_half_integrable
#print axioms M15BetaGamma.beta_one_third_half_integrable
#print axioms M15BetaGamma.beta_one_third_sixth_integrable
