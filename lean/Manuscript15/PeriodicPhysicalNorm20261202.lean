import Manuscript15.PeriodicFourierDerivative20261202

noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicPhysicalNorm20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202

variable (T : ℝ) [Fact (0 < T)]

def scale : ℝ := 2*Real.pi/T

theorem scale_pos : 0 < scale T := by
  unfold scale
  have ht : 0 < T := Fact.out
  positivity

theorem physical_norm (f : Seq) :
    ‖physicalDerivative T f‖ = scale T*‖angularDerivative T f‖ := by
  change ‖((scale T:ℝ):ℂ) • angularDerivative T f‖ = _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos T)]

theorem physical_norm_sq (f : Seq) :
    ‖physicalDerivative T f‖^2 = scale T ^ 2*‖angularDerivative T f‖^2 := by
  rw [physical_norm,mul_pow]

theorem physical_energy_equiv (f : Seq) :
    min 1 (scale T ^ 2)*‖f‖^2 ≤
      ‖inclusion T f‖^2+‖physicalDerivative T f‖^2 ∧
    ‖inclusion T f‖^2+‖physicalDerivative T f‖^2 ≤
      max 1 (scale T ^ 2)*‖f‖^2 := by
  rw [physical_norm_sq,← spectral_energy_identity T f]
  have hI : 0 ≤ ‖inclusion T f‖^2 := sq_nonneg _
  have hD : 0 ≤ ‖angularDerivative T f‖^2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (scale T ^ 2)) hI
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (scale T ^ 2)) hD
  have h3 := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (scale T ^ 2)) hI
  have h4 := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (scale T ^ 2)) hD
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_add]
    linarith

theorem lower_constant_pos : 0 < min 1 (scale T ^ 2) := by
  exact lt_min zero_lt_one (pow_pos (scale_pos T) _)

theorem physical_energy_zero (f : Seq)
    (h : ‖inclusion T f‖^2+‖physicalDerivative T f‖^2=0) : f=0 := by
  have hle := (physical_energy_equiv T f).1
  rw [h] at hle
  have hs : ‖f‖^2=0 := by
    by_contra hn
    have hp : 0 < ‖f‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
    exact (not_lt_of_ge hle) (mul_pos (lower_constant_pos T) hp)
  have hn : ‖f‖=0 := by nlinarith
  exact norm_eq_zero.mp hn

end Manuscript15.PeriodicPhysicalNorm20261202
#print axioms Manuscript15.PeriodicPhysicalNorm20261202.scale_pos
#print axioms Manuscript15.PeriodicPhysicalNorm20261202.physical_norm
#print axioms Manuscript15.PeriodicPhysicalNorm20261202.physical_norm_sq
#print axioms Manuscript15.PeriodicPhysicalNorm20261202.physical_energy_equiv
#print axioms Manuscript15.PeriodicPhysicalNorm20261202.lower_constant_pos
#print axioms Manuscript15.PeriodicPhysicalNorm20261202.physical_energy_zero
