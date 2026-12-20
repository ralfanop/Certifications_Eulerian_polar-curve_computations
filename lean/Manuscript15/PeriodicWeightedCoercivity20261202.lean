import Manuscript15.PeriodicWeightedEnergy20261202
import Manuscript15.PeriodicPhysicalNorm20261202

noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedCoercivity20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicPhysicalNorm20261202
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarNormEquivalence20261201

variable (T : ℝ) [Fact (0 < T)]

def lower (m amax : ℝ) := K m amax 1 * min 1 (scale T ^ 2)
def upper (m amin : ℝ) := m*K m amin 0 * max 1 (scale T ^ 2)

def energy (m : ℝ) (a z : AddCircle T → ℝ) (f : Seq) :=
  ∫ x, weightedDensity T m a z f x ∂μ T

theorem lower_pos (m amin amax : ℝ) (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : amin ≤ amax) : 0 < lower T m amax :=
  mul_pos (equivalence_constants_positive m amin amax hm hmin ha).1
    (lower_constant_pos T)

theorem upper_pos (m amin amax : ℝ) (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : amin ≤ amax) : 0 < upper T m amin := by
  unfold upper
  exact mul_pos (equivalence_constants_positive m amin amax hm hmin ha).2
    (zero_lt_one.trans_le (le_max_left _ _))

theorem energy_equivalence (m amin amax : ℝ) (a z : AddCircle T → ℝ)
    (f : Seq) (hm : 8 ≤ m) (hmin : 0 < amin) (hA : amin ≤ amax)
    (ha : ∀ x, amin ≤ a x ∧ a x ≤ amax)
    (hz : ∀ x, 0 ≤ z x ∧ z x ≤ 1)
    (hmeas : AEStronglyMeasurable (weightedDensity T m a z f) (μ T)) :
    lower T m amax*‖f‖^2 ≤ energy T m a z f ∧
      energy T m a z f ≤ upper T m amin*‖f‖^2 := by
  have hw := weighted_energy_bounds T m amin amax a z f hm hmin ha hz hmeas
  have hp := physical_energy_equiv T f
  have hc := equivalence_constants_positive m amin amax hm hmin hA
  unfold lower upper energy
  constructor
  · calc
      _ = K m amax 1*(min 1 (scale T ^ 2)*‖f‖^2) := by ring
      _ ≤ K m amax 1*(‖inclusion T f‖^2+‖physicalDerivative T f‖^2) :=
        mul_le_mul_of_nonneg_left hp.1 hc.1.le
      _ ≤ _ := by simpa [add_comm] using hw.1
  · calc
      _ ≤ m*K m amin 0*(‖inclusion T f‖^2+‖physicalDerivative T f‖^2) := by
        simpa [add_comm] using hw.2
      _ ≤ m*K m amin 0*(max 1 (scale T ^ 2)*‖f‖^2) :=
        mul_le_mul_of_nonneg_left hp.2 hc.2.le
      _ = _ := by ring

theorem energy_positive (m amin amax : ℝ) (a z : AddCircle T → ℝ)
    (f : Seq) (hf : f ≠ 0) (hm : 8 ≤ m) (hmin : 0 < amin) (hA : amin ≤ amax)
    (ha : ∀ x, amin ≤ a x ∧ a x ≤ amax)
    (hz : ∀ x, 0 ≤ z x ∧ z x ≤ 1)
    (hmeas : AEStronglyMeasurable (weightedDensity T m a z f) (μ T)) :
    0 < energy T m a z f := by
  have hp := lower_pos T m amin amax hm hmin hA
  have hnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  exact (mul_pos hp (pow_pos hnorm _)).trans_le
    (energy_equivalence T m amin amax a z f hm hmin hA ha hz hmeas).1

end Manuscript15.PeriodicWeightedCoercivity20261202
#print axioms Manuscript15.PeriodicWeightedCoercivity20261202.lower_pos
#print axioms Manuscript15.PeriodicWeightedCoercivity20261202.upper_pos
#print axioms Manuscript15.PeriodicWeightedCoercivity20261202.energy_equivalence
#print axioms Manuscript15.PeriodicWeightedCoercivity20261202.energy_positive
