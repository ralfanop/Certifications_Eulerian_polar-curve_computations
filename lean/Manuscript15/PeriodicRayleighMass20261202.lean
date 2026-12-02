import Manuscript15.PeriodicWeightedParityGap20261202

noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicRayleighMass20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedCoercivity20261202
open Manuscript15.PeriodicWeightedParityGap20261202
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarNormEquivalence20261201

variable (T : ℝ) [Fact (0 < T)]

theorem mass_integrable (m amin amax : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : ∀ t, amin ≤ a t ∧ a t ≤ amax)
    (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1)
    (hk : AEStronglyMeasurable (fun t => K m (a t) (z t)) (μ T)) :
    Integrable (fun t => K m (a t) (z t)*‖inclusion T f t‖^2) (μ T) := by
  apply (square_integrable T (inclusion T f)).bdd_mul hk
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_pos (K_pos m (a t) (z t) hm
    (hmin.trans_le (ha t).1) (hz t).1)]
  exact (K_bounds m (a t) amin amax (z t) hm hmin (ha t).1 (ha t).2
    (hz t).1 (hz t).2).2

theorem mass_bounds (m amin amax : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : ∀ t, amin ≤ a t ∧ a t ≤ amax)
    (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1)
    (hk : AEStronglyMeasurable (fun t => K m (a t) (z t)) (μ T)) :
    K m amax 1*‖inclusion T f‖^2 ≤ mass T m a z f ∧
      mass T m a z f ≤ K m amin 0*‖inclusion T f‖^2 := by
  have hi := mass_integrable T m amin amax a z f hm hmin ha hz hk
  unfold mass
  rw [← square_integral T (inclusion T f),← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono ((square_integrable T (inclusion T f)).const_mul _) hi
    intro t
    exact mul_le_mul_of_nonneg_right
      (K_bounds m (a t) amin amax (z t) hm hmin (ha t).1 (ha t).2
        (hz t).1 (hz t).2).1 (sq_nonneg _)
  · apply integral_mono hi ((square_integrable T (inclusion T f)).const_mul _)
    intro t
    exact mul_le_mul_of_nonneg_right
      (K_bounds m (a t) amin amax (z t) hm hmin (ha t).1 (ha t).2
        (hz t).1 (hz t).2).2 (sq_nonneg _)

theorem mass_positive (m amin amax : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hf : f ≠ 0) (hm : 8 ≤ m) (hmin : 0 < amin) (hA : amin ≤ amax)
    (ha : ∀ t, amin ≤ a t ∧ a t ≤ amax)
    (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1)
    (hk : AEStronglyMeasurable (fun t => K m (a t) (z t)) (μ T)) :
    0 < mass T m a z f := by
  have hne : inclusion T f ≠ 0 := by
    intro h
    apply hf
    apply inclusion_injective T
    simpa using h
  exact (mul_pos (K_pos m amax 1 hm (hmin.trans_le hA) zero_le_one)
    (pow_pos (norm_pos_iff.mpr hne) 2)).trans_le
    (mass_bounds T m amin amax a z f hm hmin ha hz hk).1

theorem rayleigh_uniform_nonzero (m amin amax : ℝ) (a z : AddCircle T → ℝ)
    (f : Seq) (hf : f ≠ 0) (hm : 8 ≤ m) (hmin : 0 < amin) (hA : amin ≤ amax)
    (ha : ∀ t, amin ≤ a t ∧ a t ≤ amax)
    (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1)
    (hk : AEStronglyMeasurable (fun t => K m (a t) (z t)) (μ T))
    (hmeas : AEStronglyMeasurable (weightedDensity T m a z f) (μ T)) :
    8/7 ≤ energy T m a z f / mass T m a z f :=
  rayleigh_bound T m _ a z f (mass_positive T m amin amax a z f hf hm hmin hA ha hz hk)
    (uniform_gap T m a z f hm (fun t => hmin.trans_le (ha t).1) hz
      (mass_integrable T m amin amax a z f hm hmin ha hz hk)
      (weighted_integrable T m amin amax a z f hm hmin ha hz hmeas))

end Manuscript15.PeriodicRayleighMass20261202
#print axioms Manuscript15.PeriodicRayleighMass20261202.mass_integrable
#print axioms Manuscript15.PeriodicRayleighMass20261202.mass_bounds
#print axioms Manuscript15.PeriodicRayleighMass20261202.mass_positive
#print axioms Manuscript15.PeriodicRayleighMass20261202.rayleigh_uniform_nonzero
