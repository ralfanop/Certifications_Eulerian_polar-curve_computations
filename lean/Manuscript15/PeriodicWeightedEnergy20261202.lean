import Manuscript15.PeriodicFourierDerivative20261202
import Manuscript15.ReducedScalarNormEquivalence20261201
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarNormEquivalence20261201

variable (T : ℝ) [Fact (0 < T)]
abbrev μ := @haarAddCircle T inferInstance

theorem square_integrable (f : CircleL2 T) :
    Integrable (fun x : AddCircle T => ‖f x‖^2) (μ T) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

theorem square_integral (f : CircleL2 T) :
    (∫ x : AddCircle T, ‖f x‖^2 ∂μ T) = ‖f‖^2 := by
  have h := L2.integrable_inner (𝕜 := ℂ) f f
  have hh := Complex.reCLM.integral_comp_comm h
  change (∫ x : AddCircle T, (⟪f x,f x⟫_ℂ).re ∂μ T) =
    (∫ x : AddCircle T, ⟪f x,f x⟫_ℂ ∂μ T).re at hh
  have hh' := hh
  rw [← L2.inner_def] at hh'
  calc
    _ = ∫ x : AddCircle T, (⟪f x,f x⟫_ℂ).re ∂μ T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (f x)).symm)
    _ = (⟪f,f⟫_ℂ).re := hh'
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) f

def referenceDensity (f : Seq) (x : AddCircle T) : ℝ :=
  ‖physicalDerivative T f x‖^2+‖inclusion T f x‖^2

def weightedDensity (m : ℝ) (a z : AddCircle T → ℝ) (f : Seq) (x : AddCircle T) :=
  K m (a x) (z x)*‖physicalDerivative T f x‖^2+
  V m (a x) (z x)*‖inclusion T f x‖^2

theorem reference_integrable (f : Seq) : Integrable (referenceDensity T f) (μ T) :=
  (square_integrable T (physicalDerivative T f)).add (square_integrable T (inclusion T f))

theorem reference_integral (f : Seq) :
    (∫ x, referenceDensity T f x ∂μ T) =
      ‖physicalDerivative T f‖^2+‖inclusion T f‖^2 := by
  unfold referenceDensity
  rw [integral_add (square_integrable T _) (square_integrable T _),
    square_integral,square_integral]

theorem weighted_integrable (m amin amax : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : ∀ x, amin ≤ a x ∧ a x ≤ amax)
    (hz : ∀ x, 0 ≤ z x ∧ z x ≤ 1)
    (hmeas : AEStronglyMeasurable (weightedDensity T m a z f) (μ T)) :
    Integrable (weightedDensity T m a z f) (μ T) := by
  apply Integrable.mono' ((reference_integrable T f).const_mul (m*K m amin 0)) hmeas
  filter_upwards with x
  have h := density_equiv m (a x) amin amax (z x)
    (inclusion T f x) (physicalDerivative T f x) hm hmin
    (ha x).1 (ha x).2 (hz x).1 (hz x).2
  have hp := equivalence_constants_positive m amin amax hm hmin ((ha x).1.trans (ha x).2)
  have hn : 0 ≤ weightedDensity T m a z f x :=
    le_trans (mul_nonneg hp.1.le (add_nonneg (sq_nonneg _) (sq_nonneg _))) h.1
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact h.2

theorem weighted_energy_bounds (m amin amax : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : ∀ x, amin ≤ a x ∧ a x ≤ amax)
    (hz : ∀ x, 0 ≤ z x ∧ z x ≤ 1)
    (hmeas : AEStronglyMeasurable (weightedDensity T m a z f) (μ T)) :
    K m amax 1*(‖physicalDerivative T f‖^2+‖inclusion T f‖^2) ≤
      (∫ x, weightedDensity T m a z f x ∂μ T) ∧
    (∫ x, weightedDensity T m a z f x ∂μ T) ≤
      m*K m amin 0*(‖physicalDerivative T f‖^2+‖inclusion T f‖^2) := by
  have hi := weighted_integrable T m amin amax a z f hm hmin ha hz hmeas
  rw [← reference_integral T f,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono ((reference_integrable T f).const_mul _) hi
    intro x
    exact (density_equiv m (a x) amin amax (z x) (inclusion T f x)
      (physicalDerivative T f x) hm hmin (ha x).1 (ha x).2 (hz x).1 (hz x).2).1
  · apply integral_mono hi ((reference_integrable T f).const_mul _)
    intro x
    exact (density_equiv m (a x) amin amax (z x) (inclusion T f x)
      (physicalDerivative T f x) hm hmin (ha x).1 (ha x).2 (hz x).1 (hz x).2).2

end Manuscript15.PeriodicWeightedEnergy20261202
#print axioms Manuscript15.PeriodicWeightedEnergy20261202.square_integrable
#print axioms Manuscript15.PeriodicWeightedEnergy20261202.square_integral
#print axioms Manuscript15.PeriodicWeightedEnergy20261202.reference_integrable
#print axioms Manuscript15.PeriodicWeightedEnergy20261202.reference_integral
#print axioms Manuscript15.PeriodicWeightedEnergy20261202.weighted_integrable
#print axioms Manuscript15.PeriodicWeightedEnergy20261202.weighted_energy_bounds
