import Manuscript15.PeriodicTrigSecondDerivative20261202
noncomputable section
open MeasureTheory AddCircle ContinuousMap
open scoped ENNReal InnerProductSpace Interval
namespace Manuscript15.PeriodicClassicalTestLifts20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicAllWeakTests20261202
open Manuscript15.PeriodicWeakModeTesting20261202
open Manuscript15.PeriodicClassicalFourierModes20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
variable (T : ℝ) [Fact (0 < T)]
def lift (f : C(AddCircle T, ℂ)) (x : ℝ) : ℂ := f (x : AddCircle T)
def classicalPair (f g : C(AddCircle T, ℂ)) : Prop :=
  ∀ x : ℝ, HasDerivAt (lift T f) (lift T g x) x

theorem lift_periodic (f : C(AddCircle T, ℂ)) (x : ℝ) :
    lift T f (x+T) = lift T f x := by
  unfold lift
  rw [coe_add_period]

theorem lift_continuous (f : C(AddCircle T, ℂ)) : Continuous (lift T f) := by
  unfold lift
  exact f.continuous.comp continuous_quotient_mk'

theorem lift_intervalIntegrable (f : C(AddCircle T, ℂ)) (a b : ℝ) :
    IntervalIntegrable (lift T f) volume a b :=
  (lift_continuous T f).intervalIntegrable _ _

theorem lift_derivative_integral_zero (f g : C(AddCircle T, ℂ)) (h : classicalPair T f g) :
    (∫ x in (0:ℝ)..T, lift T g x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (lift_intervalIntegrable T g 0 T)]
  have hp := lift_periodic T f 0
  rw [zero_add] at hp
  rw [hp,sub_self]
end Manuscript15.PeriodicClassicalTestLifts20261202
#print axioms Manuscript15.PeriodicClassicalTestLifts20261202.lift_periodic
#print axioms Manuscript15.PeriodicClassicalTestLifts20261202.lift_continuous
#print axioms Manuscript15.PeriodicClassicalTestLifts20261202.lift_intervalIntegrable
#print axioms Manuscript15.PeriodicClassicalTestLifts20261202.lift_derivative_integral_zero
