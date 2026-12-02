import Manuscript15.PeriodicTrigPolynomialTests20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace BigOperators
namespace Manuscript15.PeriodicTrigDerivativeRepresentative20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicAllWeakTests20261202
open Manuscript15.PeriodicWeakModeTesting20261202
open Manuscript15.PeriodicClassicalFourierModes20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicTrigPolynomialTests20261202
variable (T : ℝ) [Fact (0 < T)]
theorem trig_derivative_ae (s : Finset ℤ) (a : ℤ → ℂ) :
    (trigDerivative T s a : AddCircle T → ℂ) =ᵐ[@haarAddCircle T inferInstance]
      fun x => ∑ n ∈ s, a n * (frequency T n * fourier n x) := by
  unfold trigDerivative
  refine (Lp.coeFn_fun_finsetSum s (fun n => a n • modeDerivative T n)).trans ?_
  classical
  have h : ∀ n ∈ s, (fun x : AddCircle T => (a n • modeDerivative T n) x) =ᵐ[@haarAddCircle T inferInstance]
      (fun x => a n * (frequency T n * fourier n x)) := by
    intro n hn
    filter_upwards [Lp.coeFn_smul (a n) (modeDerivative T n),mode_derivative_ae T n] with x hx hm
    change (a n • modeDerivative T n) x = a n * modeDerivative T n x at hx
    rw [hx,hm]
  have hh := (Filter.eventually_all_finset.mpr h)
  filter_upwards [hh] with x hx
  exact Finset.sum_congr rfl (fun n hn => hx n hn)
theorem trig_weak_unique (s : Finset ℤ) (a : ℤ → ℂ) (v : CircleL2 T)
    (hv : physicalModes T (trigField T s a) v) : v = trigDerivative T s a :=
  physicalModes_unique T _ _ _ hv (trig_weak T s a)
theorem trig_weak_domain (s : Finset ℤ) (a : ℤ → ℂ) :
    spectralH1 T (trigField T s a) :=
  (physicalModes_exists T _).1 ⟨trigDerivative T s a,trig_weak T s a⟩
end Manuscript15.PeriodicTrigDerivativeRepresentative20261202
#print axioms Manuscript15.PeriodicTrigDerivativeRepresentative20261202.trig_derivative_ae
#print axioms Manuscript15.PeriodicTrigDerivativeRepresentative20261202.trig_weak_unique
#print axioms Manuscript15.PeriodicTrigDerivativeRepresentative20261202.trig_weak_domain
