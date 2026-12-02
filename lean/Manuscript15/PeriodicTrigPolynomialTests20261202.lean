import Manuscript15.PeriodicClassicalFourierModes20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace BigOperators
namespace Manuscript15.PeriodicTrigPolynomialTests20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicAllWeakTests20261202
open Manuscript15.PeriodicWeakModeTesting20261202
open Manuscript15.PeriodicClassicalFourierModes20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
variable (T : ℝ) [Fact (0 < T)]

def trigField (s : Finset ℤ) (a : ℤ → ℂ) : CircleL2 T :=
  ∑ n ∈ s, a n • mode T n

def trigDerivative (s : Finset ℤ) (a : ℤ → ℂ) : CircleL2 T :=
  ∑ n ∈ s, a n • modeDerivative T n

def trigParam (s : Finset ℤ) (a : ℤ → ℂ) : ↥PeriodicFourierMultiplier20261201.Seq :=
  ∑ n ∈ s, a n • modeParam n

theorem trig_inclusion (s : Finset ℤ) (a : ℤ → ℂ) :
    inclusion T (trigParam s a) = trigField T s a := by
  unfold trigParam trigField
  simp only [map_sum,map_smul,modeParam_field]

theorem trig_derivative (s : Finset ℤ) (a : ℤ → ℂ) :
    physicalDerivative T (trigParam s a) = trigDerivative T s a := by
  unfold trigParam trigDerivative
  simp only [map_sum,map_smul,modeParam_derivative]

theorem trig_weak (s : Finset ℤ) (a : ℤ → ℂ) :
    physicalModes T (trigField T s a) (trigDerivative T s a) :=
  (physicalModes_graph T _ _).2 ⟨trigParam s a,trig_inclusion T s a,trig_derivative T s a⟩

theorem trig_lift_hasDerivAt (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ s, a n * fourier n (t : AddCircle T))
      (∑ n ∈ s, a n * (frequency T n * fourier n (x : AddCircle T))) x := by
  apply HasDerivAt.fun_sum
  intro n hn
  exact (lift_hasDerivAt T n x).const_mul (a n)

theorem trig_field_ae (s : Finset ℤ) (a : ℤ → ℂ) :
    (trigField T s a : AddCircle T → ℂ) =ᵐ[@haarAddCircle T inferInstance]
      fun x => ∑ n ∈ s, a n * fourier n x := by
  unfold trigField
  refine (Lp.coeFn_fun_finsetSum s (fun n => a n • mode T n)).trans ?_
  classical
  have h : ∀ n ∈ s, (fun x : AddCircle T => (a n • mode T n) x) =ᵐ[@haarAddCircle T inferInstance]
      (fun x => a n * fourier n x) := by
    intro n hn
    filter_upwards [Lp.coeFn_smul (a n) (mode T n),mode_ae T n] with x hx hm
    change (a n • mode T n) x = a n * mode T n x at hx
    rw [hx,hm]
  have hh := (Filter.eventually_all_finset.mpr h)
  filter_upwards [hh] with x hx
  exact Finset.sum_congr rfl (fun n hn => hx n hn)

end Manuscript15.PeriodicTrigPolynomialTests20261202
#print axioms Manuscript15.PeriodicTrigPolynomialTests20261202.trig_inclusion
#print axioms Manuscript15.PeriodicTrigPolynomialTests20261202.trig_derivative
#print axioms Manuscript15.PeriodicTrigPolynomialTests20261202.trig_weak
#print axioms Manuscript15.PeriodicTrigPolynomialTests20261202.trig_lift_hasDerivAt
#print axioms Manuscript15.PeriodicTrigPolynomialTests20261202.trig_field_ae
