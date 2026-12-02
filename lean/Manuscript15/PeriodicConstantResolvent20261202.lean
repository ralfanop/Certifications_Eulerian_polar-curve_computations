import Manuscript15.PeriodicConstantInverse20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicConstantResolvent20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicConstantInverse20261202
variable (T : ℝ) [Fact (0 < T)]

theorem symbol_difference (a b : ℝ) (n : ℤ) :
    (symbol b n:ℂ)-(symbol a n:ℂ) = ((b-a:ℝ):ℂ) := by
  unfold symbol
  push_cast
  ring

theorem multiplier_difference (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    multiplier a n-multiplier b n =
      ((b-a:ℝ):ℂ)*multiplier a n*multiplier b n := by
  have hA := symbol_mul_inverse a ha n
  have hB := symbol_mul_inverse b hb n
  rw [← symbol_difference a b n]
  calc
    _ = multiplier a n*((symbol b n:ℂ)*multiplier b n) -
        ((symbol a n:ℂ)*multiplier a n)*multiplier b n := by rw [hA,hB,mul_one,one_mul]
    _ = _ := by ring

theorem inverse_commutes (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (staticInverse T a ha).comp (staticInverse T b hb) =
      (staticInverse T b hb).comp (staticInverse T a ha) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (fourierEquiv T).injective
  ext n
  change fourierEquiv T (staticInverse T a ha (staticInverse T b hb f)) n =
    fourierEquiv T (staticInverse T b hb (staticInverse T a ha f)) n
  simp only [static_inverse_coeff]
  ring

theorem resolvent_identity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    staticInverse T a ha-staticInverse T b hb =
      ((b-a:ℝ):ℂ) • ((staticInverse T a ha).comp (staticInverse T b hb)) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (fourierEquiv T).injective
  ext n
  change fourierEquiv T (staticInverse T a ha f-staticInverse T b hb f) n =
    fourierEquiv T (((b-a:ℝ):ℂ) • staticInverse T a ha (staticInverse T b hb f)) n
  rw [map_sub,map_smul]
  change fourierEquiv T (staticInverse T a ha f) n -
    fourierEquiv T (staticInverse T b hb f) n =
    ((b-a:ℝ):ℂ)*fourierEquiv T (staticInverse T a ha (staticInverse T b hb f)) n
  simp only [static_inverse_coeff]
  rw [← sub_mul,multiplier_difference a b ha hb n]
  ring

end Manuscript15.PeriodicConstantResolvent20261202
#print axioms Manuscript15.PeriodicConstantResolvent20261202.symbol_difference
#print axioms Manuscript15.PeriodicConstantResolvent20261202.multiplier_difference
#print axioms Manuscript15.PeriodicConstantResolvent20261202.inverse_commutes
#print axioms Manuscript15.PeriodicConstantResolvent20261202.resolvent_identity
