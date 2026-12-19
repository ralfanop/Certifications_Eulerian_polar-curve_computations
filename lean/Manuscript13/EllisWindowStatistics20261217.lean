import Manuscript13.EllisPotentialMoments20261217
/-! Dimensionless finite-window mass and second-moment statistics. -/
open MeasureTheory Set
namespace Manuscript13.EllisWindowStatistics20261217
noncomputable section
open Manuscript13.EllisFourier20261124
open Manuscript13.EllisPotentialMoments20261217
def massFraction (t : ℝ) : ℝ := (2/Real.pi)*(t/(1+t^2)+Real.arctan t)
def momentFraction (t : ℝ) : ℝ := (2/Real.pi)*(Real.arctan t-t/(1+t^2))
def tailFraction (t : ℝ) : ℝ := 1-massFraction t
theorem massFraction_zero : massFraction 0=0 := by simp [massFraction]
theorem momentFraction_zero : momentFraction 0=0 := by simp [momentFraction]
theorem massFraction_odd (t : ℝ) : massFraction (-t) = -massFraction t := by
  simp only [massFraction,neg_pow_two,neg_div,Real.arctan_neg]
  ring
theorem momentFraction_odd (t : ℝ) : momentFraction (-t) = -momentFraction t := by
  simp only [momentFraction,neg_pow_two,neg_div,Real.arctan_neg]
  ring
theorem fraction_sum (t : ℝ) : massFraction t+momentFraction t=4/Real.pi*Real.arctan t := by
  unfold massFraction momentFraction
  ring
theorem fraction_difference (t : ℝ) : massFraction t-momentFraction t=4/Real.pi*(t/(1+t^2)) := by
  unfold massFraction momentFraction
  ring
theorem fraction_order (t : ℝ) (ht : 0≤t) : momentFraction t≤ massFraction t := by
  have h := fraction_difference t
  have hp : 0≤4/Real.pi*(t/(1+t^2)) := by positivity
  linarith
theorem fraction_strict_order (t : ℝ) (ht : 0<t) : momentFraction t< massFraction t := by
  have h := fraction_difference t
  have hp : 0<4/Real.pi*(t/(1+t^2)) := by positivity
  linarith
theorem massFraction_one : massFraction 1=1/2+1/Real.pi := by
  unfold massFraction
  rw [Real.arctan_one]
  field_simp [Real.pi_ne_zero] <;> ring
theorem momentFraction_one : momentFraction 1=1/2-1/Real.pi := by
  unfold momentFraction
  rw [Real.arctan_one]
  field_simp [Real.pi_ne_zero] <;> ring
theorem fraction_reciprocal_rational (t : ℝ) (ht : 0<t) :
    (1/t)/(1+(1/t)^2)=t/(1+t^2) := by
  field_simp [ht.ne',show 1+t^2≠0 by positivity] <;> ring
theorem fraction_difference_reciprocal (t : ℝ) (ht : 0<t) :
    massFraction (1/t)-momentFraction (1/t)=massFraction t-momentFraction t := by
  rw [fraction_difference,fraction_difference,fraction_reciprocal_rational t ht]
theorem fraction_difference_upper (t : ℝ) :
    massFraction t-momentFraction t≤2/Real.pi := by
  rw [fraction_difference]
  have h : t/(1+t^2)≤1/2 := (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg (t-1)])
  calc
    _ ≤ (4/Real.pi)*(1/2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring
theorem fraction_difference_peak : massFraction 1-momentFraction 1=2/Real.pi := by
  rw [massFraction_one,momentFraction_one]
  ring
theorem mass_window_scale (a t : ℝ) (ha : 0<a) :
    (∫ x in -(a*t)..(a*t), potential a x)=Real.pi/(2*a)*massFraction t := by
  rw [symmetric_mass a (a*t) ha]
  unfold massFraction
  rw [show a*t/a=t by field_simp [ha.ne']]
  field_simp [ha.ne',Real.pi_ne_zero,show 1+t^2≠0 by positivity,show (a*t)^2+a^2≠0 by positivity] <;> ring
theorem second_window_scale (a t : ℝ) (ha : 0<a) :
    (∫ x in -(a*t)..(a*t), x^2*potential a x)=Real.pi*a/2*momentFraction t := by
  rw [symmetric_second a (a*t) ha]
  unfold momentFraction
  rw [show a*t/a=t by field_simp [ha.ne']]
  field_simp [ha.ne',Real.pi_ne_zero,show 1+t^2≠0 by positivity,show (a*t)^2+a^2≠0 by positivity] <;> ring
theorem window_mass_ratio (a t : ℝ) (ha : 0<a) :
    (∫ x in -(a*t)..(a*t), potential a x)/(Real.pi/(2*a))=massFraction t := by
  rw [mass_window_scale a t ha]
  field_simp [ha.ne',Real.pi_ne_zero]
theorem window_moment_ratio (a t : ℝ) (ha : 0<a) :
    (∫ x in -(a*t)..(a*t), x^2*potential a x)/(Real.pi*a/2)=momentFraction t := by
  rw [second_window_scale a t ha]
  field_simp [ha.ne',Real.pi_ne_zero]
theorem tailFraction_one : tailFraction 1=1/2-1/Real.pi := by
  rw [tailFraction,massFraction_one]
  ring
theorem tailFraction_plus_moment (t : ℝ) :
    tailFraction t+momentFraction t=1-4/Real.pi*(t/(1+t^2)) := by
  unfold tailFraction massFraction momentFraction
  ring
theorem tailFraction_lower (t : ℝ) : 1-2/Real.pi≤tailFraction t+momentFraction t := by
  have h := fraction_difference_upper t
  unfold tailFraction
  linarith
theorem tailFraction_peak_balance : tailFraction 1=momentFraction 1 := by
  rw [tailFraction_one,momentFraction_one]
end
end Manuscript13.EllisWindowStatistics20261217
#print axioms Manuscript13.EllisWindowStatistics20261217.massFraction
#print axioms Manuscript13.EllisWindowStatistics20261217.momentFraction
#print axioms Manuscript13.EllisWindowStatistics20261217.tailFraction
#print axioms Manuscript13.EllisWindowStatistics20261217.massFraction_zero
#print axioms Manuscript13.EllisWindowStatistics20261217.momentFraction_zero
#print axioms Manuscript13.EllisWindowStatistics20261217.massFraction_odd
#print axioms Manuscript13.EllisWindowStatistics20261217.momentFraction_odd
#print axioms Manuscript13.EllisWindowStatistics20261217.fraction_sum
#print axioms Manuscript13.EllisWindowStatistics20261217.fraction_difference
#print axioms Manuscript13.EllisWindowStatistics20261217.fraction_order
#print axioms Manuscript13.EllisWindowStatistics20261217.fraction_strict_order
#print axioms Manuscript13.EllisWindowStatistics20261217.massFraction_one
#print axioms Manuscript13.EllisWindowStatistics20261217.momentFraction_one
#print axioms Manuscript13.EllisWindowStatistics20261217.fraction_reciprocal_rational
#print axioms Manuscript13.EllisWindowStatistics20261217.fraction_difference_reciprocal
#print axioms Manuscript13.EllisWindowStatistics20261217.fraction_difference_upper
#print axioms Manuscript13.EllisWindowStatistics20261217.fraction_difference_peak
#print axioms Manuscript13.EllisWindowStatistics20261217.mass_window_scale
#print axioms Manuscript13.EllisWindowStatistics20261217.second_window_scale
#print axioms Manuscript13.EllisWindowStatistics20261217.window_mass_ratio
#print axioms Manuscript13.EllisWindowStatistics20261217.window_moment_ratio
#print axioms Manuscript13.EllisWindowStatistics20261217.tailFraction_one
#print axioms Manuscript13.EllisWindowStatistics20261217.tailFraction_plus_moment
#print axioms Manuscript13.EllisWindowStatistics20261217.tailFraction_lower
#print axioms Manuscript13.EllisWindowStatistics20261217.tailFraction_peak_balance
