import Mathlib
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Manuscript15.EWProperCoordinate

-- Definition ew-distance, with p = h_j' (or h_f').
def properDistance (a : ℝ) (p : ℝ → ℝ) (u : ℝ) : ℝ :=
  a * ∫ x in 0..u, Real.sqrt (1+p x^2)

theorem proper_distance_lower (a : ℝ) (ha : 0 < a) (p : ℝ → ℝ)
    (hp : Continuous p) (u v : ℝ) (huv : u ≤ v) :
    a*(v-u) ≤ properDistance a p v-properDistance a p u := by
  let w : ℝ → ℝ := fun x => Real.sqrt (1+p x^2)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hmono : (∫ _ in u..v, (1:ℝ)) ≤ ∫ x in u..v, w x := by
    apply intervalIntegral.integral_mono_on huv
      (continuous_const.intervalIntegrable u v) (hw.intervalIntegrable u v)
    intro x hx
    have h : (1:ℝ) ≤ 1+p x^2 := by nlinarith [sq_nonneg (p x)]
    dsimp [w]
    simpa using Real.sqrt_le_sqrt h
  have hmono' : v-u ≤ ∫ x in u..v, w x := by simpa using hmono
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hw.intervalIntegrable 0 u) (hw.intervalIntegrable u v)
  have hm := mul_le_mul_of_nonneg_left hmono' ha.le
  change a*(v-u) ≤ a*(∫ x in 0..v, w x)-a*(∫ x in 0..u, w x)
  rw [← hadd]
  linarith

theorem proper_distance_bijective (a : ℝ) (ha : 0 < a) (p : ℝ → ℝ)
    (hp : Continuous p) : Function.Bijective (properDistance a p) := by
  have hc : Continuous (properDistance a p) := by
    let w : ℝ → ℝ := fun x => Real.sqrt (1+p x^2)
    have hw : Continuous w := by dsimp [w]; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro x
    have hd := (intervalIntegral.integral_hasDerivAt_right
      (hw.intervalIntegrable 0 x) hw.stronglyMeasurable.stronglyMeasurableAtFilter
      hw.continuousAt).const_mul a
    exact hd.continuousAt
  have hzero : properDistance a p 0=0 := by simp [properDistance]
  constructor
  · apply StrictMono.injective
    intro u v huv
    have hh := proper_distance_lower a ha p hp u v huv.le
    have hpos : 0 < a*(v-u) := by positivity
    linarith
  · intro y
    let b : ℝ := |y|/a+1
    have hb : 0 < b := by dsimp [b]; positivity
    have hprod : a*b=|y|+a := by
      dsimp [b]
      field_simp [ha.ne'] <;> ring
    have hL := proper_distance_lower a ha p hp (-b) 0 (by linarith)
    have hU := proper_distance_lower a ha p hp 0 b hb.le
    rw [hzero] at hL hU
    have hmem : y ∈ Icc (properDistance a p (-b)) (properDistance a p b) := by
      constructor <;> linarith [le_abs_self y,neg_abs_le y]
    obtain ⟨x,hx,hxy⟩ :=
      (intermediate_value_Icc (show -b ≤ b by linarith) hc.continuousOn) hmem
    exact ⟨x,hxy⟩

theorem inverse_proper_distance_bound (a : ℝ) (ha : 0 < a)
    (p : ℝ → ℝ) (hp : Continuous p) (u v : ℝ) :
    a*|v-u| ≤ |properDistance a p v-properDistance a p u| := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact (proper_distance_lower a ha p hp u v huv).trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr hvu)]
    have hh := proper_distance_lower a ha p hp v u hvu
    linarith [neg_abs_le (properDistance a p v-properDistance a p u)]

end Manuscript15.EWProperCoordinate
#print axioms Manuscript15.EWProperCoordinate.proper_distance_lower
#print axioms Manuscript15.EWProperCoordinate.proper_distance_bijective
#print axioms Manuscript15.EWProperCoordinate.inverse_proper_distance_bound
