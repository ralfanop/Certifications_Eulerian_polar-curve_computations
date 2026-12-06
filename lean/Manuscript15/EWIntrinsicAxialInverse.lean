import Mathlib
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Manuscript15.EWIntrinsicAxialInverse

theorem slope_complement (p : ℝ) :
    Real.sqrt (1-(p/Real.sqrt (1+p^2))^2) =
      1/Real.sqrt (1+p^2) := by
  have hpos : 0 < 1+p^2 := by positivity
  have hs : 0 < Real.sqrt (1+p^2) := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  have he : 1-(p/Real.sqrt (1+p^2))^2 =
      (1/Real.sqrt (1+p^2))^2 := by
    field_simp [hs.ne'] <;> nlinarith
  rw [he,Real.sqrt_sq (by positivity)]

def axial (a : ℝ) (r : ℝ → ℝ) (l : ℝ) : ℝ :=
  (1/a) * ∫ w in 0..l, Real.sqrt (1-(r w)^2)

theorem axial_inverse (a : ℝ) (ha : 0 < a)
    (L p r : ℝ → ℝ) (hr : Continuous r) (hL0 : L 0=0)
    (hL : ∀ u, HasDerivAt L (a*Real.sqrt (1+p u^2)) u)
    (hslope : ∀ u, r (L u)=p u/Real.sqrt (1+p u^2)) :
    ∀ u, axial a r (L u)=u := by
  let w : ℝ → ℝ := fun x => Real.sqrt (1-(r x)^2)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hU (l : ℝ) : HasDerivAt (axial a r) ((1/a)*w l) l :=
    (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 l)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_mul (1/a)
  have hD (u : ℝ) : HasDerivAt (fun x => axial a r (L x)-x) 0 u := by
    have he : (1/a)*w (L u)*(a*Real.sqrt (1+p u^2))=1 := by
      dsimp [w]
      rw [hslope u,slope_complement]
      have hpos : 0 < Real.sqrt (1+p u^2) := by positivity
      field_simp [ha.ne',hpos.ne']
    have hd := (hU (L u)).comp u (hL u)
    rw [he] at hd
    change HasDerivAt ((fun x : ℝ => axial a r (L x)) - id) 0 u
    simpa only [Function.comp_def, sub_self] using hd.sub (hasDerivAt_id u)
  intro u
  have he := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv) u 0
  have hzero : axial a r (L 0)=0 := by simp [hL0,axial]
  change axial a r (L u)-u=axial a r (L 0)-0 at he
  rw [hzero,sub_zero] at he
  exact sub_eq_zero.mp he

theorem recover_generator_from_intrinsic_integral
    (a : ℝ) (ha : 0 < a) (L p r R m : ℝ → ℝ)
    (hr : Continuous r) (hL0 : L 0=0)
    (hL : ∀ u, HasDerivAt L (a*Real.sqrt (1+p u^2)) u)
    (hslope : ∀ u, r (L u)=p u/Real.sqrt (1+p u^2))
    (hprofile : ∀ u, R (L u)=a*(1+u^2/2*(m u)^2))
    (u : ℝ) (hu : u ≠ 0) (hm : 0 ≤ m u) :
    axial a r (L u)=u ∧
      Real.sqrt (2*(R (L u)-a)/(a*(axial a r (L u))^2))=m u := by
  have hU := axial_inverse a ha L p r hr hL0 hL hslope u
  refine ⟨hU,?_⟩
  rw [hU,hprofile]
  have he : 2*(a*(1+u^2/2*(m u)^2)-a)/(a*u^2)=(m u)^2 := by
    field_simp [ha.ne',hu] <;> ring
  rw [he,Real.sqrt_sq hm]

end Manuscript15.EWIntrinsicAxialInverse

#print axioms Manuscript15.EWIntrinsicAxialInverse.slope_complement
#print axioms Manuscript15.EWIntrinsicAxialInverse.axial_inverse
#print axioms Manuscript15.EWIntrinsicAxialInverse.recover_generator_from_intrinsic_integral
