import Manuscript15.ReducedScalarCoercivity20261201
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! M15 grav-antipodal-form and parity gaps. Integral inequalities for
actual complex fields with square-integrable weighted densities.
No assumption of the target form inequality. Spectral realization,
closedness and compact embedding are further obligations. -/
noncomputable section
open MeasureTheory Set
namespace Manuscript15.ReducedScalarIntegratedForm20261201
open Manuscript15.ReducedScalarCoercivity20261201

def mass (m : ℝ) (a z : ℝ → ℝ) (F : ℝ → ℂ) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, K m (a t) (z t)*‖F t‖^2

def form (m : ℝ) (a z : ℝ → ℝ) (F Fp : ℝ → ℂ) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, K m (a t) (z t)*‖Fp t‖^2+V m (a t) (z t)*‖F t‖^2

theorem density_gap (m a z c : ℝ) (F Fp : ℂ) (hm : 8 ≤ m)
    (ha : 0 < a) (hz : 0 ≤ z) (hc : c ≤ R m z) :
    c*(K m a z*‖F‖^2) ≤ K m a z*‖Fp‖^2+V m a z*‖F‖^2 := by
  have hK := (K_pos m a z hm ha hz).le
  have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hK (sq_nonneg ‖F‖))
  rw [ratio m a z hm ha hz]
  nlinarith [mul_nonneg hK (sq_nonneg ‖Fp‖)]

theorem integrated_gap (m c T : ℝ) (a z : ℝ → ℝ) (F Fp : ℝ → ℂ)
    (hm : 8 ≤ m) (hT : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 0 < a t)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hc : ∀ t ∈ Icc 0 T, c ≤ R m (z t))
    (hi : IntervalIntegrable (fun t => K m (a t) (z t)*‖F t‖^2) volume 0 T)
    (hj : IntervalIntegrable (fun t => K m (a t) (z t)*‖Fp t‖^2+V m (a t) (z t)*‖F t‖^2) volume 0 T) :
    c*mass m a z F T ≤ form m a z F Fp T := by
  unfold mass form
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hT (hi.const_mul c) hj
  intro t ht
  exact density_gap m (a t) (z t) c (F t) (Fp t) hm (ha t ht) (hz t ht) (hc t ht)

theorem uniform_form_gap (m T : ℝ) (a z : ℝ → ℝ) (F Fp : ℝ → ℂ)
    (hm : 8 ≤ m) (hT : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 0 < a t)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ z t ≤ 1)
    (hi : IntervalIntegrable (fun t => K m (a t) (z t)*‖F t‖^2) volume 0 T)
    (hj : IntervalIntegrable (fun t => K m (a t) (z t)*‖Fp t‖^2+V m (a t) (z t)*‖F t‖^2) volume 0 T) :
    (8/7)*mass m a z F T ≤ form m a z F Fp T := by
  exact integrated_gap m (8/7) T a z F Fp hm hT ha
    (fun t ht => (hz t ht).1)
    (fun t ht => R_uniform m (z t) hm (hz t ht).1 (hz t ht).2) hi hj

theorem even_form_gap (m x T : ℝ) (a z : ℝ → ℝ) (F Fp : ℝ → ℂ)
    (hm : 8 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1) (hT : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 0 < a t)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ z t ≤ 1-x)
    (hi : IntervalIntegrable (fun t => K m (a t) (z t)*‖F t‖^2) volume 0 T)
    (hj : IntervalIntegrable (fun t => K m (a t) (z t)*‖Fp t‖^2+V m (a t) (z t)*‖F t‖^2) volume 0 T) :
    (8*(2+3*x)/(14-9*x))*mass m a z F T ≤ form m a z F Fp T := by
  exact integrated_gap m _ T a z F Fp hm hT ha (fun t ht => (hz t ht).1)
    (fun t ht => (even_gap m (z t) x hm hx hx1 (hz t ht).1 (hz t ht).2).1) hi hj

theorem odd_form_gap (m x T : ℝ) (a z : ℝ → ℝ) (F Fp : ℝ → ℂ)
    (hm : 15 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1) (hT : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 0 < a t)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ z t ≤ 1-x)
    (hi : IntervalIntegrable (fun t => K m (a t) (z t)*‖F t‖^2) volume 0 T)
    (hj : IntervalIntegrable (fun t => K m (a t) (z t)*‖Fp t‖^2+V m (a t) (z t)*‖F t‖^2) volume 0 T) :
    (15*(9+3*x)/(21-9*x))*mass m a z F T ≤ form m a z F Fp T := by
  exact integrated_gap m _ T a z F Fp (by linarith) hT ha (fun t ht => (hz t ht).1)
    (fun t ht => (odd_gap m (z t) x hm hx hx1 (hz t ht).1 (hz t ht).2).1) hi hj

end Manuscript15.ReducedScalarIntegratedForm20261201

#print axioms Manuscript15.ReducedScalarIntegratedForm20261201.density_gap
#print axioms Manuscript15.ReducedScalarIntegratedForm20261201.integrated_gap
#print axioms Manuscript15.ReducedScalarIntegratedForm20261201.uniform_form_gap
#print axioms Manuscript15.ReducedScalarIntegratedForm20261201.even_form_gap
#print axioms Manuscript15.ReducedScalarIntegratedForm20261201.odd_form_gap
