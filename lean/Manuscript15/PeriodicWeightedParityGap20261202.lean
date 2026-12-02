import Manuscript15.PeriodicWeightedCoercivity20261202

/-! Actual integrated parity-resolved Rayleigh bounds with the K-weighted
mass on the periodic circle. No eigenfunction assumption is required. -/
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedParityGap20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedCoercivity20261202
open Manuscript15.ReducedScalarCoercivity20261201

variable (T : ℝ) [Fact (0 < T)]

def mass (m : ℝ) (a z : AddCircle T → ℝ) (f : Seq) :=
  ∫ t, K m (a t) (z t)*‖inclusion T f t‖^2 ∂μ T

theorem density_gap (m a z d : ℝ) (F Fp : ℂ)
    (hm : 8 ≤ m) (ha : 0 < a) (hz : 0 ≤ z) (hd : d ≤ R m z) :
    d*(K m a z*‖F‖^2) ≤ K m a z*‖Fp‖^2+V m a z*‖F‖^2 := by
  have hk := (K_pos m a z hm ha hz).le
  have h := mul_le_mul_of_nonneg_right hd (mul_nonneg hk (sq_nonneg (‖F‖)))
  rw [ratio m a z hm ha hz]
  nlinarith [mul_nonneg hk (sq_nonneg (‖Fp‖))]

theorem integrated_gap (m d : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hm : 8 ≤ m) (ha : ∀ t, 0 < a t) (hz : ∀ t, 0 ≤ z t)
    (hd : ∀ t, d ≤ R m (z t))
    (hi : Integrable (fun t => K m (a t) (z t)*‖inclusion T f t‖^2) (μ T))
    (hj : Integrable (weightedDensity T m a z f) (μ T)) :
    d*mass T m a z f ≤ energy T m a z f := by
  unfold mass energy
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul d) hj
  intro t
  exact density_gap m (a t) (z t) d (inclusion T f t)
    (physicalDerivative T f t) hm (ha t) (hz t) (hd t)

theorem uniform_gap (m : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hm : 8 ≤ m) (ha : ∀ t, 0 < a t) (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1)
    (hi : Integrable (fun t => K m (a t) (z t)*‖inclusion T f t‖^2) (μ T))
    (hj : Integrable (weightedDensity T m a z f) (μ T)) :
    (8/7)*mass T m a z f ≤ energy T m a z f :=
  integrated_gap T m _ a z f hm ha (fun t => (hz t).1)
    (fun t => R_uniform m (z t) hm (hz t).1 (hz t).2) hi hj

theorem even_parity_gap (m x : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hm : 8 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1)
    (ha : ∀ t, 0 < a t) (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1-x)
    (hi : Integrable (fun t => K m (a t) (z t)*‖inclusion T f t‖^2) (μ T))
    (hj : Integrable (weightedDensity T m a z f) (μ T)) :
    (8*(2+3*x)/(14-9*x))*mass T m a z f ≤ energy T m a z f :=
  integrated_gap T m _ a z f hm ha (fun t => (hz t).1)
    (fun t => (even_gap m (z t) x hm hx hx1 (hz t).1 (hz t).2).1) hi hj

theorem odd_parity_gap (m x : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hm : 15 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1)
    (ha : ∀ t, 0 < a t) (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1-x)
    (hi : Integrable (fun t => K m (a t) (z t)*‖inclusion T f t‖^2) (μ T))
    (hj : Integrable (weightedDensity T m a z f) (μ T)) :
    (15*(9+3*x)/(21-9*x))*mass T m a z f ≤ energy T m a z f :=
  integrated_gap T m _ a z f (by linarith) ha (fun t => (hz t).1)
    (fun t => (odd_gap m (z t) x hm hx hx1 (hz t).1 (hz t).2).1) hi hj

theorem rayleigh_bound (m d : ℝ) (a z : AddCircle T → ℝ) (f : Seq)
    (hmass : 0 < mass T m a z f)
    (h : d*mass T m a z f ≤ energy T m a z f) :
    d ≤ energy T m a z f / mass T m a z f :=
  (le_div_iff₀ hmass).2 h

end Manuscript15.PeriodicWeightedParityGap20261202
#print axioms Manuscript15.PeriodicWeightedParityGap20261202.density_gap
#print axioms Manuscript15.PeriodicWeightedParityGap20261202.integrated_gap
#print axioms Manuscript15.PeriodicWeightedParityGap20261202.uniform_gap
#print axioms Manuscript15.PeriodicWeightedParityGap20261202.even_parity_gap
#print axioms Manuscript15.PeriodicWeightedParityGap20261202.odd_parity_gap
#print axioms Manuscript15.PeriodicWeightedParityGap20261202.rayleigh_bound
