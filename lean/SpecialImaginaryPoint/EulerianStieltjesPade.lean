import SpecialImaginaryPoint.EulerianCatalanMomentBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! Actual angular Stieltjes integrals and a globally convergent finite
continued fraction, with exact signed error. No convergence assumption
on the Taylor series. -/
namespace M14.EulerianSpin
noncomputable section
open scoped BigOperators
open MeasureTheory Set

def stieltjesDen (s t : ℝ) := 1+s*Real.sin t^2
def weightedIntegrand (s : ℝ) (n : ℕ) (t : ℝ) :=
  Real.sin t^(2*n)*Real.cos t^2/stieltjesDen s t
def weightedResolvent (s : ℝ) (n : ℕ) :=
  (2/Real.pi)*∫ t in (0:ℝ)..Real.pi, weightedIntegrand s n t

theorem stieltjesDen_pos (s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
    0 < stieltjesDen s t := by unfold stieltjesDen; positivity

theorem weightedIntegrand_cont (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    Continuous (weightedIntegrand s n) := by
  unfold weightedIntegrand
  apply Continuous.div (by fun_prop) (by unfold stieltjesDen; fun_prop)
  intro t
  exact (stieltjesDen_pos s hs t).ne'

theorem weightedResolvent_nonneg (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ weightedResolvent s n := by
  unfold weightedResolvent
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
  intro t
  unfold weightedIntegrand
  exact div_nonneg (mul_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _))
    (stieltjesDen_pos s hs t).le

theorem weightedResolvent_recurrence (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    weightedResolvent s n + s*weightedResolvent s (n+1) = catMoment n := by
  have hi : IntervalIntegrable (weightedIntegrand s n) volume 0 Real.pi :=
    (weightedIntegrand_cont s hs n).intervalIntegrable 0 Real.pi
  have hj : IntervalIntegrable (fun t => s*weightedIntegrand s (n+1) t) volume 0 Real.pi :=
    ((weightedIntegrand_cont s hs (n+1)).const_mul s).intervalIntegrable 0 Real.pi
  have h : (∫ t in (0:ℝ)..Real.pi, weightedIntegrand s n t + s*weightedIntegrand s (n+1) t) =
      ∫ t in (0:ℝ)..Real.pi, Real.sin t^(2*n)*Real.cos t^2 := by
    apply intervalIntegral.integral_congr
    intro t _
    change weightedIntegrand s n t + s*weightedIntegrand s (n+1) t = _
    unfold weightedIntegrand stieltjesDen
    rw [show 2*(n+1)=2*n+2 by omega,pow_add]
    have hd := (stieltjesDen_pos s hs t).ne'
    unfold stieltjesDen at hd
    field_simp [hd] <;> ring
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul] at h
  rw [← angularMoment_eq n]
  unfold weightedResolvent angularMoment
  rw [← h]
  ring

theorem weightedResolvent_split (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    weightedResolvent s 0 =
      (∑ k ∈ Finset.range (N+1), (-s)^k*catMoment k) +
      (-s)^(N+1)*weightedResolvent s (N+1) := by
  induction N with
  | zero =>
    simpa [Finset.sum_range_succ] using
      (show weightedResolvent s 0 = catMoment 0 + (-s)*weightedResolvent s 1 by
        linarith [weightedResolvent_recurrence s hs 0])
  | succ N ih =>
    have h := weightedResolvent_recurrence s hs (N+1)
    have he : weightedResolvent s (N+1) =
        catMoment (N+1) - s*weightedResolvent s (N+2) := by linarith
    have hsum := Finset.sum_range_succ (fun k : ℕ => (-s)^k*catMoment k) (N+1)
    rw [ih,he,hsum,pow_succ (-s) (N+1)]
    ring

/-- Tangent and chord inequalities needed for two-sided Jensen bounds. -/
theorem resolvent_tangent (s x m : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    (1+2*s*m-s*x)/(1+s*m)^2 ≤ 1/(1+s*x) := by
  have ha : 0 < 1+s*x := by positivity
  have hb : 0 < (1+s*m)^2 := by positivity
  apply (div_le_div_iff₀ hb ha).2
  nlinarith [sq_nonneg (s*(x-m))]

theorem resolvent_chord (s x : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1/(1+s*x) ≤ 1-s*x/(1+s) := by
  have ha : 0 < 1+s*x := by positivity
  have hb : 0 < 1+s := by positivity
  apply (div_le_iff₀ ha).2
  apply le_of_sub_nonneg
  have hh : 0 ≤ s^2*x*(1-x)/(1+s) := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg s) hx) (sub_nonneg.mpr hx1)) hb.le
  calc
    0 ≤ s^2*x*(1-x)/(1+s) := hh
    _ = (1-s*x/(1+s))*(1+s*x)-1 := by field_simp [hb.ne']; ring

/-- A globally smooth antiderivative of the Poisson kernel. -/
def poissonD (r t : ℝ) := (1-r)^2+4*r*Real.sin t^2
def poissonU (r t : ℝ) := 2*r*Real.sin t*Real.cos t
def poissonV (r t : ℝ) := 1-r+2*r*Real.sin t^2
def poissonPrimitive (r t : ℝ) := t+Real.arctan (poissonU r t/poissonV r t)

theorem poissonD_pos (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (t : ℝ) :
    0 < poissonD r t := by
  unfold poissonD
  have h : 0 < (1-r)^2 := sq_pos_of_pos (by linarith)
  positivity

theorem poissonV_pos (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (t : ℝ) :
    0 < poissonV r t := by
  unfold poissonV
  have h : 0 < 1-r := by linarith
  positivity

theorem poisson_square (r t : ℝ) :
    poissonV r t^2+poissonU r t^2 = poissonD r t := by
  unfold poissonV poissonU poissonD
  linear_combination 4*r^2*Real.sin t^2*(Real.sin_sq_add_cos_sq t)

theorem poisson_derivative (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (poissonPrimitive r) ((1-r^2)/poissonD r t) t := by
  have hu : HasDerivAt (poissonU r)
      (2*r*(Real.cos t^2-Real.sin t^2)) t := by
    unfold poissonU
    convert (((Real.hasDerivAt_sin t).const_mul (2*r)).mul (Real.hasDerivAt_cos t)) using 1 <;> ring
  have hv : HasDerivAt (poissonV r) (4*r*Real.sin t*Real.cos t) t := by
    unfold poissonV
    convert ((((Real.hasDerivAt_sin t).pow 2).const_mul (2*r)).const_add (1-r)) using 1 <;> ring
  have hv0 := (poissonV_pos r hr hr1 t).ne'
  have hd0 := (poissonD_pos r hr hr1 t).ne'
  have hh := (hasDerivAt_id t).add
    ((Real.hasDerivAt_arctan (poissonU r t/poissonV r t)).comp t (hu.div hv hv0))
  convert hh using 1 <;> try rfl
  · have hs : 1+(poissonU r t/poissonV r t)^2 ≠ 0 := by positivity
    have hsum := poisson_square r t
    have hnum : poissonD r t +
        (2*r*(Real.cos t^2-Real.sin t^2)*poissonV r t -
          poissonU r t*(4*r*Real.sin t*Real.cos t)) = 1-r^2 := by
      unfold poissonD poissonV poissonU
      linear_combination (2*r+(-4)*r^2*Real.sin t^2-2*r^2)*(Real.sin_sq_add_cos_sq t)
    calc
      (1-r^2)/poissonD r t =
          1+(2*r*(Real.cos t^2-Real.sin t^2)*poissonV r t -
             poissonU r t*(4*r*Real.sin t*Real.cos t))/poissonD r t := by
        field_simp [hd0]
        linarith
      _ = _ := by
        rw [← hsum]
        field_simp [hv0,hs,show poissonV r t^2+poissonU r t^2 ≠ 0 by rw [hsum]; exact hd0]
        <;> ring

theorem poisson_integral (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∫ t in (0:ℝ)..Real.pi, (1-r^2)/poissonD r t) = Real.pi := by
  have hc : Continuous (fun t : ℝ => (1-r^2)/poissonD r t) := by
    apply Continuous.div continuous_const (by unfold poissonD; fun_prop)
    intro t
    exact (poissonD_pos r hr hr1 t).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => poisson_derivative r hr hr1 t) (hc.intervalIntegrable _ _)]
  simp [poissonPrimitive,poissonU,Real.sin_pi]

theorem poisson_inv_integral (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∫ t in (0:ℝ)..Real.pi, 1/poissonD r t) = Real.pi/(1-r^2) := by
  have h := poisson_integral r hr hr1
  have he : (∫ t in (0:ℝ)..Real.pi, (1-r^2)/poissonD r t) =
      (1-r^2)*(∫ t in (0:ℝ)..Real.pi, 1/poissonD r t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he] at h
  have hn : 1-r^2 ≠ 0 := by nlinarith
  apply (eq_div_iff hn).2
  linarith

/-- Exact evaluation of the actual angular resolvent at the transformed
parameter s = 4r/(1-r)^2. -/
theorem angular_resolvent_exact (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    weightedResolvent (4*r/(1-r)^2) 0 = 1-r := by
  have hn : 1-r ≠ 0 := by linarith
  have hr0 : r ≠ 0 := hr.ne'
  have h1 : Continuous (fun t : ℝ => 1/poissonD r t) := by
    apply Continuous.div continuous_const (by unfold poissonD; fun_prop)
    intro t
    exact (poissonD_pos r hr hr1 t).ne'
  have he : (∫ t in (0:ℝ)..Real.pi, weightedIntegrand (4*r/(1-r)^2) 0 t) =
      ((1-r)^2*(1+r)^2/(4*r))*(Real.pi/(1-r^2)) -
        ((1-r)^2/(4*r))*Real.pi := by
    calc
      _ = ∫ t in (0:ℝ)..Real.pi,
          ((1-r)^2*(1+r)^2/(4*r))*(1/poissonD r t) - ((1-r)^2/(4*r)) := by
        apply intervalIntegral.integral_congr
        intro t _
        change weightedIntegrand (4*r/(1-r)^2) 0 t = _
        have hd := (poissonD_pos r hr hr1 t).ne'
        have hs : stieltjesDen (4*r/(1-r)^2) t = poissonD r t/(1-r)^2 := by
          unfold stieltjesDen poissonD
          field_simp [hn] <;> ring
        unfold weightedIntegrand
        simp only [Nat.mul_zero,pow_zero,one_mul]
        rw [hs]
        have hcos : Real.cos t^2 = 1-Real.sin t^2 := by linarith [Real.sin_sq_add_cos_sq t]
        rw [hcos]
        field_simp [hn,hr0,hd]
        unfold poissonD
        <;> ring
      _ = _ := by
        rw [intervalIntegral.integral_sub
          ((h1.const_mul _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,poisson_inv_integral r hr hr1]
        simp <;> ring
  unfold weightedResolvent
  rw [he]
  have hn2 : 1-r^2 ≠ 0 := by nlinarith
  field_simp [hr0,hn2,Real.pi_ne_zero]
  <;> ring

/-- Finite continued fraction in the transformed coordinate. -/
def padeStep (r x : ℝ) := 1/(1+(r/(1-r)^2)*x)
def padeIter (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => padeStep r (padeIter r n)

theorem padeDen_pos (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    0 < 1-(-r)^(n+2) := by
  have h := abs_pow (-r) (n+2)
  have hlt : r^(n+2) < 1 := pow_lt_one₀ hr.le hr1 (by omega)
  rw [abs_neg,abs_of_pos hr] at h
  have hle := le_abs_self ((-r)^(n+2))
  linarith

theorem padeIter_closed (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    padeIter r n = (1-r)*(1-(-r)^(n+1))/(1-(-r)^(n+2)) := by
  have hn : 1-r ≠ 0 := by linarith
  induction n with
  | zero =>
    simp only [padeIter,pow_one]
    have hd := (padeDen_pos r hr hr1 0).ne'
    norm_num at hd ⊢
    field_simp [hd]
    <;> ring
  | succ n ih =>
    rw [padeIter,ih]
    unfold padeStep
    have hd := (padeDen_pos r hr hr1 n).ne'
    have hd' := (padeDen_pos r hr hr1 (n+1)).ne'
    have hh : 1+r/(1-r)^2*((1-r)*(1-(-r)^(n+1))/(1-(-r)^(n+2))) =
        (1-(-r)^(n+3))/((1-r)*(1-(-r)^(n+2))) := by
      field_simp [hn,hd]
      <;> simp only [pow_succ (-r) (n+2),pow_succ (-r) (n+1)]
      <;> ring
    rw [hh]
    field_simp [hn,hd,hd']
    <;> ring

theorem padeIter_error (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    padeIter r n-(1-r) = (1-r^2)*(-r)^n*r/(1-(-r)^(n+2)) := by
  rw [padeIter_closed r hr hr1 n]
  have hd := (padeDen_pos r hr hr1 n).ne'
  field_simp [hd]
  <;> simp only [pow_succ (-r) (n+1),pow_succ (-r) n]
  <;> ring

theorem pade_even_upper (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (k : ℕ) :
    1-r < padeIter r (2*k) := by
  have h := padeIter_error r hr hr1 (2*k)
  have hpos : 0 < (1-r^2)*(-r)^(2*k)*r/(1-(-r)^(2*k+2)) := by
    have ha : 0 < 1-r^2 := by nlinarith
    have hb := padeDen_pos r hr hr1 (2*k)
    have hp : 0 < (-r)^(2*k) := by
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hr.ne')) _
    exact div_pos (mul_pos (mul_pos ha hp) hr) hb
  linarith

theorem pade_odd_lower (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (k : ℕ) :
    padeIter r (2*k+1) < 1-r := by
  have h := padeIter_error r hr hr1 (2*k+1)
  have hneg : (1-r^2)*(-r)^(2*k+1)*r/(1-(-r)^(2*k+1+2)) < 0 := by
    have ha : 0 < 1-r^2 := by nlinarith
    have hb := padeDen_pos r hr hr1 (2*k+1)
    have hp : 0 < ((-r)^2)^k := pow_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hr.ne')) _
    have hpow : (-r)^(2*k+1) = ((-r)^2)^k*(-r) := by
      rw [pow_succ (-r) (2*k), pow_mul (-r) 2 k]
    rw [hpow]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg hp (neg_neg_of_pos hr))) hr) hb
  linarith

#print axioms stieltjesDen_pos
#print axioms weightedIntegrand_cont
#print axioms weightedResolvent_nonneg
#print axioms weightedResolvent_recurrence
#print axioms weightedResolvent_split
#print axioms resolvent_tangent
#print axioms resolvent_chord
#print axioms poissonD_pos
#print axioms poissonV_pos
#print axioms poisson_square
#print axioms poisson_derivative
#print axioms poisson_integral
#print axioms poisson_inv_integral
#print axioms angular_resolvent_exact
#print axioms padeDen_pos
#print axioms padeIter_closed
#print axioms padeIter_error
#print axioms pade_even_upper
#print axioms pade_odd_lower
end
end M14.EulerianSpin
