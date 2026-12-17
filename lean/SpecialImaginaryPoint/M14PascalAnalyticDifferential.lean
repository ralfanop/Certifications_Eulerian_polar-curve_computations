import SpecialImaginaryPoint.EulerianPascalComplexPeriod
import SpecialImaginaryPoint.EulerianPascalEllipticPeriod
import SpecialImaginaryPoint.M14RelativeZetaInfinite

/-! Actual analytic Picard–Fuchs equation for the manuscript Gauss
period. Use the established coefficient recurrence and the classical
locally uniform derivative theorem for sums. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.PascalAnalyticDifferential
open Manuscript14PascalComplexPeriod Filter Set
open scoped Topology BigOperators

def firstCoeff (n : ℕ) : ℂ := ((n:ℂ)+1)*coeff (n+1)
def secondCoeff (n : ℕ) : ℂ := ((n:ℂ)+1)*((n:ℂ)+2)*coeff (n+2)
def firstSeries (z : ℂ) : ℂ := ∑' n,firstCoeff n*z^n
def secondSeries (z : ℂ) : ℂ := ∑' n,secondCoeff n*z^n

private theorem geom (r : ℝ) (hr : 0 ≤ r) (h : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^k*r^n) :=
  summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using h)

theorem first_coeff_bound (n : ℕ) : ‖firstCoeff n‖ ≤ (n:ℝ)+1 := by
  unfold firstCoeff
  rw [norm_mul,← Nat.cast_succ,Complex.norm_natCast]
  simpa using mul_le_mul_of_nonneg_left (coeff_norm_le_one (n+1))
    (Nat.cast_nonneg (n+1))

theorem second_coeff_bound (n : ℕ) :
    ‖secondCoeff n‖ ≤ ((n:ℝ)+1)*((n:ℝ)+2) := by
  unfold secondCoeff
  rw [norm_mul,norm_mul,← Nat.cast_succ,Complex.norm_natCast,
    show (n:ℂ)+2=((n+2:ℕ):ℂ) by push_cast; ring,Complex.norm_natCast]
  push_cast
  simpa using mul_le_mul_of_nonneg_left (coeff_norm_le_one (n+2))
    (show 0≤((n:ℝ)+1)*((n:ℝ)+2) by positivity)

private theorem majorant (r : ℝ) (hr : 0 ≤ r) (h : r < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+2)^2*r^n) := by
  have ha := geom r hr h 2
  have hb := (geom r hr h 1).mul_left 4
  have hc := (summable_geometric_of_lt_one hr h).mul_left (4:ℝ)
  convert (ha.add hb).add hc using 1
  funext n
  ring

theorem first_summable (z : ℂ) (hz : ‖z‖<1) :
    Summable (fun n : ℕ=>firstCoeff n*z^n) := by
  apply Summable.of_norm_bounded (majorant ‖z‖ (norm_nonneg z) hz)
  intro n
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) _)
  exact (first_coeff_bound n).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

theorem second_summable (z : ℂ) (hz : ‖z‖<1) :
    Summable (fun n : ℕ=>secondCoeff n*z^n) := by
  apply Summable.of_norm_bounded (majorant ‖z‖ (norm_nonneg z) hz)
  intro n
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) _)
  exact (second_coeff_bound n).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

theorem period_zero : period 0=1 := by
  unfold period
  rw [tsum_eq_single 0]
  · norm_num [coeff,coeffReal]
  · intro n hn
    simp [zero_pow hn]

theorem first_zero : firstSeries 0=1/4 := by
  unfold firstSeries
  rw [tsum_eq_single 0]
  · norm_num [firstCoeff,coeff,coeffReal,Nat.centralBinom]
  · intro n hn
    simp [zero_pow hn]

theorem second_zero : secondSeries 0=9/32 := by
  unfold secondSeries
  rw [tsum_eq_single 0]
  · norm_num [secondCoeff,coeff,coeffReal,Nat.centralBinom,Nat.choose]
  · intro n hn
    simp [zero_pow hn]

private theorem shift_deriv (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ=>a n*w^n)
      (if n=0 then 0 else (n:ℂ)*a n*z^(n-1)) z := by
  cases n with
  | zero => simpa using (hasDerivAt_const z (a 0))
  | succ n =>
    have he := ((hasDerivAt_id z).pow (n+1)).const_mul (a (n+1))
    convert he using 1 <;> simp <;> ring

private theorem shift_summable (f : ℕ → ℂ) (h : Summable f) :
    ∑' n, f n = f 0 + ∑' n, f (n+1) := by
  simpa using (h.sum_add_tsum_nat_add 1).symm

theorem period_hasDerivAt (z : ℂ) (hz : ‖z‖<1) :
    HasDerivAt period (firstSeries z) z := by
  let r : ℝ := (‖z‖+1)/2
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := by dsimp [r]; linarith
  let d (n : ℕ) (w : ℂ) : ℂ := if n=0 then 0 else (n:ℂ)*coeff n*w^(n-1)
  let b (n : ℕ) : ℝ := if n=0 then 0 else ((n:ℝ)+1)^2*r^(n-1)
  have hb : Summable b := by
    apply (summable_nat_add_iff 1).mp
    simpa [b,show ∀ n : ℕ, (n:ℝ)+1+1=(n:ℝ)+2 by intro; ring] using majorant r hr.le hr1
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 r) : ‖d n w‖≤b n := by
    have hw' : ‖w‖≤r := by simpa [Metric.mem_ball,dist_zero_right] using (show dist w 0 < r from hw).le
    cases n with
    | zero => simp [d,b]
    | succ n =>
      simp only [d,b,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,norm_mul,norm_pow,Complex.norm_natCast]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left (coeff_norm_le_one (n+1)) (show 0≤(n:ℝ)+1 by positivity)
      have h2 : ((n:ℝ)+1)*‖coeff (n+1)‖≤((n:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      exact mul_le_mul (show _ ≤ ((n:ℝ)+1+1)^2 by convert h2 using 1 <;> ring) (pow_le_pow_left₀ (norm_nonneg w) hw' _) (by positivity) (by positivity)
  have hzero : (0:ℂ) ∈ Metric.ball 0 r := by simpa using hr
  have hz' : z ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [r]; linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hb Metric.isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected
    (fun n w _=>shift_deriv coeff n w) hbound hzero
    (period_summable 0 (by norm_num)) hz'
  have hs : Summable (fun n => d n z) := by
    apply Summable.of_norm_bounded hb
    intro n
    exact hbound n z hz'
  have he : (∑' n,d n z)=firstSeries z := by
    rw [shift_summable _ hs]
    simp only [d,if_pos rfl,zero_add,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    unfold firstSeries firstCoeff
    push_cast
    rfl
  rw [← he]
  exact hd

theorem first_hasDerivAt (z : ℂ) (hz : ‖z‖<1) :
    HasDerivAt firstSeries (secondSeries z) z := by
  let r : ℝ := (‖z‖+1)/2
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := by dsimp [r]; linarith
  let d (n : ℕ) (w : ℂ) : ℂ := if n=0 then 0 else (n:ℂ)*firstCoeff n*w^(n-1)
  let b (n : ℕ) : ℝ := if n=0 then 0 else ((n:ℝ)+1)^2*r^(n-1)
  have hb : Summable b := by
    apply (summable_nat_add_iff 1).mp
    simpa [b,show ∀ n : ℕ, (n:ℝ)+1+1=(n:ℝ)+2 by intro; ring] using majorant r hr.le hr1
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 r) : ‖d n w‖≤b n := by
    have hw' : ‖w‖≤r := by simpa [dist_zero_right] using (show dist w 0 < r from hw).le
    cases n with
    | zero => simp [d,b]
    | succ n =>
      simp only [d,b,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,norm_mul,norm_pow,Complex.norm_natCast]
      push_cast
      have h1 := first_coeff_bound (n+1)
      push_cast at h1
      have h2 : ((n:ℝ)+1)*‖firstCoeff (n+1)‖≤((n:ℝ)+2)^2 := by
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤(n:ℝ)+1 by positivity)]
      exact mul_le_mul (show _ ≤ ((n:ℝ)+1+1)^2 by convert h2 using 1 <;> ring) (pow_le_pow_left₀ (norm_nonneg w) hw' _) (by positivity) (by positivity)
  have hzero : (0:ℂ) ∈ Metric.ball 0 r := by simpa using hr
  have hz' : z ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [r]; linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hb Metric.isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected
    (fun n w _=>shift_deriv firstCoeff n w) hbound hzero
    (first_summable 0 (by norm_num)) hz'
  have hs : Summable (fun n => d n z) := by
    apply Summable.of_norm_bounded hb
    intro n
    exact hbound n z hz'
  have he : (∑' n,d n z)=secondSeries z := by
    rw [shift_summable _ hs]
    simp only [d,if_pos rfl,zero_add,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    unfold secondSeries secondCoeff firstCoeff
    apply tsum_congr
    intro n
    push_cast
    ring
  exact he ▸ hd

theorem period_derivative (z : ℂ) (hz : ‖z‖<1) :
    deriv period z=firstSeries z := (period_hasDerivAt z hz).deriv

theorem period_second (z : ℂ) (hz : ‖z‖<1) :
    deriv (deriv period) z=secondSeries z := by
  have he : deriv period =ᶠ[𝓝 z] firstSeries := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact period_derivative w hw
  exact ((first_hasDerivAt z hz).congr_of_eventuallyEq he).deriv

theorem period_holomorphic : DifferentiableOn ℂ period {z | ‖z‖<1} := by
  intro z hz
  exact (period_hasDerivAt z hz).differentiableAt.differentiableWithinAt

theorem first_holomorphic : DifferentiableOn ℂ firstSeries {z | ‖z‖<1} := by
  intro z hz
  exact (first_hasDerivAt z hz).differentiableAt.differentiableWithinAt

theorem coefficient_ode_zero : firstCoeff 0-coeff 0/4=0 := by
  norm_num [firstCoeff,coeff,coeffReal,Nat.centralBinom]

theorem coefficient_ode_succ (n : ℕ) :
    secondCoeff n+firstCoeff (n+1)-2*firstCoeff n-coeff (n+1)/4
      -(if n=0 then 0 else secondCoeff (n-1))=0 := by
  cases n with
  | zero =>
    unfold secondCoeff firstCoeff
    norm_num [coeff,coeffReal,Nat.centralBinom,Nat.choose]
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    unfold secondCoeff firstCoeff
    push_cast
    have h := picard_fuchs_coeff (n+2)
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
    push_cast at h
    linear_combination h

end Manuscript14.PascalAnalyticDifferential

#print axioms Manuscript14.PascalAnalyticDifferential.firstCoeff
#print axioms Manuscript14.PascalAnalyticDifferential.secondCoeff
#print axioms Manuscript14.PascalAnalyticDifferential.firstSeries
#print axioms Manuscript14.PascalAnalyticDifferential.secondSeries
#print axioms Manuscript14.PascalAnalyticDifferential.first_coeff_bound
#print axioms Manuscript14.PascalAnalyticDifferential.second_coeff_bound
#print axioms Manuscript14.PascalAnalyticDifferential.first_summable
#print axioms Manuscript14.PascalAnalyticDifferential.second_summable
#print axioms Manuscript14.PascalAnalyticDifferential.period_zero
#print axioms Manuscript14.PascalAnalyticDifferential.first_zero
#print axioms Manuscript14.PascalAnalyticDifferential.second_zero
#print axioms Manuscript14.PascalAnalyticDifferential.period_hasDerivAt
#print axioms Manuscript14.PascalAnalyticDifferential.first_hasDerivAt
#print axioms Manuscript14.PascalAnalyticDifferential.period_derivative
#print axioms Manuscript14.PascalAnalyticDifferential.period_second
#print axioms Manuscript14.PascalAnalyticDifferential.period_holomorphic
#print axioms Manuscript14.PascalAnalyticDifferential.first_holomorphic
#print axioms Manuscript14.PascalAnalyticDifferential.coefficient_ode_zero
#print axioms Manuscript14.PascalAnalyticDifferential.coefficient_ode_succ
