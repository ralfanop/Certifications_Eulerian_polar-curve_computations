import M15_Jost522_Nuclear
import M15_Jost_522
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Convergent power-trace logarithm and its first three mixed logarithmic
coefficients. All real traces are indexed from zero: a 0 = t₁.
No infinite determinant is identified with the actual outgoing differential
operator merely by definition. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace M15.Jost522.Fredholm

def traceSeries (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, a n * x^n

def traceLog (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, a n / (n+1 : ℝ) * x^(n+1)

def dCoeff (a : ℕ → ℝ) (n : ℕ) : ℝ := (n+1 : ℝ) * a (n+1)

def GeometricBound (a : ℕ → ℝ) (C R : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ R ∧ ∀ n, ‖a n‖ ≤ C * R^n

theorem series_summable (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    Summable (fun n => a n * x^n) := by
  rcases hb with ⟨hC,hR,hb⟩
  refine Summable.of_norm_bounded (fun n => C * (R*r)^n)
    ((summable_geometric_of_lt_one (mul_nonneg hR hr.le) hrr).mul_left C) ?_
  intro n
  change ‖a n * x^n‖ ≤ C * (R*r)^n
  rw [norm_mul, norm_pow, mul_pow]
  calc
    _ ≤ (C*R^n)*r^n := by gcongr; exact hb n
    _ = _ := by ring

theorem traceLog_hasDerivAt (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (traceLog a) (traceSeries a x) x := by
  rcases hb with ⟨hC,hR,hb⟩
  have hg (n : ℕ) (y : ℝ) :
      HasDerivAt (fun z : ℝ => a n / (n+1 : ℝ) * z^(n+1)) (a n*y^n) y := by
    convert ((hasDerivAt_id y).pow (n+1)).const_mul (a n / (n+1 : ℝ)) using 1
    push_cast
    field_simp; ring
  have hnorm (n : ℕ) (y : ℝ) (hy : y ∈ Metric.ball (0:ℝ) r) :
      ‖a n * y^n‖ ≤ C*(R*r)^n := by
    have hy' : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    rw [norm_mul, norm_pow, mul_pow]
    calc
      _ ≤ (C*R^n)*r^n := by gcongr; exact hb n
      _ = _ := by ring
  exact hasDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one (mul_nonneg hR hr.le) hrr).mul_left C)
    Metric.isOpen_ball (convex_ball (0:ℝ) r).isPreconnected
    (fun n y _ => hg n y) hnorm
    (by simpa using hr : (0:ℝ) ∈ Metric.ball (0:ℝ) r)
    (by simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℝ))))
    (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

theorem series_zero (a : ℕ → ℝ) : traceSeries a 0 = a 0 := by
  unfold traceSeries
  rw [tsum_eq_single 0]
  · simp
  intro n hn
  simp [zero_pow hn]

theorem log_zero (a : ℕ → ℝ) : traceLog a 0 = 0 := by simp [traceLog]

theorem dCoeff_bound (a : ℕ → ℝ) {C R : ℝ} (hb : GeometricBound a C R) :
    GeometricBound (dCoeff a) (C*R) (2*R) := by
  rcases hb with ⟨hC,hR,hb⟩
  refine ⟨mul_nonneg hC hR, mul_nonneg (by norm_num) hR, ?_⟩
  intro n
  have hn : (n+1 : ℝ) ≤ 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ]
      have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      linarith
  unfold dCoeff
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n+1 : ℝ))]
  calc
    _ ≤ (n+1 : ℝ) * (C * R^(n+1)) := by gcongr; exact hb (n+1)
    _ ≤ 2^n * (C * R^(n+1)) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ]; ring

theorem series_hasDerivAt (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (traceSeries a) (traceSeries (dCoeff a) x) x := by
  rcases hb with ⟨hC,hR,hb⟩
  have hg (n : ℕ) (y : ℝ) :
      HasDerivAt (fun z : ℝ => a (n+1) * z^(n+1)) (dCoeff a n * y^n) y := by
    convert ((hasDerivAt_id y).pow (n+1)).const_mul (a (n+1)) using 1
    unfold dCoeff
    simp only [id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have hu : Summable (fun n : ℕ => C*R*((n+1 : ℝ)*(R*r)^n)) := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := R*r) (by simpa [Real.norm_of_nonneg (mul_nonneg hR hr.le)] using hrr))
    have h0 := summable_geometric_of_lt_one (mul_nonneg hR hr.le) hrr
    refine ((h1.add h0).mul_left (C*R)).congr ?_
    intro n
    simp only [pow_one]
    ring
  have hn (n : ℕ) (y : ℝ) (hy : y ∈ Metric.ball (0:ℝ) r) :
      ‖dCoeff a n * y^n‖ ≤ C*R*((n+1 : ℝ)*(R*r)^n) := by
    have hy' : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    unfold dCoeff
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n+1 : ℝ)), norm_pow]
    calc
      _ ≤ (n+1 : ℝ)*(C*R^(n+1))*r^n := by gcongr; exact hb (n+1)
      _ = _ := by rw [pow_succ, mul_pow]; ring
  have h := hasDerivAt_tsum_of_isPreconnected
      hu Metric.isOpen_ball (convex_ball (0:ℝ) r).isPreconnected
      (fun n y _ => hg n y) hn
      (by simpa using hr : (0:ℝ) ∈ Metric.ball (0:ℝ) r)
      (by simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℝ))) : Summable (fun n : ℕ => a (n+1) * (0:ℝ)^(n+1)))
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have h' := h.const_add (a 0)
  apply h'.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r - ‖x‖ by linarith)] with y hy
  have hy' : ‖y‖ < r := by
    have hh : ‖y-x‖ < r-‖x‖ := by simpa only [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using hy
    have htriangle : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖(y-x)+x‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  unfold traceSeries
  rw [(series_summable a ⟨hC,hR,hb⟩ hr hrr hy').tsum_eq_zero_add]
  simp

-- Actual scalar analytic determinant associated with the convergent trace log.
def detFromTraces (a : ℕ → ℝ) (x : ℝ) : ℝ := Real.exp (-traceLog a x)

theorem determinant_initial (a : ℕ → ℝ) : detFromTraces a 0 = 1 := by
  simp [detFromTraces, log_zero]

theorem determinant_log_derivative (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (detFromTraces a) (-traceSeries a x * detFromTraces a x) x := by
  convert (traceLog_hasDerivAt a hb hr hrr hx).neg.exp using 1
  simp [detFromTraces, mul_comm]

end M15.Jost522.Fredholm
