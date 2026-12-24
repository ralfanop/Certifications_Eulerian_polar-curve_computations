import M15_Jost522_Analytic

/-! Analytic Proposition 21.5 on the convergent trace-log determinant.
The link to the true outgoing operator requires a trace-class presentation
and identification with the Jost--Pais determinant. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace M15.Jost522.Fredholm

def H0 (a : ℕ → ℝ) (x : ℝ) := detFromTraces a x
def H1 (a : ℕ → ℝ) (x : ℝ) := -traceSeries a x * H0 a x
def H2 (a : ℕ → ℝ) (x : ℝ) :=
  (traceSeries a x ^ 2 - traceSeries (dCoeff a) x) * H0 a x
def H3 (a : ℕ → ℝ) (x : ℝ) :=
  (-(traceSeries a x)^3 + 3*traceSeries a x*traceSeries (dCoeff a) x -
    traceSeries (dCoeff (dCoeff a)) x) * H0 a x

theorem H0_deriv (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (H0 a) (H1 a x) x :=
  determinant_log_derivative a hb hr hrr hx

theorem H1_deriv (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (H1 a) (H2 a x) x := by
  convert (series_hasDerivAt a hb hr hrr hx).neg.mul (H0_deriv a hb hr hrr hx) using 1
  unfold H1 H2
  ring

theorem H2_deriv (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : (2*R)*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (H2 a) (H3 a x) x := by
  have hrr' : R*r < 1 := by linarith
  have hS := series_hasDerivAt a hb hr hrr' hx
  have hS' := series_hasDerivAt (dCoeff a) (dCoeff_bound a hb) hr hrr hx
  convert ((hS.pow 2).sub hS').mul (H0_deriv a hb hr hrr' hx) using 1
  unfold H1 H3
  ring

-- Raw (rather than normalized) flux difference. It has value -3 at zero.
def F0 (a : ℕ → ℝ) (x : ℝ) := H0 a (-x) - 4*H0 a x
def F1 (a : ℕ → ℝ) (x : ℝ) := -H1 a (-x) - 4*H1 a x
def F2 (a : ℕ → ℝ) (x : ℝ) := H2 a (-x) - 4*H2 a x
def F3 (a : ℕ → ℝ) (x : ℝ) := -H3 a (-x) - 4*H3 a x

theorem F0_deriv (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (F0 a) (F1 a x) x := by
  have hm := H0_deriv a hb hr hrr (x := -x) (by simpa using hx)
  have hp := H0_deriv a hb hr hrr hx
  convert (hm.comp x (hasDerivAt_id x).neg).sub (hp.const_mul 4) using 1
  unfold F1
  ring

theorem F1_deriv (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (F1 a) (F2 a x) x := by
  have hm := H1_deriv a hb hr hrr (x := -x) (by simpa using hx)
  have hp := H1_deriv a hb hr hrr hx
  convert (hm.comp x (hasDerivAt_id x).neg).neg.sub (hp.const_mul 4) using 1
  unfold F2
  ring

theorem F2_deriv (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : (2*R)*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    HasDerivAt (F2 a) (F3 a x) x := by
  have hm := H2_deriv a hb hr hrr (x := -x) (by simpa using hx)
  have hp := H2_deriv a hb hr hrr hx
  convert (hm.comp x (hasDerivAt_id x).neg).sub (hp.const_mul 4) using 1
  unfold F3
  ring

def logD0 (a : ℕ → ℝ) (x : ℝ) := -(F1 a x / F0 a x)
def logD1 (a : ℕ → ℝ) (x : ℝ) := (F1 a x / F0 a x)^2 - F2 a x / F0 a x
def logD2 (a : ℕ → ℝ) (x : ℝ) := -(F3 a x / F0 a x) +
  3*(F1 a x / F0 a x)*(F2 a x / F0 a x) - 2*(F1 a x / F0 a x)^3

theorem mixed_log_derivative (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) :
    logD0 a x = -(deriv (F0 a) x / F0 a x) := by
  rw [(F0_deriv a hb hr hrr hx).deriv]; rfl

theorem logD0_deriv (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : R*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) (hF : F0 a x ≠ 0) :
    HasDerivAt (logD0 a) (logD1 a x) x := by
  convert ((F1_deriv a hb hr hrr hx).div (F0_deriv a hb hr hrr hx) hF).neg using 1
  unfold logD1
  field_simp
  ring

theorem logD1_deriv (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : (2*R)*r < 1)
    {x : ℝ} (hx : ‖x‖ < r) (hF : F0 a x ≠ 0) :
    HasDerivAt (logD1 a) (logD2 a x) x := by
  have hrr' : R*r < 1 := by linarith
  have h0 := F0_deriv a hb hr hrr' hx
  have h1 := F1_deriv a hb hr hrr' hx
  have h2 := F2_deriv a hb hr hrr hx
  convert ((h1.div h0 hF).pow 2).sub (h2.div h0 hF) using 1
  unfold logD2
  field_simp
  ring

theorem F0_zero (a : ℕ → ℝ) : F0 a 0 = -3 := by
  norm_num [F0, H0, determinant_initial]

theorem F1_zero (a : ℕ → ℝ) : F1 a 0 = 5*a 0 := by
  simp [F1,H1,H0,determinant_initial,series_zero]
  ring

theorem F2_zero (a : ℕ → ℝ) : F2 a 0 = -3*(a 0^2-a 1) := by
  simp [F2,H2,H0,determinant_initial,series_zero,dCoeff]
  ring

theorem F3_zero (a : ℕ → ℝ) : F3 a 0 = -5*(-a 0^3+3*a 0*a 1-2*a 2) := by
  simp [F3,H3,H0,determinant_initial,series_zero,dCoeff]
  ring

theorem analytic_apex_coefficients (a : ℕ → ℝ) :
    logD0 a 0 = 5/3*a 0 ∧
    logD1 a 0 - a 1 = Real.tan M15.Apex.alpha3 ^ 2*a 0^2 ∧
    Real.tan M15.Apex.alpha3 ^ 2*a 0^2 = 16/9*a 0^2 ∧
    logD2 a 0 / 2 = 5/3*a 2 + 80/27*a 0^3 := by
  rw [M15.Jost522.apex_tangent]
  unfold logD0 logD1 logD2
  rw [F0_zero, F1_zero, F2_zero, F3_zero]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

-- This theorem identifies the coefficients with ordinary analytic derivatives,
-- not merely formal recursion variables. The last equality uses the 2! Taylor
-- denominator for the third trace coefficient.
theorem proposition_21_5_convergent (a : ℕ → ℝ) {C R r : ℝ}
    (hb : GeometricBound a C R) (hr : 0 < r) (hrr : (2*R)*r < 1) :
    logD0 a 0 = -(deriv (F0 a) 0 / F0 a 0) ∧
    HasDerivAt (logD0 a) (logD1 a 0) 0 ∧
    HasDerivAt (logD1 a) (logD2 a 0) 0 ∧
    logD0 a 0 = 5/3*a 0 ∧
    logD1 a 0 - a 1 = Real.tan M15.Apex.alpha3 ^ 2*a 0^2 ∧
    Real.tan M15.Apex.alpha3 ^ 2*a 0^2 = 16/9*a 0^2 ∧
    logD2 a 0 / 2 = 5/3*a 2 + 80/27*a 0^3 := by
  have hrr' : R*r < 1 := by linarith
  have hx : ‖(0:ℝ)‖ < r := by simpa using hr
  have hn : F0 a 0 ≠ 0 := by rw [F0_zero]; norm_num
  exact ⟨mixed_log_derivative a hb hr hrr' hx,
    logD0_deriv a hb hr hrr' hx hn, logD1_deriv a hb hr hrr hx hn,
    analytic_apex_coefficients a⟩

end M15.Jost522.Fredholm
