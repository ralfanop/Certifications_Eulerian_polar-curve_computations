import Mathlib

/-!
Manuscript 14.125, exact source SHA256
81e3d727a107bddc64eadf0d1132a8a06fd9701ffb6934fca7016c40a1783031.
Equations (53), (125), (249), (250).
The outgoing kernel is a concrete complex exponential; the two quartic
limits concern the actual polynomial of Eq. (234), not an assumed limit.
-/
noncomputable section
namespace Manuscript14.ElementaryEquations
open Filter Topology

def outgoingGreen3 (k r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k*r : ℝ) : ℂ)) / ((4*Real.pi*r : ℝ) : ℂ)

theorem outgoingGreen3_im (k r : ℝ) :
    (outgoingGreen3 k r).im = Real.sin (k*r)/(4*Real.pi*r) := by
  unfold outgoingGreen3
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
  simp [Complex.exp_im, Complex.mul_re, Complex.mul_im, div_eq_mul_inv, mul_comm]
  left
  by_cases hr : r = 0
  · simp [hr]
  · field_simp [hr]

/-- Equation (53), for the positive real distance and wave number
specified in Remark 3.7. This is not a holomorphic imaginary-part identity. -/
theorem eq53_green_real (k r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    Real.sin (k*r)/(k*r) = (4*Real.pi/k)*(outgoingGreen3 k r).im := by
  rw [outgoingGreen3_im]
  field_simp [hk.ne',hr.ne',Real.pi_ne_zero] <;> ring

def jacobiAlpha (n : ℕ) : ℝ :=
  ((n:ℝ)+1)/Real.sqrt ((2*(n:ℝ)+1)*(2*(n:ℝ)+3))

/-- Equation (125), including its strict positivity for every n. -/
theorem eq125_jacobi_positive (n : ℕ) : 0 < jacobiAlpha n := by
  unfold jacobiAlpha
  positivity

def quartic (x : ℝ) : ℝ := x^4-x^2/2+1/32

theorem quartic_even (x : ℝ) : quartic (-x) = quartic x := by
  unfold quartic
  ring

theorem quartic_ge_abs (x : ℝ) (hx : 2 ≤ |x|) : |x| ≤ quartic x := by
  have h1 : 0 ≤ |x|-1 := by linarith
  have h2 : 0 ≤ |x|-2 := by linarith
  have h3 : 0 ≤ |x|+2 := by positivity
  have hsq : 4 ≤ x^2 := by
    nlinarith only [mul_nonneg h2 h3, sq_abs x]
  have hlinear : |x| ≤ x^2 := by
    nlinarith only [mul_nonneg (abs_nonneg x) h1, sq_abs x]
  have h4 : 0 ≤ x^2-3/2 := by linarith
  have h5 : x^2 ≤ quartic x := by
    unfold quartic
    nlinarith only [mul_nonneg (sq_nonneg x) h4]
  exact le_trans hlinear h5

/-- Equation (250), positive real end of the actual quartic. -/
theorem eq250_quartic_right : Tendsto quartic atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max (2:ℝ) b)] with x hx
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxb : b ≤ x := le_trans (le_max_right _ _) hx
  have hq := quartic_ge_abs x (by rw [abs_of_nonneg (by linarith : 0 ≤ x)]; exact hx2)
  rw [abs_of_nonneg (by linarith : 0 ≤ x)] at hq
  exact le_trans hxb hq

/-- Equation (249), negative real end of the actual quartic. -/
theorem eq249_quartic_left : Tendsto quartic atBot atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_le_atBot (-max (2:ℝ) b)] with x hx
  have hxm : max (2:ℝ) b ≤ -x := by linarith
  have hx2 : 2 ≤ -x := le_trans (le_max_left _ _) hxm
  have hxb : b ≤ -x := le_trans (le_max_right _ _) hxm
  have hneg : x ≤ 0 := by linarith
  have hq := quartic_ge_abs x (by rw [abs_of_nonpos hneg]; exact hx2)
  rw [abs_of_nonpos hneg] at hq
  exact le_trans hxb hq

#print axioms outgoingGreen3_im
#print axioms eq53_green_real
#print axioms eq125_jacobi_positive
#print axioms quartic_even
#print axioms quartic_ge_abs
#print axioms eq250_quartic_right
#print axioms eq249_quartic_left
end Manuscript14.ElementaryEquations
