import Mathlib

/-! M14 Theorem 5.6 and Proposition 5.7, actual Hopf coordinate calculation.
On the regular Hopf chart 0 < theta < pi/2 the round metric is
dtheta² + cos²(theta)dphi0² + sin²(theta)dphi1².
The Fefferman metric is half the pullback by (tau,phi0,phi1) ↦
(tau,phi0-tau,phi1-tau). This module computes the axial Laplacian
and the inverse metric and second-order wave symbol in these coordinates.
Global manifold/chart compatibility and operator domains are separate. -/
noncomputable section
namespace Manuscript14.HopfFeffermanChart
open Matrix

def xi (t : ℝ) := Real.cos (2*t)
def density (t : ℝ) := Real.sin t*Real.cos t

theorem xi_derivative (t : ℝ) :
    HasDerivAt xi (-2*Real.sin (2*t)) t := by
  have hi : HasDerivAt (fun u : ℝ => 2*u) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h := (Real.hasDerivAt_cos (2*t)).comp t hi
  convert h using 1 <;> try rfl <;> ring

theorem xi_second (t : ℝ) : deriv (deriv xi) t = -4*xi t := by
  have he : deriv xi = fun u => -2*Real.sin (2*u) :=
    funext fun u => (xi_derivative u).deriv
  rw [he]
  have hi : HasDerivAt (fun u : ℝ => 2*u) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h := ((Real.hasDerivAt_sin (2*t)).comp t hi).const_mul (-2)
  change deriv (fun u => -2*Real.sin (2*u)) t = -4*xi t
  convert h.deriv using 1 <;> try rfl <;> simp [xi] <;> ring

theorem density_derivative (t : ℝ) :
    HasDerivAt density (Real.cos t^2-Real.sin t^2) t := by
  unfold density
  convert (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t) using 1 <;> ring

theorem density_pos (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi/2) :
    0 < density t := by
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht'⟩)

theorem density_derivative_eq (t : ℝ) : deriv density t = xi t := by
  rw [(density_derivative t).deriv]
  unfold xi
  rw [Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq t]

theorem xi_derivative_square (t : ℝ) :
    deriv xi t^2=4*(1-xi t^2) := by
  rw [(xi_derivative t).deriv]
  unfold xi
  nlinarith [Real.sin_sq_add_cos_sq (2*t)]

theorem xi_radial_laplacian (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi/2) :
    deriv (deriv xi) t+(deriv density t/density t)*deriv xi t = -8*xi t := by
  rw [xi_second,density_derivative_eq,(xi_derivative t).deriv,Real.sin_two_mul]
  have hd := (density_pos t ht ht').ne'
  -- expand the density explicitly and cancel the nonzero factor
  have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])).ne'
  have hc : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht'⟩).ne'
  unfold density at hd ⊢
  field_simp [hs,hc]
  <;> ring

/-- Genuine derivatives of the composed axial function in the regular chart. -/
theorem axial_first (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ) :
    deriv (f ∘ xi) t=deriv f (xi t)*deriv xi t := by
  rw [(xi_derivative t).deriv]
  exact ((hf.differentiable (by norm_num) (xi t)).hasDerivAt.comp t (xi_derivative t)).deriv

theorem axial_second (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ) :
    deriv (deriv (f ∘ xi)) t =
      deriv (deriv f) (xi t)*deriv xi t^2+deriv f (xi t)*deriv (deriv xi) t := by
  have he : deriv (f ∘ xi)=fun u => deriv f (xi u)*deriv xi u :=
    funext (axial_first f hf)
  rw [he]
  have hf2 : ContDiff ℝ (1+1) f := by norm_num; exact hf
  have hd := (hf2.deriv'.differentiable one_ne_zero (xi t)).hasDerivAt.comp t (xi_derivative t)
  have hx : HasDerivAt (deriv xi) (deriv (deriv xi) t) t := by
    have hfun : deriv xi=fun u => -2*Real.sin (2*u) := funext fun u => (xi_derivative u).deriv
    rw [xi_second,hfun]
    have hi : HasDerivAt (fun u : ℝ => 2*u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h := ((Real.hasDerivAt_sin (2*t)).comp t hi).const_mul (-2)
    convert h using 1 <;> try rfl <;> simp [xi] <;> ring
  change deriv ((deriv f ∘ xi) * deriv xi) t = _
  rw [(hd.mul hx).deriv,(xi_derivative t).deriv]
  simp only [Function.comp_apply]
  ring

theorem axial_laplacian (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi/2) :
    deriv (deriv (f ∘ xi)) t+(deriv density t/density t)*deriv (f ∘ xi) t =
      4*((1-xi t^2)*deriv (deriv f) (xi t)-2*xi t*deriv f (xi t)) := by
  rw [axial_second f hf,axial_first f hf,xi_derivative_square]
  have h := xi_radial_laplacian t ht ht'
  linear_combination deriv f (xi t)*h

/-- Metric coefficients for the three coordinates tau, phi0, phi1.
The theta direction is independent, with coefficient one before rescaling. -/
def pulledMetric (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1+a+b,-a,-b; -a,a,0; -b,0,b]

def pulledInverse (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1,-1,-1; -1,1/a-1,-1; -1,-1,1/b-1]

theorem pulledMetric_inverse (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    pulledMetric a b * pulledInverse a b=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pulledMetric,pulledInverse,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp [ha,hb] <;> ring

theorem pulledMetric_det (a b : ℝ) :
    (pulledMetric a b).det= -a*b := by
  rw [Matrix.det_fin_three]
  simp [pulledMetric]
  ring

/-- Actual inverse-metric quadratic principal symbol, including both
mixed time/phase coefficients. Half-metric scaling doubles the symbol. -/
theorem fefferman_symbol (a b p u v : ℝ) :
    (-2)*p^2-4*p*u-4*p*v+2*(1/a-1)*u^2-4*u*v+2*(1/b-1)*v^2 =
      2*(-(p+u+v)^2+u^2/a+v^2/b) := by
  ring

#print axioms xi_derivative
#print axioms xi_second
#print axioms density_derivative
#print axioms density_pos
#print axioms density_derivative_eq
#print axioms xi_derivative_square
#print axioms xi_radial_laplacian
#print axioms axial_first
#print axioms axial_second
#print axioms axial_laplacian
#print axioms pulledMetric_inverse
#print axioms pulledMetric_det
#print axioms fefferman_symbol
end Manuscript14.HopfFeffermanChart
