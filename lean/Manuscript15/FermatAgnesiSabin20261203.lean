import Manuscript15.AgnesiKerr20261203

noncomputable section
open scoped Real
namespace Manuscript15.FermatAgnesiSabin20261203
open Manuscript15.AgnesiKerr20261203

theorem fermat_factor (x y : ℝ) :
    (x+y)*((x+y)^2+3*(y-x)^2) = 4*(x^3+y^3) := by ring

theorem fermat_sum_pos (x y : ℝ) (h : x^3+y^3=1) : 0 < x+y := by
  have hf := fermat_factor x y
  rw [h] at hf
  by_contra! hn
  have hq : 0 ≤ (x+y)^2+3*(y-x)^2 := by positivity
  have hm := mul_nonpos_of_nonpos_of_nonneg hn hq
  linarith

def slope (x y : ℝ) : ℝ := Real.sqrt 3 * (y-x)/(x+y)

theorem fermat_slope_square (x y : ℝ) (h : x^3+y^3=1) :
    slope x y ^ 2 = 3*(y-x)^2/(x+y)^2 := by
  unfold slope
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]

theorem fermat_agnesi (x y : ℝ) (h : x^3+y^3=1) :
    (x+y)^3/4 = agnesi (slope x y) := by
  have hu := fermat_sum_pos x y h
  have hs := fermat_slope_square x y h
  have hf := fermat_factor x y
  rw [h] at hf
  unfold agnesi
  rw [hs]
  have hd : 1+3*(y-x)^2/(x+y)^2 ≠ 0 := by positivity
  apply (eq_div_iff hd).2
  field_simp [ne_of_gt hu] <;> nlinarith [hf]

theorem signed_fermat_agnesi (x y : ℝ) (h : x^3-y^3=1) :
    (x-y)^3/4 = agnesi (slope x (-y)) := by
  have hh : x^3+(-y)^3=1 := by nlinarith
  simpa [sub_eq_add_neg] using fermat_agnesi x (-y) hh

theorem weierstrass_model (x y : ℝ) (h : x^3+y^3=1) :
    (36*(y-x)/(x+y))^2 = (12/(x+y))^3-432 := by
  have hu := fermat_sum_pos x y h
  have hf := fermat_factor x y
  rw [h] at hf
  field_simp [ne_of_gt hu] <;> nlinarith [hf]

theorem weierstrass_agnesi (X Y : ℝ) (h : Y^2=X^3-432) :
    agnesi (Y/Real.sqrt 432) = 432/X^3 := by
  have hs : (Real.sqrt 432)^2 = (432:ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (432:ℝ) ≠ 0 := by positivity
  have hx : X^3 ≠ 0 := by nlinarith [sq_nonneg Y]
  unfold agnesi
  rw [div_pow, hs]
  have hd : 1+Y^2/432 ≠ 0 := by positivity
  have he : 1+Y^2/432 = X^3/432 := by linarith
  rw [he]
  field_simp [hx]

/-- The translated p-circle substitution holds for arbitrary positive real p. -/
theorem p_circle (a b p : ℝ) (hp : 0 < p) (hb : 0 < 1+b)
    (h : |a|^p+|b|^p=1) :
    |2*a/(1+b)|^p*(1+b)^p/(2:ℝ)^p+|(1+b)-1|^p=1 := by
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)), abs_of_pos hb,
    Real.div_rpow (by positivity) hb.le, Real.mul_rpow (by norm_num) (abs_nonneg a)]
  have h1 : (1+b)^p ≠ 0 := (Real.rpow_pos_of_pos hb p).ne'
  have h2 : (2:ℝ)^p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
  have hs : 1+b-1=b := by ring
  rw [hs]
  field_simp [h1,h2] <;> nlinarith [h]

theorem circle_agnesi (a b : ℝ) (hb : 0 < 1+b) (h : a^2+b^2=1) :
    (1+b)/2 = agnesi (a/(1+b)) := by
  unfold agnesi
  have hd : 1+(a/(1+b))^2 ≠ 0 := by positivity
  apply (eq_div_iff hd).2
  field_simp [ne_of_gt hb] <;> nlinarith [h]

theorem astroid_integrand (t : ℝ) :
    Real.cos t^2*Real.sin t^2 = (1-Real.cos (4*t))/8 := by
  have h1 := Real.cos_two_mul t
  have h2 := Real.cos_two_mul (2*t)
  have h3 := Real.sin_sq_add_cos_sq t
  rw [show 4*t=2*(2*t) by ring, h2, h1]
  nlinarith [h3, congrArg (fun z : ℝ => z * Real.cos t^2) h3,
    congrArg (fun z : ℝ => z * Real.sin t^2) h3]

theorem astroid_primitive (t : ℝ) :
    HasDerivAt (fun u : ℝ => u/8-Real.sin (4*u)/32)
      (Real.cos t^2*Real.sin t^2) t := by
  have hlin : HasDerivAt (fun u : ℝ => 4*u) 4 t := by
    convert (hasDerivAt_id t).const_mul (4:ℝ) using 1 <;> simp
  have hs := (Real.hasDerivAt_sin (4*t)).comp t hlin
  have h := ((hasDerivAt_id t).div_const (8:ℝ)).sub (hs.div_const (32:ℝ))
  convert h using 1
  · funext u
    rfl
  · rw [astroid_integrand]
    ring

theorem astroid_integral :
    (3:ℝ)/2 * (∫ t in (0:ℝ)..2*Real.pi, Real.cos t^2*Real.sin t^2) =
      3*Real.pi/8 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => astroid_primitive t)
    (show IntervalIntegrable (fun t : ℝ => Real.cos t^2*Real.sin t^2)
      MeasureTheory.volume 0 (2*Real.pi) from (by fun_prop : Continuous
        (fun t : ℝ => Real.cos t^2*Real.sin t^2)).intervalIntegrable _ _)
  rw [h]
  have hs : Real.sin (4*(2*Real.pi))=0 := by
    rw [show 4*(2*Real.pi)=(8:ℕ)*Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 8
  rw [hs]
  simp
  ring

theorem astroid_residual :
    3*Real.pi/8 = 1+(3*Real.pi/8-1) := by ring

def sechSq (u : ℝ) : ℝ := 1/Real.cosh u^2

theorem hyperbolic_agnesi (u : ℝ) : sechSq u = agnesi (Real.sinh u) := by
  unfold sechSq agnesi
  have h := Real.cosh_sq_sub_sinh_sq u
  rw [show Real.cosh u^2 = 1+Real.sinh u^2 by linarith]

def potential (b k z : ℝ) : ℝ :=
  (k^2+1/(4*b^2))*agnesi (Real.sinh (z/b))

theorem sabin_potential (b k z : ℝ) :
    potential b k z = (k^2+1/(4*b^2))*sechSq (z/b) := by
  rw [potential, hyperbolic_agnesi]

theorem potential_nonneg (b k z : ℝ) : 0 ≤ potential b k z := by
  unfold potential agnesi
  positivity

theorem height_metric (b z dz dθ : ℝ) :
    Real.cosh (z/b)^2*dz^2+(b*Real.cosh (z/b))^2*dθ^2 =
      Real.cosh (z/b)^2*(dz^2+b^2*dθ^2) := by ring

theorem proper_scale (b z : ℝ) :
    b^2+(b*Real.sinh (z/b))^2 = (b*Real.cosh (z/b))^2 := by
  have h := Real.cosh_sq_sub_sinh_sq (z/b)
  calc
    _ = b^2*(1+Real.sinh (z/b)^2) := by ring
    _ = _ := by rw [show 1+Real.sinh (z/b)^2 = Real.cosh (z/b)^2 by linarith]; ring

theorem reduced_equation_rewrite (b k q z ψ ψdd : ℝ) :
    ψdd+(q^2-1/(4*b^2)-(k^2+1/(4*b^2))*sechSq (z/b))*ψ=0 ↔
    ψdd+(q^2-1/(4*b^2)-potential b k z)*ψ=0 := by
  rw [sabin_potential]

end Manuscript15.FermatAgnesiSabin20261203

#print axioms Manuscript15.FermatAgnesiSabin20261203.fermat_factor
#print axioms Manuscript15.FermatAgnesiSabin20261203.fermat_sum_pos
#print axioms Manuscript15.FermatAgnesiSabin20261203.fermat_slope_square
#print axioms Manuscript15.FermatAgnesiSabin20261203.fermat_agnesi
#print axioms Manuscript15.FermatAgnesiSabin20261203.signed_fermat_agnesi
#print axioms Manuscript15.FermatAgnesiSabin20261203.weierstrass_model
#print axioms Manuscript15.FermatAgnesiSabin20261203.weierstrass_agnesi
#print axioms Manuscript15.FermatAgnesiSabin20261203.p_circle
#print axioms Manuscript15.FermatAgnesiSabin20261203.circle_agnesi
#print axioms Manuscript15.FermatAgnesiSabin20261203.astroid_integrand
#print axioms Manuscript15.FermatAgnesiSabin20261203.astroid_primitive
#print axioms Manuscript15.FermatAgnesiSabin20261203.astroid_integral
#print axioms Manuscript15.FermatAgnesiSabin20261203.astroid_residual
#print axioms Manuscript15.FermatAgnesiSabin20261203.hyperbolic_agnesi
#print axioms Manuscript15.FermatAgnesiSabin20261203.sabin_potential
#print axioms Manuscript15.FermatAgnesiSabin20261203.potential_nonneg
#print axioms Manuscript15.FermatAgnesiSabin20261203.height_metric
#print axioms Manuscript15.FermatAgnesiSabin20261203.proper_scale
#print axioms Manuscript15.FermatAgnesiSabin20261203.reduced_equation_rewrite
