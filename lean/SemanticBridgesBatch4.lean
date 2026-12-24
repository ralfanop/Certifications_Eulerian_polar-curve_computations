import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option format.width 500

/- New direct manuscript bridge: Geometry -/

noncomputable section
namespace M15.Semantic502Batch4.Agnesi

def upper (x : ℝ) := (1-x^2)/(2*(1+x^2))
def lower (x : ℝ) := -upper x
def dupper (x : ℝ) := -2*x/(1+x^2)^2
def ddupper (x : ℝ) := 2*(3*x^2-1)/(1+x^2)^3

theorem upper_hasDeriv (x : ℝ) : HasDerivAt upper (dupper x) x := by
  unfold upper dupper
  have h : 1+x^2 ≠ 0 := by positivity
  convert ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).div
    ((hasDerivAt_const x (2:ℝ)).mul ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2))) (by positivity : 2*(1+x^2) ≠ 0) using 1
  simp
  field_simp
  <;> ring

theorem dupper_hasDeriv (x : ℝ) : HasDerivAt dupper (ddupper x) x := by
  unfold dupper ddupper
  have h : 1+x^2 ≠ 0 := by positivity
  convert ((hasDerivAt_const x (-2:ℝ)).mul (hasDerivAt_id x)).div
    (((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)).pow 2) (by positivity : (1+x^2)^2 ≠ 0) using 1
  simp
  field_simp
  <;> ring

theorem upper_deriv (x : ℝ) : deriv upper x = dupper x := (upper_hasDeriv x).deriv
theorem upper_second (x : ℝ) : deriv (deriv upper) x = ddupper x := by
  have h : deriv upper = dupper := funext upper_deriv
  rw [h]
  exact (dupper_hasDeriv x).deriv

theorem lower_deriv (x : ℝ) : deriv lower x = -dupper x := (upper_hasDeriv x).neg.deriv

theorem lower_second (x : ℝ) : deriv (deriv lower) x = -ddupper x := by
  have h : deriv lower = fun x => -dupper x := funext lower_deriv
  rw [h]
  exact (dupper_hasDeriv x).neg.deriv

theorem endpoint_jet (x : ℝ) (hx : x=1 ∨ x= -1) :
    upper x=0 ∧ lower x=0 ∧ |deriv upper x|=1/2 ∧
    |deriv lower x|=1/2 ∧ |deriv (deriv upper) x|=1/2 ∧
    |deriv (deriv lower) x|=1/2 := by
  rcases hx with rfl|rfl <;> simp [upper_deriv,lower_deriv,upper_second,lower_second,upper,lower,dupper,ddupper] <;> norm_num

def graphCurvature (f : ℝ → ℝ) (x : ℝ) :=
  |deriv (deriv f) x| / ((1+(deriv f x)^2)*Real.sqrt (1+(deriv f x)^2))

theorem sq_sqrt_five : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)

theorem endpoint_curvature (f : ℝ → ℝ) (x : ℝ)
    (h : |deriv f x|=1/2) (hh : |deriv (deriv f) x|=1/2) :
    graphCurvature f x = 4/(5*Real.sqrt 5) := by
  have hs : (deriv f x)^2=(1/2:ℝ)^2 := by rw [← sq_abs, h]
  have hr : Real.sqrt (5/4) = Real.sqrt 5/2 := by
    have hp : 0 ≤ Real.sqrt 5 / 2 := by positivity
    have hq : (Real.sqrt 5 / 2)^2 = 5/4 := by nlinarith [sq_sqrt_five]
    rw [← hq, Real.sqrt_sq hp]
  unfold graphCurvature
  rw [hh,hs]
  rw [show (1+(1/2:ℝ)^2)=5/4 by norm_num, hr]
  have hh5 : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem both_endpoint_curvatures (x : ℝ) (hx : x=1 ∨ x= -1) :
    graphCurvature upper x=4/(5*Real.sqrt 5) ∧
    graphCurvature lower x=4/(5*Real.sqrt 5) := by
  obtain ⟨_,_,h1,h2,h3,h4⟩ := endpoint_jet x hx
  exact ⟨endpoint_curvature upper x h1 h3,endpoint_curvature lower x h2 h4⟩

theorem endpoint_radii (x : ℝ) (hx : x=1 ∨ x= -1) :
    1/graphCurvature upper x=5*Real.sqrt 5/4 ∧
    1/graphCurvature lower x=5*Real.sqrt 5/4 := by
  obtain ⟨h1,h2⟩ := both_endpoint_curvatures x hx
  rw [h1,h2]
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

theorem circle_difference (x : ℝ) :
    (upper x)^2 - (1/4-x^2) = x^4*(2+x^2)/(1+x^2)^2 := by
  unfold upper
  have h : 1+x^2 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem upper_nonnegative (x : ℝ) (hx : |x|≤1) : 0≤upper x := by
  unfold upper
  apply div_nonneg _ (by positivity)
  have h : x^2≤1 := by nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr hx) (by positivity : 0≤1+|x|)]
  linarith

theorem disk_in_lens (x y : ℝ) (h : x^2+y^2≤1/4) :
    |x|≤1 ∧ lower x≤y ∧ y≤upper x := by
  have hx : |x|≤1 := by
    by_contra! hn
    nlinarith [sq_abs x,sq_nonneg y]
  have hu := upper_nonnegative x hx
  have hsq : y^2≤(upper x)^2 := by
    have hd := circle_difference x
    have hp : 0 ≤ x^4*(2+x^2)/(1+x^2)^2 := by positivity
    linarith
  have habs : |y|≤upper x := by
    by_contra! hn
    nlinarith [sq_abs y, abs_nonneg y, mul_pos (sub_pos.mpr hn) (by linarith : 0 < |y|+upper x)]
  exact ⟨hx,by unfold lower; linarith [neg_abs_le y], by linarith [le_abs_self y]⟩

theorem circle_strict_except_origin (x : ℝ) (hx : x ≠ 0) :
    (upper x)^2 > 1/4-x^2 := by
  have h := circle_difference x
  have hh : 0 < x^4*(2+x^2)/(1+x^2)^2 := by positivity
  linarith

def circleUpper (x : ℝ) := Real.sqrt (1/4-x^2)
theorem circleUpper_jet :
    circleUpper 0=1/2 ∧ deriv circleUpper 0=0 ∧ deriv (deriv circleUpper) 0= -2 := by
  have h0 : circleUpper 0 = 1/2 := by
    unfold circleUpper
    change Real.sqrt (1/4-(0:ℝ)^2)=1/2
    rw [show (1/4-(0:ℝ)^2)=(1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd (x : ℝ) (hx : |x|<1/2) : HasDerivAt circleUpper (-x/Real.sqrt (1/4-x^2)) x := by
    have hp : 0 < 1/4-x^2 := by nlinarith [sq_abs x, mul_pos (sub_pos.mpr hx) (by positivity : 0<1/2+|x|)]
    unfold circleUpper
    convert ((hasDerivAt_const x (1/4:ℝ)).sub ((hasDerivAt_id x).pow 2)).sqrt (ne_of_gt hp) using 1
    simp
    have hs : Real.sqrt (1/4-x^2) ≠ 0 := by positivity
    field_simp
    <;> ring
  have hder : deriv circleUpper 0 = 0 := by rw [(hd 0 (by norm_num)).deriv]; simp
  have hloc : deriv circleUpper =ᶠ[nhds (0:ℝ)] fun x => -x/Real.sqrt (1/4-x^2) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/2)] with x hx
    have hx' : |x|<1/2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    exact (hd x hx').deriv
  have hd2 : HasDerivAt (fun x : ℝ => -x/Real.sqrt (1/4-x^2)) (-2) 0 := by
    convert (hasDerivAt_id (0:ℝ)).neg.div (hd 0 (by norm_num)) (by change circleUpper 0 ≠ 0; rw [h0]; norm_num) using 1
    rw [h0]
    norm_num
  exact ⟨h0,hder,(hd2.congr_of_eventuallyEq hloc).deriv⟩

theorem osculation_upper :
    upper 0=circleUpper 0 ∧ deriv upper 0=deriv circleUpper 0 ∧
      deriv (deriv upper) 0=deriv (deriv circleUpper) 0 := by
  obtain ⟨h1,h2,h3⟩ := circleUpper_jet
  rw [h1,h2,h3,upper_deriv,upper_second]
  norm_num [upper,dupper,ddupper]

theorem lens_height_integral : (∫ x in (-1:ℝ)..1, 2*upper x) = Real.pi-2 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => 2*Real.arctan x-x) (2*upper x) x := by
    convert (((Real.hasDerivAt_arctan x).const_mul 2).sub (hasDerivAt_id x)) using 1
    unfold upper
    have h : 1+x^2 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hc : Continuous (fun x : ℝ => 2*upper x) := by
    apply continuous_const.mul
    exact continuous_iff_continuousAt.mpr (fun x => (upper_hasDeriv x).continuousAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  rw [Real.arctan_neg,Real.arctan_one]
  ring

theorem residual_area : ((∫ x in (-1:ℝ)..1, 2*upper x)-Real.pi/4)/2 = 3*Real.pi/8-1 := by
  rw [lens_height_integral]
  ring

theorem half_angle_cos : Real.cos (Real.arctan (1/2)) = 2/Real.sqrt 5 := by
  rw [Real.cos_arctan,show (1+(1/2:ℝ)^2)=5/4 by norm_num]
  have h : Real.sqrt (5/4) = Real.sqrt 5/2 := by
    rw [show (5/4:ℝ)=5*(1/2)^2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  rw [h]
  field_simp

theorem interior_angle : Real.arccos (3/5) = 2*Real.arctan (1/2) := by
  have hcos : Real.cos (2*Real.arctan (1/2)) = 3/5 := by
    rw [Real.cos_two_mul,half_angle_cos]
    have h5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt 5 ≠ 0 := by positivity
    field_simp
    nlinarith
  have hp : 0≤Real.arctan (1/2) := by
    rw [← Real.arctan_zero]; exact Real.arctan_le_arctan (by norm_num)
  have hu := Real.arctan_lt_pi_div_two (1/2)
  rw [← hcos,Real.arccos_cos (by linarith) (by linarith)]

theorem cm_angle : Real.sqrt (5/2) = Real.sqrt 2 / Real.cos (Real.arctan (1/2)) := by
  rw [half_angle_cos]
  have h : Real.sqrt (5/2) = Real.sqrt 5 / Real.sqrt 2 := Real.sqrt_div (by norm_num) _
  rw [h]
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  linear_combination -Real.sqrt 5 * hs

theorem cm_cube : (Real.sqrt (5/2))^3 = Real.sqrt 2*(5*Real.sqrt 5/4) := by
  have h : Real.sqrt (5/2) = Real.sqrt 5 / Real.sqrt 2 := Real.sqrt_div (by norm_num) _
  have h2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have h5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  rw [h]
  field_simp
  calc
    _ = 4*(Real.sqrt 5)^2*Real.sqrt 5 := by ring
    _ = _ := by rw [h5]; ring_nf; rw [show (Real.sqrt 2)^4=((Real.sqrt 2)^2)^2 by ring,h2]; ring

theorem cm_radius_root :
    Real.sqrt (5/2) = (2:ℝ)^(1/6:ℝ)*(5*Real.sqrt 5/4)^(1/3:ℝ) := by
  have h : 0 ≤ Real.sqrt (5/2) := by positivity
  have hr : 0 ≤ 5*Real.sqrt 5/4 := by positivity
  calc
    _ = ((Real.sqrt (5/2))^3)^(1/3:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
    _ = _ := by
      rw [cm_cube,Real.mul_rpow (by positivity) hr,Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
      norm_num

theorem cm_curvature_root :
    Real.sqrt (5/2) = (2:ℝ)^(1/6:ℝ)/(4/(5*Real.sqrt 5))^(1/3:ℝ) := by
  rw [cm_radius_root, Real.div_rpow (by norm_num : 0≤(4:ℝ)) (by positivity)]
  have hc : (5*Real.sqrt 5/4) = (5*Real.sqrt 5)/4 := rfl
  rw [hc,Real.div_rpow (by positivity) (by norm_num : 0≤(4:ℝ))]
  have hh : (5*Real.sqrt 5)^(1/3:ℝ) ≠ 0 := by positivity
  have hf : (4:ℝ)^(1/3:ℝ) ≠ 0 := by positivity
  field_simp

theorem disk_height_integral : (∫ x in (-(1/2):ℝ)..(1/2), 2*circleUpper x) = Real.pi/4 := by
  have hf (x:ℝ) : 2*circleUpper x = Real.sqrt (1-(2*x)^2) := by
    unfold circleUpper
    rw [show 1/4-x^2=(1/2)^2*(1-(2*x)^2) by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
    ring
  simp_rw [hf]
  rw [intervalIntegral.integral_comp_mul_left (f := fun x:ℝ => Real.sqrt (1-x^2)) (by norm_num : (2:ℝ)≠0)]
  norm_num
  rw [integral_sqrt_one_sub_sq]
  ring

theorem lens_minus_disk_area :
    ((∫ x in (-1:ℝ)..1, 2*upper x) -
      (∫ x in (-(1/2):ℝ)..(1/2), 2*circleUpper x))/2 = 3*Real.pi/8-1 := by rw [disk_height_integral,residual_area]

end M15.Semantic502Batch4.Agnesi

/- New direct manuscript bridge: Spin -/

noncomputable section
namespace M15.Semantic502Batch4.Spin
open Matrix Complex
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def sigma1 : M := !![0,1;1,0]
def sigma2 : M := !![0,-I;I,0]
def axial1 (t : ℝ) : M := Complex.exp (-I*(t:ℂ)/2) • sigma1
def axial2 (t : ℝ) : M := Complex.exp (I*(t:ℂ)/2) • sigma2
def mixed (t : ℝ) := axial1 t + axial2 t
def charval (A : M) (z : ℂ) := Matrix.det (z • (1:M) - A)
def quartic (t : ℝ) (z : ℂ) := z^4-2*(Real.cos t:ℂ)*z^2+1

theorem exp_half_square (t : ℝ) :
    Complex.exp (I*(t:ℂ)/2)^2=Complex.exp (I*(t:ℂ)) ∧
    Complex.exp (-I*(t:ℂ)/2)^2=Complex.exp (-I*(t:ℂ)) := by
  constructor <;> rw [pow_two,← Complex.exp_add] <;> congr 1 <;> ring

theorem axial1_char (t : ℝ) (z : ℂ) : charval (axial1 t) z = z^2 - Complex.exp (-I*(t:ℂ)) := by
  rw [charval,Matrix.det_fin_two]
  simp [axial1,sigma1,Matrix.one_apply]
  have h := (exp_half_square t).2
  have hn : -(I * (t:ℂ)) = -I * (t:ℂ) := by ring
  rw [hn]
  rw [← h]
  ring

theorem axial2_char (t : ℝ) (z : ℂ) : charval (axial2 t) z = z^2 - Complex.exp (I*(t:ℂ)) := by
  rw [charval,Matrix.det_fin_two]
  simp [axial2,sigma2,Matrix.one_apply]
  rw [← (exp_half_square t).1]
  have hi : I^2 = -1 := Complex.I_sq
  ring_nf
  rw [hi]
  ring

theorem axial1_neg_char (t : ℝ) (z : ℂ) : charval (-axial1 t) z = charval (axial1 t) z := by
  simp [charval,Matrix.det_fin_two,axial1,sigma1,Matrix.one_apply]
theorem axial2_neg_char (t : ℝ) (z : ℂ) : charval (-axial2 t) z = charval (axial2 t) z := by
  simp [charval,Matrix.det_fin_two,axial2,sigma2,Matrix.one_apply]

theorem exp_cos_sum (t : ℝ) : Complex.exp (-I*(t:ℂ))+Complex.exp (I*(t:ℂ)) = 2*(Real.cos t:ℂ) := by
  rw [show -I*(t:ℂ)=(-(t:ℂ))*I by ring,show I*(t:ℂ)=(t:ℂ)*I by ring]
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  simp
  ring

theorem exp_inverse_product (t : ℝ) : Complex.exp (-I*(t:ℂ))*Complex.exp (I*(t:ℂ)) = 1 := by
  rw [← Complex.exp_add, show -I*(t:ℂ)+I*(t:ℂ)=0 by ring,Complex.exp_zero]

theorem positive_axial_polynomial (t : ℝ) (z : ℂ) :
    charval (axial1 t) z * charval (axial2 t) z = quartic t z := by
  rw [axial1_char,axial2_char,quartic]
  calc
    _ = z^4-(Complex.exp (-I*(t:ℂ))+Complex.exp (I*(t:ℂ)))*z^2+
      Complex.exp (-I*(t:ℂ))*Complex.exp (I*(t:ℂ)) := by ring
    _ = _ := by rw [exp_cos_sum,exp_inverse_product]

theorem four_axial_polynomial (t : ℝ) (z : ℂ) :
    (charval (axial1 t) z*charval (axial2 t) z)*
    (charval (-axial1 t) z*charval (-axial2 t) z)=quartic t z^2 := by
  rw [axial1_neg_char,axial2_neg_char,positive_axial_polynomial,pow_two]

theorem mixed_sq (t : ℝ) : mixed t * mixed t = (2*(Real.cos t:ℂ)) • (1:M) := by
  have h := exp_cos_sum t
  have h1 := (exp_half_square t).1
  have h2 := (exp_half_square t).2
  have hi : I*I= -1 := Complex.I_mul_I
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mixed,axial1,axial2,sigma1,sigma2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  all_goals
    try ring
    calc
      _ = Complex.exp (-I*(t:ℂ)/2)^2 + Complex.exp (I*(t:ℂ)/2)^2 := by
        ring_nf
        rw [Complex.I_sq]
        ring
      _ = _ := by rw [h1,h2,h]; simp; ring

theorem endpoint_nilpotent : mixed (Real.pi/2) * mixed (Real.pi/2)=0 := by
  rw [mixed_sq,Real.cos_pi_div_two]
  simp

theorem endpoint_nonzero : mixed (Real.pi/2) ≠ 0 := by
  intro hm
  let a := Complex.exp (-I*((Real.pi/2:ℝ):ℂ)/2)
  let b := Complex.exp (I*((Real.pi/2:ℝ):ℂ)/2)
  have h1 : a-b*I=0 := by
    have h := congrArg (fun A : M => A 0 1) hm
    simpa [mixed,axial1,axial2,sigma1,sigma2,a,b,sub_eq_add_neg,mul_neg] using h
  have h2 : a+b*I=0 := by
    have h := congrArg (fun A : M => A 1 0) hm
    simpa [mixed,axial1,axial2,sigma1,sigma2,a,b] using h
  have ha : a=0 := by linear_combination (h1+h2)/2
  exact Complex.exp_ne_zero _ ha

theorem endpoint_matrix : mixed (Real.pi/2) =
    (2*Complex.exp (-I*(Real.pi:ℂ)/4)) • (!![0,1;0,0] : M) := by
  let a : ℂ := Complex.exp (-I*(Real.pi:ℂ)/4)
  have hI : Complex.exp ((Real.pi:ℂ)/2*I)=I := by
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,Real.sin_pi_div_two]
  have h : Complex.exp (I*((Real.pi/2:ℝ):ℂ)/2) = I*a := by
    calc
      _ = Complex.exp ((Real.pi:ℂ)/2*I + (-I*(Real.pi:ℂ)/4)) := by push_cast; congr 1; ring
      _ = Complex.exp ((Real.pi:ℂ)/2*I)*a := by rw [Complex.exp_add]
      _ = _ := by rw [hI]
  have hn : Complex.exp (-I*((Real.pi/2:ℝ):ℂ)/2) = a := by
    unfold a; push_cast; congr 1; ring
  have hm : mixed (Real.pi/2) = !![0, a-(I*a)*I; a+(I*a)*I, 0] := by
    unfold mixed axial1 axial2
    rw [h,hn]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigma1,sigma2,sub_eq_add_neg] <;> ring
  change mixed (Real.pi/2) = (2*a) • (!![0,1;0,0] : M)
  rw [hm]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp
  all_goals
    ring_nf
    rw [Complex.I_sq]
    ring

end M15.Semantic502Batch4.Spin

/- New direct manuscript bridge: Frame -/

noncomputable section
namespace M15.Semantic502Batch4.Frame
open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def J : M := !![0,-1;1,0]
def rot (c s : ℝ) : M := !![c,-s;s,c]
def E (x y : ℝ) : M := !![1/Real.sqrt y,x/Real.sqrt y;0,Real.sqrt y]
def Einv (x y : ℝ) : M := !![Real.sqrt y,-x/Real.sqrt y;0,1/Real.sqrt y]
def dE (x y dx dy : ℝ) : M :=
  !![-dy/(2*y*Real.sqrt y), dx/Real.sqrt y-x*dy/(2*y*Real.sqrt y);
     0,dy/(2*Real.sqrt y)]
def connection (y dx dy : ℝ) : M := !![-dy/(2*y), dx/y;0,dy/(2*y)]

theorem inverse_coframe (x y : ℝ) (hy : 0<y) : E x y * Einv x y = 1 ∧ Einv x y * E x y = 1 := by
  have hs : Real.sqrt y ≠ 0 := by positivity
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [E,Einv,Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

theorem actual_coframe_derivative (x y dx dy : ℝ) (hy : 0<y) (i j : Fin 2) :
    HasDerivAt (fun t:ℝ => E (x+dx*t) (y+dy*t) i j) (dE x y dx dy i j) 0 := by
  have hx : HasDerivAt (fun t:ℝ => x+dx*t) dx 0 := by
    simpa using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).const_mul dx)
  have hd : HasDerivAt (fun t:ℝ => y+dy*t) dy 0 := by
    simpa using (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).const_mul dy)
  have hys : HasDerivAt (fun t:ℝ => Real.sqrt (y+dy*t)) (dy/(2*Real.sqrt y)) 0 := by
    convert hd.sqrt (by simpa using ne_of_gt hy) using 1
    simp
  have hs : Real.sqrt y ≠ 0 := by positivity
  have hs2 : (Real.sqrt y)^2=y := Real.sq_sqrt hy.le
  fin_cases i <;> fin_cases j
  · simp only [E,dE,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).div hys (by simpa using hs) using 1
    simp
    generalize Real.sqrt y=z at hs hs2 ⊢
    rw [← hs2]
    field_simp
    <;> ring <;> simp
  · simp only [E,dE,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
    convert hx.div hys (by simpa using hs) using 1
    simp
    generalize Real.sqrt y=z at hs hs2 ⊢
    rw [← hs2]
    field_simp
    <;> ring
  · simpa [E,dE] using hasDerivAt_const (0:ℝ) (0:ℝ)
  · simpa [E,dE] using hys

theorem differential_connection (x y dx dy : ℝ) (hy : 0<y) :
    dE x y dx dy * Einv x y = connection y dx dy := by
  have hs : Real.sqrt y ≠ 0 := by positivity
  have hs2 : (Real.sqrt y)^2=y := Real.sq_sqrt hy.le
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [E,Einv,dE,connection,Matrix.mul_apply,Fin.sum_univ_two] <;>
    generalize Real.sqrt y = z at hs hs2 ⊢ <;> rw [← hs2] <;> field_simp <;> ring <;> simp

theorem rot_inverse (c s : ℝ) (h : c^2+s^2=1) : rot c s * (rot c s)ᵀ=1 ∧ (rot c s)ᵀ*rot c s=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rot,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> nlinarith

def traceNorm (A : M) := 2*Matrix.trace (Aᵀ*A)

theorem traceNorm_explicit (A : M) :
    traceNorm A = 2*(A 0 0 ^2 + A 0 1 ^2 + A 1 0 ^2 + A 1 1 ^2) := by
  simp [traceNorm,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem traceNorm_rot (A : M) (c s : ℝ) (h : c^2+s^2=1) :
    traceNorm (rot c s * A * (rot c s)ᵀ) = traceNorm A := by
  rw [traceNorm,traceNorm]
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hr := (rot_inverse c s h).2
  simp only [mul_assoc]
  -- use cyclic trace and the two orthogonal identities
  have h1 : (rot c s)ᵀ * (rot c s * A * (rot c s)ᵀ) = A * (rot c s)ᵀ := by
    rw [← mul_assoc,← mul_assoc,hr,one_mul]
  rw [show (rot c s * (Aᵀ * ((rot c s)ᵀ * (rot c s * (A * (rot c s)ᵀ))))) =
      rot c s * (Aᵀ*A*(rot c s)ᵀ) by
    rw [← mul_assoc ((rot c s)ᵀ) (rot c s),hr, one_mul]; simp [mul_assoc]]
  rw [Matrix.trace_mul_comm (rot c s), mul_assoc (Aᵀ * A), hr, mul_one]

theorem J_rot (c s : ℝ) : J * rot c s = rot c s * J := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [J,rot,Matrix.mul_apply,Fin.sum_univ_two]

def unrotated (y dx dy da : ℝ) : M := connection y dx dy + (2*da) • J

theorem skew_coordinate (y dx dy da : ℝ) :
    ((unrotated y dx dy da)-(unrotated y dx dy da)ᵀ) = (4*(da-dx/(4*y))) • J := by
  by_cases hy:y=0
  · subst y; ext i j <;> fin_cases i <;> fin_cases j <;> simp [unrotated,connection,J] <;> ring
  · ext i j <;> fin_cases i <;> fin_cases j <;> simp [unrotated,connection,J] <;> field_simp <;> ring

theorem trace_metric (y dx dy da : ℝ) (hy : y≠0) :
    traceNorm (unrotated y dx dy da) =
      (dx^2+dy^2)/y^2+16*(da-dx/(4*y))^2 := by
  rw [traceNorm_explicit]
  simp [unrotated,connection,J]
  field_simp
  <;> ring

theorem rotated_trace_metric (x y dx dy da c s : ℝ) (hy : 0<y) (h : c^2+s^2=1) :
    traceNorm (rot c s * (dE x y dx dy * Einv x y + (2*da) • J) * (rot c s)ᵀ) =
    (dx^2+dy^2)/y^2+16*(da-dx/(4*y))^2 := by
  rw [differential_connection x y dx dy hy]
  change traceNorm (rot c s * unrotated y dx dy da * (rot c s)ᵀ) = _
  rw [traceNorm_rot _ c s h, trace_metric _ _ _ _ (ne_of_gt hy)]

theorem right_marking (C dC R Rinv : M) (h : R*Rinv=1) :
    (dC*R)*(Rinv*C) = dC*C := by
  rw [mul_assoc, ← mul_assoc R, h,one_mul]

end M15.Semantic502Batch4.Frame

/- Historical source replay: Fermat432Abelian20261129.lean; 7 new bridges below the historical lemmas. -/

/-! M15 subsection 12.1: Fermat 432.
Explicit rational projective point equivalence, algebraic degree-three map
on its affine domain, differential factors and exact scale identities.
The analytic period evaluations and the scheme-level isogeny are separate. -/

noncomputable section
namespace M15.Semantic502Batch4.Fermat

structure H where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq

def zeroH : H := ⟨0,0,0⟩

def scale (c : ℚ) (p : H) : H := ⟨c*p.x,c*p.y,c*p.z⟩

def F (p : H) : ℚ := p.x^3+p.y^3-p.z^3

def W (p : H) : ℚ := p.y^2*p.z-p.x^3+432*p.z^3

def forward (p : H) : H := ⟨12*p.z,36*(p.y-p.x),p.x+p.y⟩

def backward (p : H) : H := ⟨36*p.z-p.y,36*p.z+p.y,6*p.x⟩

theorem forward_polynomial (p : H) : W (forward p) = 1728*F p := by
  simp [W, forward, F]
  ring

theorem backward_polynomial (p : H) : F (backward p) = 216*W p := by
  simp [F, backward, W]
  ring

theorem backward_forward (p : H) : backward (forward p) = scale 72 p := by
  cases p
  simp only [backward, forward, scale]
  congr 1 <;> ring

theorem forward_backward (p : H) : forward (backward p) = scale 72 p := by
  cases p
  simp only [backward, forward, scale]
  congr 1 <;> ring

theorem forward_scale (c : ℚ) (p : H) :
    forward (scale c p) = scale c (forward p) := by
  cases p
  simp only [forward, scale]
  congr 1 <;> ring

theorem backward_scale (c : ℚ) (p : H) :
    backward (scale c p) = scale c (backward p) := by
  cases p
  simp only [backward, scale]
  congr 1 <;> ring

theorem scale_one (p : H) : scale 1 p = p := by
  cases p
  simp [scale]

theorem scale_mul (a b : ℚ) (p : H) :
    scale a (scale b p) = scale (a*b) p := by
  cases p
  simp only [scale]
  congr 1 <;> ring

theorem scale_zeroH (c : ℚ) : scale c zeroH = zeroH := by
  simp [scale,zeroH]

theorem scale_ne_zeroH {c : ℚ} (hc : c ≠ 0) {p : H} (hp : p ≠ zeroH) :
    scale c p ≠ zeroH := by
  intro h
  apply hp
  have hh := congrArg (scale (1/c)) h
  rw [scale_mul, show (1/c)*c = 1 by field_simp, scale_one, scale_zeroH] at hh
  exact hh

theorem forward_ne_zero {p : H} (hp : p ≠ zeroH) : forward p ≠ zeroH := by
  intro h
  have hh := congrArg backward h
  rw [backward_forward] at hh
  have hz : backward zeroH = zeroH := by
    simp [backward, zeroH]
  exact scale_ne_zeroH (by norm_num : (72:ℚ) ≠ 0) hp (hh.trans hz)

theorem backward_ne_zero {p : H} (hp : p ≠ zeroH) : backward p ≠ zeroH := by
  intro h
  have hh := congrArg forward h
  rw [forward_backward] at hh
  have hz : forward zeroH = zeroH := by
    simp [forward, zeroH]
  exact scale_ne_zeroH (by norm_num : (72:ℚ) ≠ 0) hp (hh.trans hz)

def Rep (P : H → ℚ) := {p : H // p ≠ zeroH ∧ P p = 0}

def projSetoid (P : H → ℚ) : Setoid (Rep P) where
  r p q := ∃ c : ℚ, c ≠ 0 ∧ q.val = scale c p.val
  iseqv := by
    constructor
    · intro p
      exact ⟨1, one_ne_zero, (scale_one p.val).symm⟩
    · intro p q h
      obtain ⟨c,hc,he⟩ := h
      refine ⟨1/c, div_ne_zero one_ne_zero hc, ?_⟩
      rw [he, scale_mul, show (1/c)*c = 1 by field_simp, scale_one]
    · intro p q t h1 h2
      obtain ⟨a,ha,he⟩ := h1
      obtain ⟨b,hb,hf⟩ := h2
      exact ⟨b*a,mul_ne_zero hb ha, by rw [hf,he,scale_mul]⟩

def forwardRep (p : Rep F) : Rep W :=
  ⟨forward p.val, forward_ne_zero p.property.1,
    by rw [forward_polynomial,p.property.2,mul_zero]⟩

def backwardRep (p : Rep W) : Rep F :=
  ⟨backward p.val, backward_ne_zero p.property.1,
    by rw [backward_polynomial,p.property.2,mul_zero]⟩

def FermatProjective := Quotient (projSetoid F)

def WeierstrassProjective := Quotient (projSetoid W)

def projectiveForward : FermatProjective → WeierstrassProjective :=
  Quotient.lift (fun p => Quotient.mk (projSetoid W) (forwardRep p)) (by
    intro p q h
    obtain ⟨c,hc,he⟩ := h
    apply Quotient.sound
    exact ⟨c,hc,by change forward q.val = scale c (forward p.val)
                   rw [he,forward_scale]⟩)

def projectiveBackward : WeierstrassProjective → FermatProjective :=
  Quotient.lift (fun p => Quotient.mk (projSetoid F) (backwardRep p)) (by
    intro p q h
    obtain ⟨c,hc,he⟩ := h
    apply Quotient.sound
    exact ⟨c,hc,by change backward q.val = scale c (backward p.val)
                   rw [he,backward_scale]⟩)

theorem projective_left_inverse (p : FermatProjective) :
    projectiveBackward (projectiveForward p) = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    exact ⟨1/72, by norm_num, by
      change p.val = scale (1/72) (backward (forward p.val))
      rw [backward_forward,scale_mul,show (1/72:ℚ)*72=1 by norm_num,scale_one]⟩

theorem projective_right_inverse (p : WeierstrassProjective) :
    projectiveForward (projectiveBackward p) = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    exact ⟨1/72, by norm_num, by
      change p.val = scale (1/72) (forward (backward p.val))
      rw [forward_backward,scale_mul,show (1/72:ℚ)*72=1 by norm_num,scale_one]⟩

def projectiveEquiv : FermatProjective ≃ WeierstrassProjective where
  toFun := projectiveForward
  invFun := projectiveBackward
  left_inv := projective_left_inverse
  right_inv := projective_right_inverse

theorem infinity_image : forward ⟨1,-1,0⟩ = scale (-72) ⟨0,1,0⟩ := by
  norm_num [forward, scale]

theorem positive_arc_start : forward ⟨0,1,1⟩ = ⟨12,36,1⟩ := by
  norm_num [forward]

theorem positive_arc_end : forward ⟨1,0,1⟩ = ⟨12,-36,1⟩ := by
  norm_num [forward]

theorem tangent_triple (x : ℚ) :
    x^3-432-(6*(x-12)+36)^2 = (x-12)^3 := by ring

theorem torsion_point_on_curve : (36:ℚ)^2 = 12^3-432 := by norm_num

theorem differential_fermat (x y : ℚ) (hy : y ≠ 0) (hs : x+y ≠ 0)
    (hd : y-x ≠ 0) :
    (-12*(1-x^2/y^2)/(x+y)^2)/(2*(36*(y-x)/(x+y))) =
      -1/(6*y^2) := by
  field_simp [hy,hs,hd] <;> ring

theorem minimal_model (x y : ℚ) (h : y^2+y=x^3-7) :
    (8*y+4)^2 = (4*x)^3-432 := by
  linear_combination 64*h

theorem minimal_differential (y : ℚ) (hy : 2*y+1 ≠ 0) :
    (4:ℚ)/(2*(8*y+4)) = (1/2)*(1/(2*y+1)) := by
  rw [show 2*(8*y+4) = 8*(2*y+1) by ring]
  field_simp [hy] <;> ring

def isoX (x : ℚ) : ℚ := (x^3-4*432)/(9*x^2)
def isoY (x y : ℚ) : ℚ := y*(x^3+8*432)/(27*x^3)

theorem isogeny_polynomial (x y : ℚ) :
    (y*(x^3+8*432))^2-(x^3-4*432)^3-16*729*x^6 =
      (y^2-x^3+432)*(x^3+8*432)^2 := by ring

theorem isogeny_affine (x y : ℚ) (hx : x ≠ 0) (h : y^2=x^3-432) :
    (isoY x y)^2 = (isoX x)^3+16 := by
  unfold isoX isoY
  rw [div_pow,mul_pow,h]
  field_simp [hx] <;> ring

theorem isogeny_differential_factor (x y : ℚ) (hx : x ≠ 0) :
    ((1+8*432/x^3)/9)*y = 3*isoY x y := by
  unfold isoY
  field_simp [hx] <;> ring

theorem variance432 : (432:ℚ)=1/(4*(1/12)^3) := by norm_num

theorem g3_scale : (4*432:ℚ)=1/(1/12)^3 := by norm_num

theorem discriminant432 : -(27:ℚ)*(4*432)^2 = -(432:ℚ)^3 := by norm_num

theorem odd_scale : (432:ℝ)/(2*Real.pi) = 1/(8*Real.pi*(1/12)^3) := by
  field_simp [Real.pi_ne_zero] <;> ring

theorem even_scale : (432:ℝ)*(2/Real.pi) = (2/Real.pi)/(4*(1/12)^3) := by
  field_simp [Real.pi_ne_zero] <;> ring

theorem square_even_scale :
    (Real.sqrt (432*(2/Real.pi)))^2 = (4*432/4)*(2/Real.pi) := by
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem period_compensation (o : ℝ) :
    Real.sqrt (432*(2/Real.pi))*(Real.sqrt (1/12)*o)^3 =
      o^3/2*Real.sqrt (2/Real.pi) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 432)]
  have h : Real.sqrt (432:ℝ) = 72*Real.sqrt (1/12) := by
    rw [show (432:ℝ) = 72^2*(1/12) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 72)]
  rw [h]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/12)
  calc
    _ = 72*(Real.sqrt (1/12))^2*(Real.sqrt (1/12))^2*o^3*Real.sqrt (2/Real.pi) := by ring
    _ = _ := by rw [hs]; ring

theorem variance_degree_scale :
    (432:ℝ)=6*(180/Real.pi)*(Real.sqrt (2*Real.pi/5))^2 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem fermat_model_rewrite (x y : ℝ) (h : y^2=x^3-432) :
    (2*y)^2=4*x^3-1/(1/12:ℝ)^3 := by norm_num; nlinarith

theorem odd_radical_identity :
    Real.sqrt (432/(2*Real.pi))=Real.sqrt (1/(8*Real.pi*(1/12)^3)) := by rw [odd_scale]

theorem even_radical_identity :
    Real.sqrt (432*(2/Real.pi))=Real.sqrt ((2/Real.pi)/(4*(1/12)^3)) := by rw [even_scale]

theorem eulerian_pi_value : Real.sin (Real.pi/2)/(Real.pi/2) = 2/Real.pi := by
  rw [Real.sin_pi_div_two]
  ring

theorem isogeny_actual_deriv (x : ℝ) (hx:x≠0) :
    HasDerivAt (fun x:ℝ => (x^3-4*432)/(9*x^2)) ((1+8*432/x^3)/9) x := by
  convert (((hasDerivAt_id x).pow 3).sub (hasDerivAt_const x (4*432:ℝ))).div
    (((hasDerivAt_id x).pow 2).const_mul 9) (by positivity : 9*x^2 ≠ 0) using 1
  simp
  field_simp
  <;> ring

theorem isogeny_actual_differential (x y : ℝ) (hx:x≠0) :
    deriv (fun x:ℝ => (x^3-4*432)/(9*x^2)) x * y =
      3*(y*(x^3+8*432)/(27*x^3)) := by
  rw [(isogeny_actual_deriv x hx).deriv]
  field_simp
  <;> ring

end M15.Semantic502Batch4.Fermat


/- New direct manuscript bridge: Hamilton -/

noncomputable section
namespace M15.Semantic502Batch4.Hamilton
open MeasureTheory
open scoped ContDiff

def flow (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (Real.exp s*p.1,Real.exp (-s)*p.2)

theorem flow_initial (p : ℝ × ℝ) : flow 0 p=p := by simp [flow]
theorem flow_composition (s t : ℝ) (p : ℝ × ℝ) : flow s (flow t p)=flow (s+t) p := by
  simp [flow,Real.exp_add,neg_add]; constructor <;> ring

theorem flow_first_deriv (p : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => (flow s p).1) (flow s p).1 s :=
  (Real.hasDerivAt_exp s).mul_const p.1

theorem flow_second_deriv (p : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => (flow s p).2) (-(flow s p).2) s := by
  convert (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).mul_const p.2) using 1
  simp [flow]

theorem flow_second_fraction (p : ℝ × ℝ) (s : ℝ) : (flow s p).2=p.2/Real.exp s := by
  rw [flow,Real.exp_neg]; ring

theorem preserves_area_factor (s : ℝ) : Real.exp s * Real.exp (-s) = 1 := by
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

def characteristic (ρ : Measure (ℝ × ℝ)) (t : ℝ) : ℂ :=
  ∫ p, Complex.exp (Complex.I*((t*p.1:ℝ):ℂ)) ∂ρ

theorem characteristic_pushforward (ρ : Measure (ℝ × ℝ)) (s t : ℝ) :
    characteristic (Measure.map (flow s) ρ) t=characteristic ρ (Real.exp s*t) := by
  have hm : Measurable (flow s) := by unfold flow; fun_prop
  have hf : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I*((t*p.1:ℝ):ℂ))) := by fun_prop
  unfold characteristic
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with p
  congr 2
  simp [flow]
  ring

def E (f : ℝ → ℂ) (t : ℝ) := t • deriv f t
def Epower (n : ℕ) (f : ℝ → ℂ) : ℝ → ℂ := (E^[n]) f

theorem E_smooth (f : ℝ → ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (E f) := by
  have h := (contDiff_infty_iff_deriv.mp hf).2
  unfold E
  exact contDiff_id.smul h

theorem Epower_smooth (n : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (Epower n f) := by
  induction n with
  | zero => simpa [Epower] using hf
  | succ n ih =>
    rw [Epower,Function.iterate_succ_apply']
    exact E_smooth _ ih

theorem deriv_dilation (f : ℝ → ℂ) (hf : Differentiable ℝ f) (s t : ℝ) :
    deriv (fun s => f (Real.exp s*t)) s=E f (Real.exp s*t) := by
  exact ((hf _).hasDerivAt.scomp s ((Real.hasDerivAt_exp s).mul_const t)).deriv

theorem all_order_dilation (n : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (t : ℝ) :
    iteratedDeriv n (fun s => f (Real.exp s*t)) = fun s => Epower n f (Real.exp s*t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    rw [deriv_dilation _ (contDiff_infty_iff_deriv.mp (Epower_smooth n f hf)).1]
    change E ((E^[n]) f) (Real.exp s*t) = ((E^[n+1]) f) (Real.exp s*t)
    rw [Function.iterate_succ_apply']

theorem generator_at_zero (n : ℕ) (f : ℝ → ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (t : ℝ) :
    iteratedDeriv n (fun s => f (Real.exp s*t)) 0=Epower n f t := by
  rw [all_order_dilation n f hf]
  simp

end M15.Semantic502Batch4.Hamilton

/- New direct manuscript bridge: Contact -/

noncomputable section
namespace M15.Semantic502Batch4.Contact

def kramerX (h u : ℝ) := h*u^2
def kramerY (h u : ℝ) := h*(1-u)^2
def cubicValue (h u : ℝ) := kramerX h u ^ 3+kramerY h u ^ 3

theorem contact_derivative (h u : ℝ) :
    HasDerivAt (cubicValue h) (6*h^3*(u^5-(1-u)^5)) u := by
  unfold cubicValue kramerX kramerY
  convert (((((hasDerivAt_id u).pow 2).const_mul h).pow 3).add
    ((((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).pow 2).const_mul h |>.pow 3)) using 1
  simp
  ring

theorem fifth_difference (u : ℝ) :
    u^5-(1-u)^5=(2*u-1)*((u-1/2)^4+ (5/2)*(u-1/2)^2+5/16) := by ring

theorem tangency_unique (h u : ℝ) (hh:0<h) (hs : deriv (cubicValue h) u=0)
    (hv : cubicValue h u=432) : h=24 ∧ u=1/2 := by
  rw [(contact_derivative h u).deriv, fifth_difference] at hs
  have hp : 0<(u-1/2)^4+(5/2)*(u-1/2)^2+5/16 := by positivity
  have h0 : 6*h^3 ≠ 0 := by positivity
  have hh1 : 2*u-1=0 := by
    have h1 := (mul_eq_zero.mp hs).resolve_left h0
    exact (mul_eq_zero.mp h1).resolve_right hp.ne'
  have hu : u=1/2 := by linarith
  subst u
  unfold cubicValue kramerX kramerY at hv
  have hprod : (h-24)*(h^2+24*h+576)=0 := by nlinarith [hv]
  have hp2 : 0<h^2+24*h+576 := by positivity
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hp2.ne'),rfl⟩

theorem contact_at_six : kramerX 24 (1/2)=6 ∧ kramerY 24 (1/2)=6 ∧
    cubicValue 24 (1/2)=432 ∧ deriv (cubicValue 24) (1/2)=0 := by
  rw [(contact_derivative 24 (1/2)).deriv]
  norm_num [kramerX,kramerY,cubicValue]

theorem contact_jet (t : ℝ) : cubicValue 24 ((1+t)/2)-432 =
    432*t^2*(t^4+15*t^2+15) := by
  unfold cubicValue kramerX kramerY
  ring

theorem strict_contact (t : ℝ) (ht : t≠0) : 432<cubicValue 24 ((1+t)/2) := by
  have h:=contact_jet t
  have hp : 0<432*t^2*(t^4+15*t^2+15) := by positivity
  linarith

theorem projective_mordell (x y z : ℚ) :
    (9*(x-y))^2*(x+y)-(36*z)^3+27*(x+y)^3=108*(x^3+y^3-432*z^3) := by ring

theorem affine_mordell (x y : ℝ) (hs:x+y≠0) (h:x^3+y^3=432) :
    (9*(x-y)/(x+y))^2=(36/(x+y))^3-27 := by
  field_simp
  nlinarith [congrArg (fun t : ℝ => 108*t) h]

end M15.Semantic502Batch4.Contact

/- New direct manuscript bridge: Selection -/

noncomputable section
namespace M15.Semantic502Batch4.Selection

-- Scalar matrix-element derivative of the given reflection conjugacy.
theorem odd_reflection_derivative (f g : ℝ → ℝ) (v w p q : ℝ)
    (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0)
    (h : ∀ t, f (-t)=p*q*g t) : -v=p*q*w := by
  have hneg : HasDerivAt (fun t:ℝ => -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
  have hl := hf.comp_of_eq 0 hneg (by simp)
  have hr := hg.const_mul (p*q)
  have hd : HasDerivAt (fun t => f (-t)) (p*q*w) 0 := by
    convert hr using 1
    funext t
    exact h t
  have he := hl.unique hd
  simpa using he

theorem same_parity_vanish (f : ℝ → ℝ) (v p : ℝ) (hf:HasDerivAt f v 0)
    (hp : p=1 ∨ p= -1) (h : ∀ t, f (-t)=p*p*f t) : v=0 := by
  have hz := odd_reflection_derivative f f v v p p hf hf h
  rcases hp with rfl|rfl <;> norm_num at hz <;> linarith

theorem dilation_opposite_vanish (v p q : ℝ) (hp : p=1 ∨ p= -1)
    (hq : q=1 ∨ q= -1) (hne : p≠q) (h : v=p*q*v) : v=0 := by
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> norm_num at h hne ⊢ <;> linarith

theorem complex_even_derivative_zero (f : ℝ → ℂ) (v : ℂ)
    (hf : HasDerivAt f v 0) (h : ∀ t, f (-t)=f t) : v=0 := by
  have hn : HasDerivAt (fun t:ℝ => -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
  have hl := hf.scomp_of_eq 0 hn (by simp)
  have hr : HasDerivAt (fun t => f (-t)) v 0 := by
    convert hf using 1
    funext t
    exact h t
  have hz : -v=v := by simpa using hl.unique hr
  linear_combination (-1/2:ℂ)*hz

theorem complex_dilation_opposite (z : ℂ) (h : z= -z) : z=0 := by
  linear_combination (1/2:ℂ)*h

theorem charge_speed_lt (v Q q inertia : ℝ) (hv:0≤v) (hI : 0 < inertia)
    (h:Q^2>v^2+q^2/inertia) : v < |Q| := by
  have hn : 0≤q^2/inertia := by positivity
  by_contra! hb
  nlinarith [sq_abs Q,abs_nonneg Q,mul_nonneg (sub_nonneg.mpr hb) (by positivity : 0≤v+|Q|)]

theorem allowable_interval (a b theta0 Q : ℝ)
    (hab:a≤b) (ha:|theta0+Q*a|≤Real.pi/2) (hb:|theta0+Q*b|≤Real.pi/2) (hQ:Q≠0) :
    b-a≤Real.pi/|Q| := by
  have h1 : |(theta0+Q*b)-(theta0+Q*a)|≤Real.pi := by
    calc
      _ ≤ |theta0+Q*b|+|theta0+Q*a| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [show theta0+Q*b-(theta0+Q*a)=Q*(b-a) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  exact (le_div_iff₀ (abs_pos.mpr hQ)).2 (by linarith [mul_comm (b-a) |Q|])

theorem single_excursion_length (a b theta0 Q v q inertia : ℝ)
    (hab:a≤b) (ha:|theta0+Q*a|≤Real.pi/2) (hb:|theta0+Q*b|≤Real.pi/2)
    (hv:0≤v) (hI : 0 < inertia) (h:Q^2>v^2+q^2/inertia) :
    v*(b-a)≤Real.pi*v/|Q| ∧ Real.pi*v/|Q|<Real.pi := by
  have hspeed := charge_speed_lt v Q q inertia hv hI h
  have hQ : Q≠0 := by intro hz; rw [hz,abs_zero] at hspeed; linarith
  have hlen := allowable_interval a b theta0 Q hab ha hb hQ
  constructor
  · calc
      _ ≤ v*(Real.pi/|Q|) := mul_le_mul_of_nonneg_left hlen hv
      _ = _ := by ring
  · apply (div_lt_iff₀ (abs_pos.mpr hQ)).2
    exact mul_lt_mul_of_pos_left hspeed Real.pi_pos

theorem gold_perimeter_bound (A L : ℝ) (hA:Real.pi≤A) (hL:0≤L)
    (hiso:A^2+4*Real.pi*A≤L^2) : Real.pi*Real.sqrt 5≤L := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hpi := Real.pi_pos
  have hp : 0≤(A-Real.pi)*(A+5*Real.pi) := mul_nonneg (sub_nonneg.mpr hA) (by linarith)
  have hG : 0≤Real.pi*Real.sqrt 5 := by positivity
  have hsq : (Real.pi*Real.sqrt 5)^2 = 5*Real.pi^2 := by rw [mul_pow,hs]; ring
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (by linarith : 0<Real.pi*Real.sqrt 5+L)]

theorem gold_perimeter_strict_area (A L : ℝ) (hA:Real.pi<A) (hL:0≤L)
    (hiso:A^2+4*Real.pi*A≤L^2) : Real.pi*Real.sqrt 5<L := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hpi := Real.pi_pos
  have hp : 0<(A-Real.pi)*(A+5*Real.pi) := mul_pos (sub_pos.mpr hA) (by linarith)
  have hG : 0≤Real.pi*Real.sqrt 5 := by positivity
  have hsq : (Real.pi*Real.sqrt 5)^2 = 5*Real.pi^2 := by rw [mul_pow,hs]; ring
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0≤Real.pi*Real.sqrt 5+L)]

theorem golden_excursion_obstruction (a b theta0 Q v q inertia A : ℝ)
    (hab:a≤b) (ha:|theta0+Q*a|≤Real.pi/2) (hb:|theta0+Q*b|≤Real.pi/2)
    (hv:0≤v) (hI : 0 < inertia) (h:Q^2>v^2+q^2/inertia) (hA:Real.pi≤A) :
    ¬ A^2+4*Real.pi*A ≤ (v*(b-a))^2 := by
  intro hbad
  have hlen := single_excursion_length a b theta0 Q v q inertia hab ha hb hv hI h
  have hlarge := gold_perimeter_bound A (v*(b-a)) hA (mul_nonneg hv (sub_nonneg.mpr hab)) hbad
  have hs : 1≤Real.sqrt 5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) Real.pi_pos.le]

end M15.Semantic502Batch4.Selection

#print axioms M15.Semantic502Batch4.Agnesi.upper_hasDeriv
#print axioms M15.Semantic502Batch4.Agnesi.dupper_hasDeriv
#print axioms M15.Semantic502Batch4.Agnesi.upper_deriv
#print axioms M15.Semantic502Batch4.Agnesi.upper_second
#print axioms M15.Semantic502Batch4.Agnesi.lower_deriv
#print axioms M15.Semantic502Batch4.Agnesi.lower_second
#print axioms M15.Semantic502Batch4.Agnesi.endpoint_jet
#print axioms M15.Semantic502Batch4.Agnesi.sq_sqrt_five
#print axioms M15.Semantic502Batch4.Agnesi.endpoint_curvature
#print axioms M15.Semantic502Batch4.Agnesi.both_endpoint_curvatures
#print axioms M15.Semantic502Batch4.Agnesi.endpoint_radii
#print axioms M15.Semantic502Batch4.Agnesi.circle_difference
#print axioms M15.Semantic502Batch4.Agnesi.upper_nonnegative
#print axioms M15.Semantic502Batch4.Agnesi.disk_in_lens
#print axioms M15.Semantic502Batch4.Agnesi.circle_strict_except_origin
#print axioms M15.Semantic502Batch4.Agnesi.circleUpper_jet
#print axioms M15.Semantic502Batch4.Agnesi.osculation_upper
#print axioms M15.Semantic502Batch4.Agnesi.lens_height_integral
#print axioms M15.Semantic502Batch4.Agnesi.residual_area
#print axioms M15.Semantic502Batch4.Agnesi.half_angle_cos
#print axioms M15.Semantic502Batch4.Agnesi.interior_angle
#print axioms M15.Semantic502Batch4.Agnesi.cm_angle
#print axioms M15.Semantic502Batch4.Agnesi.cm_cube
#print axioms M15.Semantic502Batch4.Agnesi.cm_radius_root
#print axioms M15.Semantic502Batch4.Agnesi.cm_curvature_root
#print axioms M15.Semantic502Batch4.Agnesi.disk_height_integral
#print axioms M15.Semantic502Batch4.Agnesi.lens_minus_disk_area
#print axioms M15.Semantic502Batch4.Spin.exp_half_square
#print axioms M15.Semantic502Batch4.Spin.axial1_char
#print axioms M15.Semantic502Batch4.Spin.axial2_char
#print axioms M15.Semantic502Batch4.Spin.axial1_neg_char
#print axioms M15.Semantic502Batch4.Spin.axial2_neg_char
#print axioms M15.Semantic502Batch4.Spin.exp_cos_sum
#print axioms M15.Semantic502Batch4.Spin.exp_inverse_product
#print axioms M15.Semantic502Batch4.Spin.positive_axial_polynomial
#print axioms M15.Semantic502Batch4.Spin.four_axial_polynomial
#print axioms M15.Semantic502Batch4.Spin.mixed_sq
#print axioms M15.Semantic502Batch4.Spin.endpoint_nilpotent
#print axioms M15.Semantic502Batch4.Spin.endpoint_nonzero
#print axioms M15.Semantic502Batch4.Spin.endpoint_matrix
#print axioms M15.Semantic502Batch4.Frame.inverse_coframe
#print axioms M15.Semantic502Batch4.Frame.actual_coframe_derivative
#print axioms M15.Semantic502Batch4.Frame.differential_connection
#print axioms M15.Semantic502Batch4.Frame.rot_inverse
#print axioms M15.Semantic502Batch4.Frame.traceNorm_explicit
#print axioms M15.Semantic502Batch4.Frame.traceNorm_rot
#print axioms M15.Semantic502Batch4.Frame.J_rot
#print axioms M15.Semantic502Batch4.Frame.skew_coordinate
#print axioms M15.Semantic502Batch4.Frame.trace_metric
#print axioms M15.Semantic502Batch4.Frame.rotated_trace_metric
#print axioms M15.Semantic502Batch4.Frame.right_marking
#print axioms M15.Semantic502Batch4.Fermat.forward_polynomial
#print axioms M15.Semantic502Batch4.Fermat.backward_polynomial
#print axioms M15.Semantic502Batch4.Fermat.backward_forward
#print axioms M15.Semantic502Batch4.Fermat.forward_backward
#print axioms M15.Semantic502Batch4.Fermat.forward_scale
#print axioms M15.Semantic502Batch4.Fermat.backward_scale
#print axioms M15.Semantic502Batch4.Fermat.scale_one
#print axioms M15.Semantic502Batch4.Fermat.scale_mul
#print axioms M15.Semantic502Batch4.Fermat.scale_zeroH
#print axioms M15.Semantic502Batch4.Fermat.scale_ne_zeroH
#print axioms M15.Semantic502Batch4.Fermat.forward_ne_zero
#print axioms M15.Semantic502Batch4.Fermat.backward_ne_zero
#print axioms M15.Semantic502Batch4.Fermat.projective_left_inverse
#print axioms M15.Semantic502Batch4.Fermat.projective_right_inverse
#print axioms M15.Semantic502Batch4.Fermat.infinity_image
#print axioms M15.Semantic502Batch4.Fermat.positive_arc_start
#print axioms M15.Semantic502Batch4.Fermat.positive_arc_end
#print axioms M15.Semantic502Batch4.Fermat.tangent_triple
#print axioms M15.Semantic502Batch4.Fermat.torsion_point_on_curve
#print axioms M15.Semantic502Batch4.Fermat.differential_fermat
#print axioms M15.Semantic502Batch4.Fermat.minimal_model
#print axioms M15.Semantic502Batch4.Fermat.minimal_differential
#print axioms M15.Semantic502Batch4.Fermat.isogeny_polynomial
#print axioms M15.Semantic502Batch4.Fermat.isogeny_affine
#print axioms M15.Semantic502Batch4.Fermat.isogeny_differential_factor
#print axioms M15.Semantic502Batch4.Fermat.variance432
#print axioms M15.Semantic502Batch4.Fermat.g3_scale
#print axioms M15.Semantic502Batch4.Fermat.discriminant432
#print axioms M15.Semantic502Batch4.Fermat.odd_scale
#print axioms M15.Semantic502Batch4.Fermat.even_scale
#print axioms M15.Semantic502Batch4.Fermat.square_even_scale
#print axioms M15.Semantic502Batch4.Fermat.period_compensation
#print axioms M15.Semantic502Batch4.Fermat.variance_degree_scale
#print axioms M15.Semantic502Batch4.Fermat.fermat_model_rewrite
#print axioms M15.Semantic502Batch4.Fermat.odd_radical_identity
#print axioms M15.Semantic502Batch4.Fermat.even_radical_identity
#print axioms M15.Semantic502Batch4.Fermat.eulerian_pi_value
#print axioms M15.Semantic502Batch4.Fermat.isogeny_actual_deriv
#print axioms M15.Semantic502Batch4.Fermat.isogeny_actual_differential
#print axioms M15.Semantic502Batch4.Hamilton.flow_initial
#print axioms M15.Semantic502Batch4.Hamilton.flow_composition
#print axioms M15.Semantic502Batch4.Hamilton.flow_first_deriv
#print axioms M15.Semantic502Batch4.Hamilton.flow_second_deriv
#print axioms M15.Semantic502Batch4.Hamilton.flow_second_fraction
#print axioms M15.Semantic502Batch4.Hamilton.preserves_area_factor
#print axioms M15.Semantic502Batch4.Hamilton.characteristic_pushforward
#print axioms M15.Semantic502Batch4.Hamilton.E_smooth
#print axioms M15.Semantic502Batch4.Hamilton.Epower_smooth
#print axioms M15.Semantic502Batch4.Hamilton.deriv_dilation
#print axioms M15.Semantic502Batch4.Hamilton.all_order_dilation
#print axioms M15.Semantic502Batch4.Hamilton.generator_at_zero
#print axioms M15.Semantic502Batch4.Contact.contact_derivative
#print axioms M15.Semantic502Batch4.Contact.fifth_difference
#print axioms M15.Semantic502Batch4.Contact.tangency_unique
#print axioms M15.Semantic502Batch4.Contact.contact_at_six
#print axioms M15.Semantic502Batch4.Contact.contact_jet
#print axioms M15.Semantic502Batch4.Contact.strict_contact
#print axioms M15.Semantic502Batch4.Contact.projective_mordell
#print axioms M15.Semantic502Batch4.Contact.affine_mordell
#print axioms M15.Semantic502Batch4.Selection.odd_reflection_derivative
#print axioms M15.Semantic502Batch4.Selection.same_parity_vanish
#print axioms M15.Semantic502Batch4.Selection.dilation_opposite_vanish
#print axioms M15.Semantic502Batch4.Selection.complex_even_derivative_zero
#print axioms M15.Semantic502Batch4.Selection.complex_dilation_opposite
#print axioms M15.Semantic502Batch4.Selection.charge_speed_lt
#print axioms M15.Semantic502Batch4.Selection.allowable_interval
#print axioms M15.Semantic502Batch4.Selection.single_excursion_length
#print axioms M15.Semantic502Batch4.Selection.gold_perimeter_bound
#print axioms M15.Semantic502Batch4.Selection.gold_perimeter_strict_area
#print axioms M15.Semantic502Batch4.Selection.golden_excursion_obstruction
