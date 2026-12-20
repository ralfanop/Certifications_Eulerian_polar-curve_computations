import Manuscript15.EulerianOctant20261203

noncomputable section
open Polynomial
namespace Manuscript15.EulerianOctantGolden20261203
open Manuscript15.EulerianOctant20261203

def phi : ℝ := (1+Real.sqrt 5)/2
def qstar : ℝ := phi⁻¹ ^ 2
def thetaStar : ℂ := 2 * Complex.I * (Real.log phi : ℂ)

theorem phi_gt_one : 1 < phi := by
  have h := Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)
  have hp := Real.sqrt_nonneg (5:ℝ)
  unfold phi
  nlinarith

theorem phi_quadratic : phi^2 = phi+1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)]

theorem phi_inverse : phi⁻¹ = phi-1 := by
  rw [← one_div]
  apply (div_eq_iff (show phi ≠ 0 by linarith [phi_gt_one])).2
  nlinarith [phi_quadratic]

theorem phi_sinh_log : Real.sinh (Real.log phi) = 1/2 := by
  rw [Real.sinh_log (show 0 < phi by linarith [phi_gt_one]),phi_inverse]
  ring

theorem golden_sine : Complex.sin (thetaStar/2) = Complex.I/2 := by
  have h : thetaStar/2 = (Real.log phi : ℂ)*Complex.I := by unfold thetaStar; ring
  rw [h,Complex.sin_mul_I,← Complex.ofReal_sinh,phi_sinh_log]
  push_cast
  ring

theorem golden_multiplier : 2*Complex.I*Complex.sin (thetaStar/2) = -1 := by
  rw [golden_sine]
  calc
    _ = Complex.I^2 := by ring
    _ = -1 := Complex.I_sq

theorem qstar_bounds : 0 < qstar ∧ qstar < 1 := by
  have hp : 0 < phi := by linarith [phi_gt_one]
  have hpos : 0 < phi⁻¹ := inv_pos.mpr hp
  have hlt : phi⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_iff₀ hp).2 (by simpa using phi_gt_one)
  unfold qstar
  exact ⟨by positivity,by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1+phi⁻¹ by linarith)]⟩

theorem qstar_closed : qstar = 1/phi^2 ∧ qstar = (3-Real.sqrt 5)/2 := by
  constructor
  · unfold qstar
    rw [inv_pow,one_div]
  · unfold qstar
    rw [phi_inverse]
    unfold phi
    nlinarith [Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)]

theorem qstar_sqrt : Real.sqrt qstar = phi⁻¹ := by
  unfold qstar
  rw [Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr (show 0 < phi by linarith [phi_gt_one]))]

theorem qstar_multiplier : (qstar-1)/Real.sqrt qstar = -1 := by
  rw [qstar_sqrt]
  have hp : phi⁻¹ ≠ 0 := inv_ne_zero (show phi ≠ 0 by linarith [phi_gt_one])
  apply (div_eq_iff hp).2
  unfold qstar
  rw [phi_inverse]
  nlinarith [phi_quadratic]

theorem qstar_unique (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (h : (q-1)/Real.sqrt q = -1) : q = qstar := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have he := (div_eq_iff hs.ne').1 h
  have hpoly : q^2-3*q+1=0 := by
    nlinarith [Real.sq_sqrt hq.le, congrArg (fun t : ℝ => t^2) he]
  have hs' : 0 < Real.sqrt qstar := Real.sqrt_pos.2 qstar_bounds.1
  have he' := (div_eq_iff hs'.ne').1 qstar_multiplier
  have hpoly' : qstar^2-3*qstar+1=0 := by
    nlinarith [Real.sq_sqrt qstar_bounds.1.le, congrArg (fun t : ℝ => t^2) he']
  have hf : (q-qstar)*(q+qstar-3)=0 := by nlinarith only [hpoly,hpoly']
  have hn : q+qstar-3 ≠ 0 := by linarith [qstar_bounds.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn)

/-- Centered algebraic transform in the q-coordinate. -/
theorem golden_row (p : ℂ[X]) (k : ℕ) (c : ℂ) :
    c * ((Real.sqrt qstar : ℝ) : ℂ)⁻¹^k * (row p k).eval (qstar : ℂ) =
      (-1:ℂ)^k * (c*p.eval (qstar : ℂ)) := by
  have h : ((Real.sqrt qstar : ℝ) : ℂ)⁻¹ * ((qstar : ℂ)-1) = -1 := by
    have hr : (Real.sqrt qstar)⁻¹ * (qstar-1) = -1 := by
      simpa only [div_eq_mul_inv,mul_comm] using qstar_multiplier
    exact_mod_cast hr
  rw [centred_row_factor,h]

theorem even_multiplier (w : ℂ) (m : ℕ) :
    (2*Complex.I*w)^(2*m) = (-4:ℂ)^m*w^(2*m) := by
  have h : (2*Complex.I*w)^2 = (-4:ℂ)*w^2 := by
    linear_combination (4*w^2)*Complex.I_sq
  rw [pow_mul,h,mul_pow,← pow_mul]

theorem catalan_term (w : ℂ) (m : ℕ) :
    (-1:ℂ)^m/(16:ℂ)^m * (Nat.choose (2*m) m : ℂ) * (2*Complex.I*w)^(2*m) =
      (Nat.choose (2*m) m : ℂ)/(4:ℂ)^m*w^(2*m) := by
  rw [even_multiplier]
  have hc : (-1:ℂ)^m/(16:ℂ)^m * (-4:ℂ)^m = 1/(4:ℂ)^m := by
    rw [← div_pow, ← mul_pow, one_div, ← inv_pow]
    congr 1
    norm_num
  calc
    _ = ((-1:ℂ)^m/(16:ℂ)^m * (-4:ℂ)^m) * (Nat.choose (2*m) m : ℂ) * w^(2*m) := by ring
    _ = _ := by rw [hc]; ring

def Lzero : ℝ := 2/Real.sqrt 5

theorem lipschitz_agnesi : Lzero^2 = agnesi (1/2) ∧
    agnesi (1/2) = 4/5 ∧ (4:ℝ)/5 = 432/540 := by
  have hs : (Real.sqrt 5)^2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
  unfold Lzero agnesi
  rw [div_pow,hs]
  norm_num

def Xstar : ℝ := 3*(20:ℝ)^(1/3:ℝ)
def Ystar : ℝ := 6*Real.sqrt 3

theorem fermat_point_powers : Xstar^3 = 540 ∧ Ystar^2 = 108 := by
  have hc : ((20:ℝ)^(1/3:ℝ))^3 = 20 := by
    convert Real.rpow_inv_natCast_pow (x := (20:ℝ)) (n := 3) (by norm_num) (by decide) using 1 <;> norm_num
  have hs : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · unfold Xstar
    rw [mul_pow,hc]
    norm_num
  · unfold Ystar
    rw [mul_pow,hs]
    norm_num

theorem fermat_point : Ystar^2 = Xstar^3-432 ∧ Ystar/Real.sqrt 432 = 1/2 := by
  have hp := fermat_point_powers
  constructor
  · rw [hp.1,hp.2]; norm_num
  · have hy : 0 < Ystar := by unfold Ystar; positivity
    have hs : 0 < Real.sqrt (432:ℝ) := by positivity
    have hh := Real.sq_sqrt (show 0 ≤ (432:ℝ) by norm_num)
    have he : 2*Ystar = Real.sqrt 432 := by
      have hsq : (2*Ystar)^2 = (Real.sqrt 432)^2 := by rw [mul_pow,hp.2,hh]; norm_num
      have hf : (2*Ystar-Real.sqrt 432)*(2*Ystar+Real.sqrt 432)=0 := by nlinarith only [hsq]
      have hn : 2*Ystar+Real.sqrt 432 ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn)
    apply (div_eq_iff hs.ne').2
    linarith

end Manuscript15.EulerianOctantGolden20261203

#print axioms Manuscript15.EulerianOctantGolden20261203.phi_gt_one
#print axioms Manuscript15.EulerianOctantGolden20261203.phi_quadratic
#print axioms Manuscript15.EulerianOctantGolden20261203.phi_inverse
#print axioms Manuscript15.EulerianOctantGolden20261203.phi_sinh_log
#print axioms Manuscript15.EulerianOctantGolden20261203.golden_sine
#print axioms Manuscript15.EulerianOctantGolden20261203.golden_multiplier
#print axioms Manuscript15.EulerianOctantGolden20261203.qstar_bounds
#print axioms Manuscript15.EulerianOctantGolden20261203.qstar_closed
#print axioms Manuscript15.EulerianOctantGolden20261203.qstar_sqrt
#print axioms Manuscript15.EulerianOctantGolden20261203.qstar_multiplier
#print axioms Manuscript15.EulerianOctantGolden20261203.qstar_unique
#print axioms Manuscript15.EulerianOctantGolden20261203.golden_row
#print axioms Manuscript15.EulerianOctantGolden20261203.even_multiplier
#print axioms Manuscript15.EulerianOctantGolden20261203.catalan_term
#print axioms Manuscript15.EulerianOctantGolden20261203.lipschitz_agnesi
#print axioms Manuscript15.EulerianOctantGolden20261203.fermat_point_powers
#print axioms Manuscript15.EulerianOctantGolden20261203.fermat_point
