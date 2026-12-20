import Mathlib

/-!
M15 20261219, Corollary "Trace-class Birman--Schwinger operator of the throat".
This module certifies the exact scalar trace normalisation and finite-mode
Fredholm-product inequalities underlying the stated determinant bound.
Trace-class/self-adjoint operator construction is not claimed here.
-/
noncomputable section
namespace Manuscript15.EllisSection20BirmanSchwinger

def throatIntegral (a : ℝ) : ℝ := Real.pi/(2*a)

def bsTrace (a eta : ℝ) : ℝ := throatIntegral a/(2*eta)

def detUpper (a eta : ℝ) : ℝ := Real.exp (bsTrace a eta)

def twoModeDet (x y : ℝ) : ℝ := (1+x)*(1+y)

def threeModeDet (x y z : ℝ) : ℝ := (1+x)*(1+y)*(1+z)

theorem throatIntegral_positive (a : ℝ) (ha : 0 < a) :
    0 < throatIntegral a := by
  unfold throatIntegral
  positivity

theorem bsTrace_from_integral (a eta : ℝ) :
    bsTrace a eta = throatIntegral a/(2*eta) := by
  rfl

theorem bsTrace_closed (a eta : ℝ) (ha : a ≠ 0) (heta : eta ≠ 0) :
    bsTrace a eta = Real.pi/(4*a*eta) := by
  unfold bsTrace throatIntegral
  field_simp [ha, heta]
  <;> ring

theorem bsTrace_positive (a eta : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    0 < bsTrace a eta := by
  unfold bsTrace
  exact div_pos (throatIntegral_positive a ha) (by positivity)

theorem bsTrace_scale_a (a eta k : ℝ)
    (ha : a ≠ 0) (heta : eta ≠ 0) (hk : k ≠ 0) :
    bsTrace (k*a) eta = bsTrace a eta / k := by
  rw [bsTrace_closed (k*a) eta (mul_ne_zero hk ha) heta,
      bsTrace_closed a eta ha heta]
  field_simp [hk, ha, heta]
  <;> ring

theorem bsTrace_scale_eta (a eta k : ℝ)
    (ha : a ≠ 0) (heta : eta ≠ 0) (hk : k ≠ 0) :
    bsTrace a (k*eta) = bsTrace a eta / k := by
  rw [bsTrace_closed a (k*eta) ha (mul_ne_zero hk heta),
      bsTrace_closed a eta ha heta]
  field_simp [hk, ha, heta]
  <;> ring

theorem bsTrace_joint_scale (a eta k : ℝ)
    (ha : a ≠ 0) (heta : eta ≠ 0) (hk : k ≠ 0) :
    bsTrace (k*a) (eta/k) = bsTrace a eta := by
  rw [bsTrace_closed (k*a) (eta/k) (mul_ne_zero hk ha)
      (div_ne_zero heta hk),
      bsTrace_closed a eta ha heta]
  field_simp [hk, ha, heta]
  <;> ring

theorem bsTrace_at_unit :
    bsTrace 1 1 = Real.pi/4 := by
  unfold bsTrace throatIntegral
  ring

theorem detUpper_positive (a eta : ℝ) :
    0 < detUpper a eta := by
  exact Real.exp_pos _

theorem detUpper_gt_one (a eta : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    1 < detUpper a eta := by
  unfold detUpper
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (bsTrace_positive a eta ha heta)

theorem oneMode_exp_bound (x : ℝ) :
    1+x ≤ Real.exp x := by
  simpa [add_comm] using Real.add_one_le_exp x

theorem twoModeDet_nonnegative (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ twoModeDet x y := by
  unfold twoModeDet
  positivity

theorem twoModeDet_ge_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ twoModeDet x y := by
  unfold twoModeDet
  nlinarith [mul_nonneg hx hy]

theorem twoModeDet_exp_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    twoModeDet x y ≤ Real.exp (x+y) := by
  unfold twoModeDet
  have hxexp : 1+x ≤ Real.exp x := by
    simpa [add_comm] using Real.add_one_le_exp x
  have hyexp : 1+y ≤ Real.exp y := by
    simpa [add_comm] using Real.add_one_le_exp y
  calc
    (1+x)*(1+y) ≤ Real.exp x*(1+y) :=
      mul_le_mul_of_nonneg_right hxexp (by linarith)
    _ ≤ Real.exp x*Real.exp y :=
      mul_le_mul_of_nonneg_left hyexp (Real.exp_pos x).le
    _ = Real.exp (x+y) := by rw [Real.exp_add]

theorem threeModeDet_exp_bound (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    threeModeDet x y z ≤ Real.exp (x+y+z) := by
  unfold threeModeDet
  have hxy := twoModeDet_exp_bound x y hx hy
  unfold twoModeDet at hxy
  have hzexp : 1+z ≤ Real.exp z := by
    simpa [add_comm] using Real.add_one_le_exp z
  calc
    (1+x)*(1+y)*(1+z) ≤ Real.exp (x+y)*(1+z) :=
      mul_le_mul_of_nonneg_right hxy (by linarith)
    _ ≤ Real.exp (x+y)*Real.exp z :=
      mul_le_mul_of_nonneg_left hzexp (Real.exp_pos (x+y)).le
    _ = Real.exp (x+y+z) := by rw [← Real.exp_add]

theorem twoModeDet_bounded_by_trace (a eta x y : ℝ)
    (ha : 0 < a) (heta : 0 < eta)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ bsTrace a eta) :
    twoModeDet x y ≤ detUpper a eta := by
  have h1 := twoModeDet_exp_bound x y hx hy
  have h2 := Real.exp_le_exp.mpr hs
  exact le_trans h1 h2

theorem bsTrace_product_form (a eta : ℝ) (ha : a ≠ 0) (heta : eta ≠ 0) :
    bsTrace a eta = Real.pi/(4*(a*eta)) := by
  rw [bsTrace_closed a eta ha heta]
  ring

theorem same_product_same_trace (a eta A H : ℝ)
    (ha : a ≠ 0) (heta : eta ≠ 0) (hA : A ≠ 0) (hH : H ≠ 0)
    (hprod : a*eta = A*H) :
    bsTrace a eta = bsTrace A H := by
  rw [bsTrace_product_form a eta ha heta,
      bsTrace_product_form A H hA hH,
      hprod]

theorem bsTrace_target (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    bsTrace a (Real.pi/(4*a*t)) = t := by
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have he : Real.pi/(4*a*t) ≠ 0 := by positivity
  rw [bsTrace_closed a (Real.pi/(4*a*t)) (ne_of_gt ha) he]
  field_simp [hp, ne_of_gt ha, ne_of_gt ht]
  <;> ring

theorem detUpper_at_target (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    detUpper a (Real.pi/(4*a*t)) = Real.exp t := by
  unfold detUpper
  rw [bsTrace_target a t ha ht]

end Manuscript15.EllisSection20BirmanSchwinger

#print axioms Manuscript15.EllisSection20BirmanSchwinger.throatIntegral_positive
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_from_integral
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_closed
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_positive
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_scale_a
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_scale_eta
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_joint_scale
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_at_unit
#print axioms Manuscript15.EllisSection20BirmanSchwinger.detUpper_positive
#print axioms Manuscript15.EllisSection20BirmanSchwinger.detUpper_gt_one
#print axioms Manuscript15.EllisSection20BirmanSchwinger.oneMode_exp_bound
#print axioms Manuscript15.EllisSection20BirmanSchwinger.twoModeDet_nonnegative
#print axioms Manuscript15.EllisSection20BirmanSchwinger.twoModeDet_ge_one
#print axioms Manuscript15.EllisSection20BirmanSchwinger.twoModeDet_exp_bound
#print axioms Manuscript15.EllisSection20BirmanSchwinger.threeModeDet_exp_bound
#print axioms Manuscript15.EllisSection20BirmanSchwinger.twoModeDet_bounded_by_trace
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_product_form
#print axioms Manuscript15.EllisSection20BirmanSchwinger.same_product_same_trace
#print axioms Manuscript15.EllisSection20BirmanSchwinger.bsTrace_target
#print axioms Manuscript15.EllisSection20BirmanSchwinger.detUpper_at_target
