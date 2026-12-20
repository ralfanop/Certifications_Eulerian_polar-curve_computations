import Mathlib

/-!
M15 20261219 SECTION19_ELLIS_BRONNIKOV_COMPLETE, source 15.tex
SHA256 edf5736b09849166cc9fcdb449cf0e39c069b247d0e484afa921bd3df9d4c9d4.
Supports Proposition "Two-scale throat overlap" by exact scalar reductions.
The elliptic-integral evaluation itself is not claimed here.
-/
noncomputable section
namespace Manuscript15.EllisSection20Overlap

def throatV (a ell : ℝ) : ℝ := a^2 / (a^2 + ell^2)^2

def normalizedV (a ell : ℝ) : ℝ := throatV a ell / throatV a 0

def twoScaleProduct (a c x : ℝ) : ℝ :=
  normalizedV a (a*x) * normalizedV (a*c) (a*x)

def quarticCore (c x : ℝ) : ℝ := (1+x^2) * (c^2+x^2)

def overlapRootSq (c x : ℝ) : ℝ := c^2 / quarticCore c x

theorem throatV_zero (a : ℝ) (ha : a ≠ 0) :
    throatV a 0 = 1/a^2 := by
  unfold throatV
  field_simp [ha]
  <;> ring

theorem throatV_even (a ell : ℝ) :
    throatV a (-ell) = throatV a ell := by
  simp [throatV, neg_sq]

theorem throatV_positive (a ell : ℝ) (ha : a ≠ 0) :
    0 < throatV a ell := by
  unfold throatV
  have ha2 : 0 < a^2 := by positivity
  have hs : 0 < a^2 + ell^2 := by nlinarith [sq_nonneg ell]
  exact div_pos ha2 (pow_pos hs 2)

theorem throatV_scale (a ell k : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    throatV (k*a) (k*ell) = throatV a ell / k^2 := by
  unfold throatV
  have hs : a^2 + ell^2 ≠ 0 := by
    have : 0 < a^2 + ell^2 := by positivity
    exact ne_of_gt this
  field_simp [ha, hk, hs]
  <;> ring

theorem normalizedV_zero (a : ℝ) (ha : a ≠ 0) :
    normalizedV a 0 = 1 := by
  unfold normalizedV
  have hv := throatV_positive a 0 ha
  field_simp [ne_of_gt hv]

theorem normalizedV_scaled (a x : ℝ) (ha : a ≠ 0) :
    normalizedV a (a*x) = 1/(1+x^2)^2 := by
  unfold normalizedV throatV
  have h1 : a^2 + (a*x)^2 ≠ 0 := by positivity
  have h2 : 1+x^2 ≠ 0 := by positivity
  field_simp [ha, h1, h2]
  <;> ring

theorem normalizedV_second_scale (a c x : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    normalizedV (a*c) (a*x) = c^4/(c^2+x^2)^2 := by
  unfold normalizedV throatV
  have hac : a*c ≠ 0 := mul_ne_zero ha hc
  have h1 : (a*c)^2 + (a*x)^2 ≠ 0 := by positivity
  have h2 : c^2+x^2 ≠ 0 := by positivity
  field_simp [ha, hc, hac, h1, h2]
  <;> ring

theorem twoScaleProduct_formula (a c x : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    twoScaleProduct a c x =
      c^4 / ((1+x^2)^2 * (c^2+x^2)^2) := by
  unfold twoScaleProduct
  rw [normalizedV_scaled a x ha, normalizedV_second_scale a c x ha hc]
  have h1 : 1+x^2 ≠ 0 := by positivity
  have h2 : c^2+x^2 ≠ 0 := by positivity
  field_simp [h1, h2]
  <;> ring

theorem twoScaleProduct_even (a c x : ℝ) :
    twoScaleProduct a c (-x) = twoScaleProduct a c x := by
  unfold twoScaleProduct normalizedV throatV
  ring_nf

theorem quarticCore_even (c x : ℝ) :
    quarticCore c (-x) = quarticCore c x := by
  simp [quarticCore, neg_sq]

theorem quarticCore_positive (c x : ℝ) (hc : c ≠ 0) :
    0 < quarticCore c x := by
  unfold quarticCore
  have h1 : 0 < 1+x^2 := by positivity
  have h2 : 0 < c^2+x^2 := by positivity
  exact mul_pos h1 h2

theorem overlapRootSq_positive (c x : ℝ) (hc : c ≠ 0) :
    0 < overlapRootSq c x := by
  unfold overlapRootSq
  exact div_pos (by positivity) (quarticCore_positive c x hc)

theorem overlapRootSq_square (c x : ℝ) (hc : c ≠ 0) :
    overlapRootSq c x ^ 2 =
      c^4 / ((1+x^2)^2 * (c^2+x^2)^2) := by
  unfold overlapRootSq quarticCore
  have h1 : 1+x^2 ≠ 0 := by positivity
  have h2 : c^2+x^2 ≠ 0 := by positivity
  field_simp [h1, h2]
  <;> ring

theorem product_eq_overlapRootSq_square (a c x : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    twoScaleProduct a c x = overlapRootSq c x ^ 2 := by
  rw [twoScaleProduct_formula a c x ha hc, overlapRootSq_square c x hc]

theorem complement_nonnegative (b : ℝ) (hb : |b| ≤ 1) :
    0 ≤ 1-b^2 := by
  have h := abs_le.mp hb
  have hp : 0 ≤ (1-b)*(1+b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem complement_positive (b : ℝ) (hb : |b| < 1) :
    0 < 1-b^2 := by
  have h := abs_lt.mp hb
  have hp : 0 < (1-b)*(1+b) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem selfDual_square :
    (1/Real.sqrt 2 : ℝ)^2 = 1/2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem selfDual_complement :
    1-(1/Real.sqrt 2 : ℝ)^2 = 1/2 := by
  rw [selfDual_square]
  norm_num

theorem selfDual_ratio :
    (1/Real.sqrt 2 : ℝ) / (1/Real.sqrt 2) = 1 := by
  apply div_self
  positivity

theorem twoScale_scale_invariant (a c x k : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0) (hk : k ≠ 0) :
    twoScaleProduct (k*a) c x = twoScaleProduct a c x := by
  rw [twoScaleProduct_formula (k*a) c x (mul_ne_zero hk ha) hc,
      twoScaleProduct_formula a c x ha hc]

end Manuscript15.EllisSection20Overlap

#print axioms Manuscript15.EllisSection20Overlap.throatV_zero
#print axioms Manuscript15.EllisSection20Overlap.throatV_even
#print axioms Manuscript15.EllisSection20Overlap.throatV_positive
#print axioms Manuscript15.EllisSection20Overlap.throatV_scale
#print axioms Manuscript15.EllisSection20Overlap.normalizedV_zero
#print axioms Manuscript15.EllisSection20Overlap.normalizedV_scaled
#print axioms Manuscript15.EllisSection20Overlap.normalizedV_second_scale
#print axioms Manuscript15.EllisSection20Overlap.twoScaleProduct_formula
#print axioms Manuscript15.EllisSection20Overlap.twoScaleProduct_even
#print axioms Manuscript15.EllisSection20Overlap.quarticCore_even
#print axioms Manuscript15.EllisSection20Overlap.quarticCore_positive
#print axioms Manuscript15.EllisSection20Overlap.overlapRootSq_positive
#print axioms Manuscript15.EllisSection20Overlap.overlapRootSq_square
#print axioms Manuscript15.EllisSection20Overlap.product_eq_overlapRootSq_square
#print axioms Manuscript15.EllisSection20Overlap.complement_nonnegative
#print axioms Manuscript15.EllisSection20Overlap.complement_positive
#print axioms Manuscript15.EllisSection20Overlap.selfDual_square
#print axioms Manuscript15.EllisSection20Overlap.selfDual_complement
#print axioms Manuscript15.EllisSection20Overlap.selfDual_ratio
#print axioms Manuscript15.EllisSection20Overlap.twoScale_scale_invariant
