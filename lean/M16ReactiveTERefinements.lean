import Manuscript16.ReactiveHolonomyV166

/-! M16 §14.4, equations (289), (295)–(297): consequences for
the scalar TE bound-mode profile and its complex normal flux.
This file works with the stated lossless phasor convention; it does not
assert a full Maxwell evolution or a new material dispersion law. -/
noncomputable section
open MeasureTheory Manuscript16.ReactiveHolonomy
namespace M16ReactiveTERefinements

def beta (o m X : ℝ) : ℝ := o*m/X
def decay (b z : ℝ) : ℝ := Real.exp (-(2*b*z))
def normalFlux (o m b A : ℝ) : ℂ := ⟨0, -b*A/(2*o*m)⟩
def tangentFlux (o m k A : ℝ) : ℝ := k*A/(2*o*m)
def excess (o m b A : ℝ) : ℝ := b^2*A/(2*o^2*m)

theorem beta_positive (o m X : ℝ) (ho : 0 < o) (hm : 0 < m) (hX : 0 < X) : 0 < beta o m X := by
  unfold beta
  positivity

theorem beta_boundary (o m X : ℝ) (hX : X ≠ 0) : X * beta o m X = o*m := by
  unfold beta
  field_simp [hX]
  <;> ring

theorem beta_impedance_inverse (o m X : ℝ) (ho : 0 < o) (hm : 0 < m) (hX : 0 < X) : o*m/beta o m X = X := by
  have hb := beta_positive o m X ho hm hX
  apply (div_eq_iff hb.ne').2
  exact (beta_boundary o m X hX.ne').symm

theorem beta_antitone (o m X Y : ℝ) (ho : 0 < o) (hm : 0 < m) (hX : 0 < X) (hXY : X < Y) : beta o m Y < beta o m X := by
  unfold beta
  exact div_lt_div_of_pos_left (mul_pos ho hm) hX hXY

theorem beta_scale_frequency (o m X c : ℝ) : beta (c*o) m X = c*beta o m X := by
  unfold beta
  ring

theorem beta_scale_impedance (o m X c : ℝ) (hc : c ≠ 0) : beta o m (c*X) = beta o m X/c := by
  unfold beta
  by_cases hX : X = 0
  · simp [hX]
  · field_simp [hX,hc] <;> ring

theorem decay_positive (b z : ℝ) : 0 < decay b z := by
  exact Real.exp_pos _

theorem decay_boundary (b : ℝ) : decay b 0 = 1 := by
  simp [decay]

theorem decay_shift (b z w : ℝ) : decay b (z+w) = decay b z*decay b w := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  ring

theorem decay_strict_antitone (b z w : ℝ) (hb : 0 < b) (hzw : z < w) : decay b w < decay b z := by
  unfold decay
  apply Real.exp_lt_exp.mpr
  nlinarith [mul_pos hb (sub_pos.mpr hzw)]

theorem decay_le_boundary (b z : ℝ) (hb : 0 ≤ b) (hz : 0 ≤ z) : decay b z ≤ 1 := by
  unfold decay
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hb hz])

theorem decay_square_profile (b z : ℝ) : (Real.exp (-b*z))^2 = decay b z := by
  unfold decay
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

theorem decay_derivative (b z : ℝ) : HasDerivAt (decay b) (-(2*b)*decay b z) z := by
  have h := ((hasDerivAt_id z).const_mul (-(2*b))).exp
  have he : decay b = (fun x : ℝ => Real.exp (-(2*b) * id x)) := by
    funext x
    simp only [decay,id_eq,neg_mul]
  rw [he]
  have hh : HasDerivAt (fun x : ℝ => Real.exp (-(2*b) * id x)) (Real.exp (-(2*b) * z) * -(2*b)) z := by
    simpa only [id_eq, mul_one, one_mul] using h
  simpa only [id_eq] using (show HasDerivAt (fun x : ℝ => Real.exp (-(2*b) * id x)) (-(2*b) * Real.exp (-(2*b) * z)) z from (by rw [mul_comm (-(2*b))]; exact hh))

theorem decay_integral (b : ℝ) (hb : 0 < b) : (∫ z : ℝ in Set.Ioi 0, decay b z) = 1/(2*b) := by
  exact te_decay_integral b hb

theorem normalFlux_real_zero (o m b A : ℝ) : (normalFlux o m b A).re = 0 := by
  rfl

theorem normalFlux_imaginary (o m b A : ℝ) : (normalFlux o m b A).im = -b*A/(2*o*m) := by
  rfl

theorem normalFlux_imaginary_negative (o m b A : ℝ) (ho : 0 < o) (hm : 0 < m) (hb : 0 < b) (hA : 0 < A) : (normalFlux o m b A).im < 0 := by
  rw [normalFlux_imaginary]
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hA
  · positivity

theorem normalFlux_ne_zero (o m b A : ℝ) (ho : 0 < o) (hm : 0 < m) (hb : 0 < b) (hA : 0 < A) : normalFlux o m b A ≠ 0 := by
  intro h
  have hi := normalFlux_imaginary_negative o m b A ho hm hb hA
  rw [h,Complex.zero_im] at hi
  exact (lt_irrefl 0) hi

theorem tangentFlux_positive (o m k A : ℝ) (ho : 0 < o) (hm : 0 < m) (hk : 0 < k) (hA : 0 < A) : 0 < tangentFlux o m k A := by
  unfold tangentFlux
  positivity

theorem excess_positive (o m b A : ℝ) (ho : 0 < o) (hm : 0 < m) (hb : 0 < b) (hA : 0 < A) : 0 < excess o m b A := by
  unfold excess
  positivity

theorem excess_at_depth_positive (o m b A z : ℝ) (ho : 0 < o) (hm : 0 < m) (hb : 0 < b) (hA : 0 < A) : 0 < excess o m b A * decay b z := by
  exact mul_pos (excess_positive o m b A ho hm hb hA) (decay_positive b z)

theorem excess_at_depth_strict_decrease (o m b A z w : ℝ) (ho : 0 < o) (hm : 0 < m) (hb : 0 < b) (hA : 0 < A) (hzw : z < w) : excess o m b A * decay b w < excess o m b A * decay b z := by
  exact mul_lt_mul_of_pos_left (decay_strict_antitone b z w hb hzw) (excess_positive o m b A ho hm hb hA)

theorem excess_integrated_closed (o m b A : ℝ) (ho : o ≠ 0) (hm : m ≠ 0) (hb : 0 < b) : (∫ z : ℝ in Set.Ioi 0, excess o m b A * decay b z) = b*A/(4*o^2*m) := by
  rw [integral_const_mul,decay_integral b hb]
  unfold excess
  field_simp [ho,hm,hb.ne']
  <;> ring

theorem excess_integrated_positive (o m b A : ℝ) (ho : 0 < o) (hm : 0 < m) (hb : 0 < b) (hA : 0 < A) : 0 < (∫ z : ℝ in Set.Ioi 0, excess o m b A * decay b z) := by
  rw [excess_integrated_closed o m b A ho.ne' hm.ne' hb]
  positivity

theorem normal_flux_integral_complex (o m b A : ℝ) (ho : o ≠ 0) (hm : m ≠ 0) (hb : 0 < b) : normalFlux o m b A = -2*(o:ℂ)*Complex.I*Complex.ofReal (∫ z : ℝ in Set.Ioi 0, excess o m b A * decay b z) := by
  rw [excess_integrated_closed o m b A ho hm hb]
  apply Complex.ext
  · simp only [normalFlux,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im]
    norm_num <;> ring
  · simp only [normalFlux,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im]
    norm_num
    <;> field_simp [ho,hm]
    <;> ring

theorem flux_ratio (o m k b A : ℝ) (ho : o ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) (hA : A ≠ 0) : -(normalFlux o m b A).im/tangentFlux o m k A = b/k := by
  rw [normalFlux_imaginary]
  unfold tangentFlux
  field_simp [ho,hm,hk,hA]
  <;> ring

theorem normalized_decay (b : ℝ) (hb : 0 < b) : (∫ z : ℝ in Set.Ioi 0, (2*b)*decay b z) = 1 := by
  rw [integral_const_mul,decay_integral b hb]
  field_simp [hb.ne']

theorem normalized_integrated_excess (o m b : ℝ) (ho : o ≠ 0) (hm : m ≠ 0) (hb : 0 < b) : (∫ z : ℝ in Set.Ioi 0, excess o m b (2*b)*decay b z) = b^2/(2*o^2*m) := by
  rw [excess_integrated_closed o m b (2*b) ho hm hb]
  ring

theorem impedance_normal_flux (o m X A : ℝ) (ho : o ≠ 0) (hm : m ≠ 0) (hX : X ≠ 0) : (normalFlux o m (beta o m X) A).im = -A/(2*X) := by
  rw [normalFlux_imaginary]
  unfold beta
  field_simp [ho,hm,hX]
  <;> ring

theorem impedance_excess (o m X A : ℝ) (ho : o ≠ 0) (hm : m ≠ 0) (hX : X ≠ 0) : excess o m (beta o m X) A = m*A/(2*X^2) := by
  unfold excess beta
  field_simp [ho,hm,hX]
  <;> ring

#print axioms beta_positive
#print axioms beta_boundary
#print axioms beta_impedance_inverse
#print axioms beta_antitone
#print axioms beta_scale_frequency
#print axioms beta_scale_impedance
#print axioms decay_positive
#print axioms decay_boundary
#print axioms decay_shift
#print axioms decay_strict_antitone
#print axioms decay_le_boundary
#print axioms decay_square_profile
#print axioms decay_derivative
#print axioms decay_integral
#print axioms normalFlux_real_zero
#print axioms normalFlux_imaginary
#print axioms normalFlux_imaginary_negative
#print axioms normalFlux_ne_zero
#print axioms tangentFlux_positive
#print axioms excess_positive
#print axioms excess_at_depth_positive
#print axioms excess_at_depth_strict_decrease
#print axioms excess_integrated_closed
#print axioms excess_integrated_positive
#print axioms normal_flux_integral_complex
#print axioms flux_ratio
#print axioms normalized_decay
#print axioms normalized_integrated_excess
#print axioms impedance_normal_flux
#print axioms impedance_excess
end M16ReactiveTERefinements
