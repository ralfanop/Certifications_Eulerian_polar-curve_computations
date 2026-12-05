import Mathlib
noncomputable section
open Filter
open scoped Topology
namespace Manuscript15.EWMagneticAsymptotic
theorem exact_shape (M a q H p b db : ℝ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hH : H ≠ 0) (hp : p=H*b) :
    M^2*a^2/q^2 * (H^2*(H^2*db-1)/(1+p^2)^2) =
      -M^2*((1+p^2-H*(H*db+H*b^2))/(a^2*H^2*(1+p^2)^2))/(q^2/(a^4*H^4)) := by
  subst p
  have hp : 0 < 1+(H*b)^2 := by positivity
  field_simp [ha,hq,hH,hp.ne']
  <;> ring
theorem weak_field_decay (X : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ => x^n*(X*Real.exp (-x))) atTop (𝓝 0) := by
  simpa [mul_assoc,mul_left_comm,mul_comm] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul X
theorem no_linear_vacuum (D : ℝ → ℝ) (C X L : ℝ) (hC : 0 < C)
    (h : Tendsto (fun x => x^2*D x) atTop (𝓝 C))
    (hbound : ∀ᶠ x in atTop, |D x| ≤ L*(X*Real.exp (-x))) : False := by
  have h0 : Tendsto (fun x : ℝ => L*(x^2*(X*Real.exp (-x)))) atTop (𝓝 0) := by
    simpa using (weak_field_decay X 2).const_mul L
  have h1 : ∀ᶠ x in atTop, |x^2*D x| ≤ L*(x^2*(X*Real.exp (-x))) := by
    filter_upwards [hbound] with x hx
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
  have h2 := le_of_tendsto_of_tendsto h.abs h0 h1
  rw [abs_of_pos hC] at h2
  linarith
theorem order_identification (D : ℝ → ℝ) (C j k : ℝ)
    (h1 : Tendsto (fun x => x/Real.log x*(x^2*D x/C-1)) atTop (𝓝 (-16*(j-1))))
    (h2 : Tendsto (fun x => x/Real.log x*(x^2*D x/C-1)) atTop (𝓝 (-16*(k-1)))) :
    j=k := by
  have h := tendsto_nhds_unique h1 h2
  linarith
theorem coefficient_identification (D : ℝ → ℝ) (C C' : ℝ)
    (h1 : Tendsto (fun x => x^2*D x) atTop (𝓝 C))
    (h2 : Tendsto (fun x => x^2*D x) atTop (𝓝 C')) : C=C' :=
  tendsto_nhds_unique h1 h2
theorem leading_coefficient_scale (M a b q r j : ℝ) (hM : 0 < M) (hj : 1 < j)
    (hq : q ≠ 0) (hr : r ≠ 0)
    (h : 16*(2*j-2)*M^2*a^2/(q^2*j^2)=16*(2*j-2)*M^2*b^2/(r^2*j^2)) :
    a^2/q^2=b^2/r^2 := by
  have hj0 : j ≠ 0 := by linarith
  have hc : 16*(2*j-2)*M^2/j^2 ≠ 0 := by
    have hpos : 0 < 2*j-2 := by linarith
    positivity
  apply (mul_right_inj' hc).mp
  convert h using 1 <;> field_simp [hq,hr,hj0] <;> ring
end Manuscript15.EWMagneticAsymptotic
#print axioms Manuscript15.EWMagneticAsymptotic.exact_shape
#print axioms Manuscript15.EWMagneticAsymptotic.weak_field_decay
#print axioms Manuscript15.EWMagneticAsymptotic.no_linear_vacuum
#print axioms Manuscript15.EWMagneticAsymptotic.order_identification
#print axioms Manuscript15.EWMagneticAsymptotic.coefficient_identification
#print axioms Manuscript15.EWMagneticAsymptotic.leading_coefficient_scale
