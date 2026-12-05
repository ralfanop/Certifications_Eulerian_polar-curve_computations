import Mathlib
noncomputable section
namespace Manuscript15.EBPhaseDerivative
def psi (x : ℝ) := Real.pi-2*Real.arctan x
theorem psi_derivative (x : ℝ) : HasDerivAt psi (-2/(1+x^2)) x := by
  unfold psi
  convert (hasDerivAt_const x Real.pi).sub ((Real.hasDerivAt_arctan x).const_mul 2) using 1
  ring
def phaseTerm (b j e : ℝ) := -Real.arctan (2*b*e/(j^2+b^2-e^2))
theorem phase_derivative_zero (b j : ℝ) (hj : 0 < j) :
    HasDerivAt (phaseTerm b j) (-2*b/(j^2+b^2)) 0 := by
  have h : j^2+b^2 ≠ 0 := by positivity
  have hn := (hasDerivAt_id (0:ℝ)).const_mul (2*b)
  have hd := (hasDerivAt_const (0:ℝ) (j^2+b^2)).sub ((hasDerivAt_id (0:ℝ)).pow 2)
  have hq := hn.div hd (by simpa using h)
  have hh := ((Real.hasDerivAt_arctan _).comp 0 hq).neg
  convert hh using 1
  · funext x
    simp [phaseTerm,Function.comp_def]
  · simp [Function.comp_def]
    field_simp [h]
    <;> ring
theorem phase_zero_beta (j e : ℝ) : phaseTerm 0 j e=0 := by simp [phaseTerm]
theorem denominator_real (b e j : ℝ) :
    (((j:ℂ)^2+((b:ℂ)+(e:ℂ)*Complex.I)^2)).re=j^2+b^2-e^2 := by
  simp [pow_two,Complex.add_re,Complex.mul_re,Complex.mul_im]
  ring
theorem numerator_imag (b e j : ℝ) :
    (((j:ℂ)^2+((b:ℂ)+(e:ℂ)*Complex.I)^2)).im=2*b*e := by
  simp [pow_two,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring
end Manuscript15.EBPhaseDerivative
#print axioms Manuscript15.EBPhaseDerivative.psi_derivative
#print axioms Manuscript15.EBPhaseDerivative.phase_derivative_zero
#print axioms Manuscript15.EBPhaseDerivative.phase_zero_beta
#print axioms Manuscript15.EBPhaseDerivative.denominator_real
#print axioms Manuscript15.EBPhaseDerivative.numerator_imag
