import Mathlib

/-! M14.125 (198): exact quadratic Hessian algebra underlying c1.
This does not prove Raymond's spectral asymptotic theorem. -/
noncomputable section
namespace Manuscript14.MagneticSemiclassicalNormalForm

def hessianDet (a b d : ℝ) : ℝ := a*d-b^2

def hamiltonianLinear (a b d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (b*p.1+d*p.2,-a*p.1-b*p.2)

def effectiveFrequency (a b d b0 : ℝ) : ℝ :=
  Real.sqrt (hessianDet a b d)/(2*b0)

theorem hamiltonian_square (a b d : ℝ) (p : ℝ × ℝ) :
    hamiltonianLinear a b d (hamiltonianLinear a b d p) =
      (-hessianDet a b d*p.1,-hessianDet a b d*p.2) := by
  apply Prod.ext <;> simp [hamiltonianLinear,hessianDet] <;> ring

theorem hessian_positive_quadratic (a b d x y : ℝ)
    (ha : 0 < a) (hd : 0 < hessianDet a b d) (hp : x ≠ 0 ∨ y ≠ 0) :
    0 < a*x^2+2*b*x*y+d*y^2 := by
  have he : a*x^2+2*b*x*y+d*y^2 =
      a*(x+b/a*y)^2+(hessianDet a b d/a)*y^2 := by
    unfold hessianDet
    field_simp [ha.ne'] <;> ring
  rw [he]
  have hc : 0 < hessianDet a b d/a := div_pos hd ha
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hp.resolve_right (fun h => h hy)
    simp [hy]
    exact mul_pos ha (sq_pos_of_ne_zero hx)
  · exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos hc (sq_pos_of_ne_zero hy))

theorem frequency_positive (a b d b0 : ℝ)
    (hd : 0 < hessianDet a b d) (hb : 0 < b0) :
    0 < effectiveFrequency a b d b0 := by
  unfold effectiveFrequency
  positivity

theorem frequency_square (a b d b0 : ℝ)
    (hd : 0 ≤ hessianDet a b d) :
    effectiveFrequency a b d b0 ^ 2 =
      hessianDet a b d/(4*b0^2) := by
  unfold effectiveFrequency
  rw [div_pow,Real.sq_sqrt hd]
  congr 1
  ring

#print axioms Manuscript14.MagneticSemiclassicalNormalForm.hamiltonian_square
#print axioms Manuscript14.MagneticSemiclassicalNormalForm.hessian_positive_quadratic
#print axioms Manuscript14.MagneticSemiclassicalNormalForm.frequency_positive
#print axioms Manuscript14.MagneticSemiclassicalNormalForm.frequency_square
end Manuscript14.MagneticSemiclassicalNormalForm
