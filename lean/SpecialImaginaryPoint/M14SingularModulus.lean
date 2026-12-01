import Mathlib

/-! M14.125 (29): exact algebraic CM model at discriminant -8.
No identification of the algebraic curve with an analytic period lattice
is assumed or claimed. -/
noncomputable section
namespace Manuscript14.SingularModulus

def modelJ (a b : ℂ) : ℂ :=
  256*(a^2-3*b)^3/(b^2*(a^2-4*b))

theorem model_j_8000 : modelJ 4 2 = 8000 := by
  norm_num [modelJ]

theorem model_nonsingular : (2:ℂ)^2*((4:ℂ)^2-4*2) ≠ 0 := by
  norm_num

/-- The actual rational coordinate formula for the degree-two
correspondence with kernel candidate (0,0). -/
theorem two_isogeny_coordinates (a b x y : ℂ) (hx : x ≠ 0)
    (hy : y^2=x^3+a*x^2+b*x) :
    (y*(1-b/x^2))^2 =
      (x+a+b/x)^3-2*a*(x+a+b/x)^2+(a^2-4*b)*(x+a+b/x) := by
  have h : (x+a+b/x)*x^2 = y^2 := by
    rw [hy]
    field_simp [hx] <;> ring
  calc
    (y*(1-b/x^2))^2 = y^2*(1-b/x^2)^2 := by ring
    _ = (x+a+b/x)*x^2*(1-b/x^2)^2 := by rw [h]
    _ = _ := by field_simp [hx] <;> ring

theorem twist_minus_two (u x y : ℂ) (hu : u^2 = -2)
    (hy : y^2 = x^3+4*x^2+2*x) :
    (u^3*y)^2 = (u^2*x)^3-8*(u^2*x)^2+8*(u^2*x) := by
  calc
    (u^3*y)^2 = (u^2)^3*y^2 := by ring
    _ = _ := by rw [hu,hy]; ring_nf <;> rw [hu] <;> ring

#print axioms Manuscript14.SingularModulus.model_j_8000
#print axioms Manuscript14.SingularModulus.model_nonsingular
#print axioms Manuscript14.SingularModulus.two_isogeny_coordinates
#print axioms Manuscript14.SingularModulus.twist_minus_two
end Manuscript14.SingularModulus
