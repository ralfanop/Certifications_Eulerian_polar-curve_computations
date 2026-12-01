import Mathlib

/-! Exact algebraic identities of the 171-page SECTION11_COMPLETE M15,
equations 654–660, 671–673, 677, 679–682, 686–690, 699–700,
715 and the critical root used in 724–727.
The geometric and analytic derivations are distinct obligations. -/

noncomputable section
namespace Manuscript15.GravitationalEllipticAlgebra20261201

def P (x c : ℝ) : ℝ := x^3-x^2+c
def g2 : ℝ := 4/3
def g3 (c : ℝ) : ℝ := 8/27-4*c
def disc (a b : ℝ) : ℝ := a^3-27*b^2
def jInvariant (a b : ℝ) : ℝ := 1728*a^3/disc a b

theorem weierstrass_shift (w c : ℝ) :
    4*P (w+1/3) c = 4*w^3-g2*w-g3 c := by
  unfold P g2 g3
  ring

theorem g3_normalized (s : ℝ) : g3 (4*s/27) = 8/27*(1-2*s) := by
  unfold g3
  ring

theorem discriminant_normalized (s : ℝ) :
    disc g2 (g3 (4*s/27)) = 256/27*s*(1-s) := by
  unfold disc g2 g3
  ring

theorem j_normalized (s : ℝ) (hs : s ≠ 0) (h1 : s ≠ 1) :
    jInvariant g2 (g3 (4*s/27)) = 432/(s*(1-s)) := by
  have h : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold jInvariant
  rw [discriminant_normalized]
  unfold g2
  field_simp [hs,h] <;> ring

theorem critical_factorization (x : ℝ) :
    P x (4/27) = (x-2/3)^2*(x+1/3) := by
  unfold P
  ring

theorem complementary_cubic (x c : ℝ) :
    P (2/3-x) c = -P x (4/27-c) := by
  unfold P
  ring

theorem mordell_polynomial (x y : ℝ) :
    (9*(x-y))^2*(x+y)+27*(x+y)^3=108*(x^3+y^3) := by ring

theorem mordell_affine (x y : ℝ) (h : x^3+y^3=432) (hs : x+y ≠ 0) :
    (9*(x-y)/(x+y))^2=(36/(x+y))^3-27 := by
  have he := mordell_polynomial x y
  rw [h] at he
  field_simp [hs]
  linear_combination he

theorem contact_jet (t : ℝ) :
    (24*((1+t)/2)^2)^3+(24*((1-t)/2)^2)^3-432 =
      432*t^2*(t^4+15*t^2+15) := by ring

def psi3 (a b w : ℝ) : ℝ := 3*w^4-3*a*w^2/2-3*b*w-a^2/16

theorem equianharmonic_division_polynomial (w : ℝ) :
    psi3 0 1 w=3*w*(w^3-1) := by unfold psi3; ring

theorem marked_division_polynomial (c : ℝ) :
    psi3 g2 (g3 c) (-1/3) = -4*c := by
  unfold psi3 g2 g3
  ring

theorem mordell_isogeny_polynomial (u : ℝ) :
    (u^3+1)*(u^3-8)^2=(u^3+4)^3-27*u^6 := by ring

def Q (m n : ℝ) : ℝ := m^2+m*n+n^2
def U (m n : ℝ) : ℝ := (2*m+n)*(m-n)*(m+2*n)
def D (m n : ℝ) : ℝ := m^2*n^2*(m+n)^2

theorem mordell_tornheim_discriminant (m n : ℝ) :
    4*(Q m n)^3-(U m n)^2=27*D m n := by
  unfold Q U D
  ring

theorem mt_weierstrass_discriminant (m n : ℝ) :
    disc (4*Q m n/3) (-4*U m n/27)=16*D m n := by
  unfold disc Q U D
  ring

theorem mt_j (m n : ℝ) (h : D m n ≠ 0) :
    jInvariant (4*Q m n/3) (-4*U m n/27)=256*(Q m n)^3/D m n := by
  unfold jInvariant
  rw [mt_weierstrass_discriminant]
  field_simp [h] <;> ring

def R (x c : ℝ) : ℝ :=
  (15*x^4-20*x^3+3*x^2+6*c*x+2*x-2*c)/54

def Rx (x c : ℝ) : ℝ :=
  (60*x^3-60*x^2+6*x+6*c+2)/54

def Px (x : ℝ) : ℝ := 3*x^2-2*x

theorem picard_fuchs_exact_polynomial (x c : ℝ) :
    P x c*Rx x c-3/2*R x c*Px x =
      3*c*(4/27-c)/4-(4/27-2*c)*P x c/2-5*(P x c)^2/36 := by
  unfold P Rx R Px
  ring

theorem distance_exact_numerator (x c : ℝ) :
    x*(x-1)=P x c/2-3*c/2+P x c-(x-1)*Px x/2 := by
  unfold P Px
  ring

end Manuscript15.GravitationalEllipticAlgebra20261201

#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.weierstrass_shift
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.g3_normalized
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.discriminant_normalized
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.j_normalized
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.critical_factorization
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.complementary_cubic
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.mordell_polynomial
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.mordell_affine
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.contact_jet
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.equianharmonic_division_polynomial
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.marked_division_polynomial
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.mordell_isogeny_polynomial
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.mordell_tornheim_discriminant
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.mt_weierstrass_discriminant
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.mt_j
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.picard_fuchs_exact_polynomial
#print axioms Manuscript15.GravitationalEllipticAlgebra20261201.distance_exact_numerator
