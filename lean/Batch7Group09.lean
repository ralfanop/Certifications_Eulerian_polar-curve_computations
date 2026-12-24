import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500


/- Replayed historical module GravitationalEllipticAlgebra20261201.lean; source-specific matching recorded separately. -/

/-! Exact algebraic identities of the 171-page SECTION11_COMPLETE M15,
equations 654–660, 671–673, 677, 679–682, 686–690, 699–700,
715 and the critical root used in 724–727.
The geometric and analytic derivations are distinct obligations. -/

noncomputable section
namespace M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201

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
  linear_combination (x+y)^2 * he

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

end M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201


#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.weierstrass_shift
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.g3_normalized
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.discriminant_normalized
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.j_normalized
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.critical_factorization
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.complementary_cubic
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.mordell_polynomial
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.mordell_affine
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.contact_jet
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.equianharmonic_division_polynomial
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.marked_division_polynomial
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.mordell_isogeny_polynomial
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.mordell_tornheim_discriminant
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.mt_weierstrass_discriminant
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.mt_j
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.picard_fuchs_exact_polynomial
#print axioms M15.Semantic502Batch7.GravitationalEllipticAlgebra20261201.distance_exact_numerator

/- Replayed historical module GravCMandMT20261201.lean; source-specific matching recorded separately. -/
noncomputable section
namespace M15.Semantic502Batch7.GravCMandMT20261201

def zeta3 : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ))/2

theorem cm_norm : (1-zeta3)*star (1-zeta3)=3 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [zeta3, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem cm_kernel_coordinate (w : ℂ) :
    (1-zeta3)*(2*w*((3+Complex.I*(Real.sqrt 3 : ℂ))/6))=2*w := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hi : Complex.I^2 = -1 := Complex.I_sq
  unfold zeta3
  calc
    _ = 2*w*( (3:ℂ)^2-Complex.I^2*((Real.sqrt 3 : ℝ):ℂ)^2)/12 := by ring
    _ = _ := by rw [hi,hs]; ring

-- Chord and tangent coordinates at the actual marked points.
theorem marked_double :
    let m : ℚ := 3*2^2/(2*3)
    let x : ℚ := m^2-2*2
    x=0 ∧ m*(2-x)-3=1 := by norm_num

theorem marked_triple :
    let m : ℚ := (3-1)/(2-0)
    let x : ℚ := m^2-2-0
    x = -1 ∧ m*(2-x)-3=0 := by norm_num

theorem cubic_torsion_points :
    (3:ℚ)^2=2^3+1 ∧ (1:ℚ)^2=0^3+1 ∧ (0:ℚ)^2=(-1)^3+1 := by norm_num

def D (m n : ℝ) := m^2*n^2*(m+n)^2
def Q (m n : ℝ) := m^2+m*n+n^2
def j (m n : ℝ) := 256*(Q m n)^3/D m n

theorem primitive_scaling (k m n : ℝ) (hk : k ≠ 0) (hm : 0 < m) (hn : 0 < n) :
    1/D (k*m) (k*n) = (1/k^6)*(1/D m n) := by
  have hs : m+n ≠ 0 := by positivity
  unfold D
  have h : k*m+k*n=k*(m+n) := by ring
  rw [h]
  field_simp [hk,hm.ne',hn.ne',hs] <;> ring

theorem area_modular (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    j m n/(512*(Q m n)^3)=1/(2*D m n) := by
  have hq : Q m n ≠ 0 := by unfold Q; positivity
  have hd : D m n ≠ 0 := by unfold D; positivity
  unfold j
  field_simp [hq,hd] <;> ring

theorem summand_bound (m n : ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1/D m n ≤ 1/(m^2*n^2) := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hp : 0 < m^2*n^2 := by positivity
  have hh : 0 ≤ (m+n-1)*(m+n+1) := mul_nonneg (by linarith) (by linarith)
  have hs : 1 ≤ (m+n)^2 := by nlinarith [hh]
  unfold D
  apply one_div_le_one_div_of_le hp
  exact le_mul_of_one_le_right hp.le hs

theorem su3_dimension_inverse_square (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    1/(m*n*(m+n)/2)^2=4/D m n := by
  have hs : m+n ≠ 0 := by positivity
  unfold D
  field_simp [hm.ne',hn.ne',hs] <;> ring
end M15.Semantic502Batch7.GravCMandMT20261201


#print axioms M15.Semantic502Batch7.GravCMandMT20261201.cm_norm
#print axioms M15.Semantic502Batch7.GravCMandMT20261201.cm_kernel_coordinate
#print axioms M15.Semantic502Batch7.GravCMandMT20261201.marked_double
#print axioms M15.Semantic502Batch7.GravCMandMT20261201.marked_triple
#print axioms M15.Semantic502Batch7.GravCMandMT20261201.cubic_torsion_points
#print axioms M15.Semantic502Batch7.GravCMandMT20261201.primitive_scaling
#print axioms M15.Semantic502Batch7.GravCMandMT20261201.area_modular
#print axioms M15.Semantic502Batch7.GravCMandMT20261201.summand_bound
#print axioms M15.Semantic502Batch7.GravCMandMT20261201.su3_dimension_inverse_square
