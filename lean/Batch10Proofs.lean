import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
set_option maxHeartbeats 500000
set_option pp.universes false
noncomputable section
open Real
open scoped BigOperators
-- BEGIN G001
namespace M15.Semantic504Batch10.G001
/-- M15 eq:cycloid: Both cycloid coordinate derivatives -/
theorem checked (a t : ℝ) :
    HasDerivAt (fun x => a*(x-Real.sin x)) (a*(1-Real.cos t)) t ∧ HasDerivAt (fun x => a*(1-Real.cos x)) (a*Real.sin t) t := by
  constructor
  · simpa using ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).const_mul a
  · convert ((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)).const_mul a using 1 <;> ring
end M15.Semantic504Batch10.G001
#print axioms M15.Semantic504Batch10.G001.checked
-- END G001
-- BEGIN G003
namespace M15.Semantic504Batch10.G003
/-- M15 eq:fourfold-spin: Exact trace of diagonal matrix exponential representation -/
theorem checked (x : ℝ) :
    Matrix.trace (!![Real.exp x, 0; 0, Real.exp (-x)] : Matrix (Fin 2) (Fin 2) ℝ)/2 = Real.cosh x := by
  simp [Matrix.trace, Fin.sum_univ_two, Real.cosh_eq]
end M15.Semantic504Batch10.G003
#print axioms M15.Semantic504Batch10.G003.checked
-- END G003
-- BEGIN G004
namespace M15.Semantic504Batch10.G004
/-- M15 eq:histogram-triangle: Normalization, centroid and variance of the stated three-point distribution -/
theorem checked  :
    ((1:ℝ)/6 + 2/3 + 1/6 = 1) ∧ ((1/4:ℝ)*(1/6)+(1/2)*(2/3)+(3/4)*(1/6)=1/2) ∧ ((1/4-1/2:ℝ)^2/6+(3/4-1/2)^2/6=1/48) := by
  norm_num
end M15.Semantic504Batch10.G004
#print axioms M15.Semantic504Batch10.G004.checked
-- END G004
-- BEGIN G007
namespace M15.Semantic504Batch10.G007
/-- M15 eq:cat-theta2: Second Euler derivative from first and factorial Euler derivatives -/
theorem checked (x : ℝ) (hx : x < 1/4) :
    2*x/(Real.sqrt (1-4*x))^3 + 12*x^2/(Real.sqrt (1-4*x))^5 = 2*x*(1+2*x)/(Real.sqrt (1-4*x))^5 := by
  have hs : 0 < 1-4*x := by linarith
  have h := Real.sq_sqrt hs.le
  have hn : Real.sqrt (1-4*x) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  generalize Real.sqrt (1-4*x) = s at *
  calc
    _ = (2*x*s^2+12*x^2)/s^5 := by field_simp [hn] <;> ring
    _ = _ := by rw [h]; ring
end M15.Semantic504Batch10.G007
#print axioms M15.Semantic504Batch10.G007.checked
-- END G007
-- BEGIN G008
namespace M15.Semantic504Batch10.G008
/-- M15 eq:cat-einstein-coefficient: Positive normalized square root of coefficient -/
theorem checked  :
    (1/Real.sqrt 32)^2 = (1:ℝ)/32 ∧ 0 < 1/Real.sqrt 32 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 32 by norm_num)
  constructor
  · rw [div_pow,h]; norm_num
  · positivity
end M15.Semantic504Batch10.G008
#print axioms M15.Semantic504Batch10.G008.checked
-- END G008
-- BEGIN G010
namespace M15.Semantic504Batch10.G010
/-- M15 eq:xi-weyl-19-part2: Recovery of doubled power profile -/
theorem checked (u w : ℝ) (n : ℕ) (hu : u ≠ 0) :
    2*((1+u^2/2*(w^n)^2)-1)/u^2 = w^(2*n) := by
  rw [← pow_mul, Nat.mul_comm n 2]
  field_simp [hu] <;> ring
end M15.Semantic504Batch10.G010
#print axioms M15.Semantic504Batch10.G010.checked
-- END G010
-- BEGIN G011
namespace M15.Semantic504Batch10.G011
/-- M15 eq:xi-weyl-20: Logarithmic profile reduction for positive w -/
theorem checked (w c : ℝ) (n : ℕ) (hw : 0 < w) :
    c^2/2*Real.log (w^(2*n)) = (n:ℝ)*c^2*Real.log w := by
  rw [Real.log_pow]; push_cast; ring
end M15.Semantic504Batch10.G011
#print axioms M15.Semantic504Batch10.G011.checked
-- END G011
-- BEGIN G012
namespace M15.Semantic504Batch10.G012
/-- M15 eq:xi-weyl-21: Exact rational prefactor for assumed ζ(8) evaluation and C6 normalization -/
theorem checked (C : ℝ) (h : C^2 = 5/2) :
    (Real.pi^8/9450)/C^6 = 4*Real.pi^8/590625 := by
  rw [show C^6 = (C^2)^3 by ring,h]; ring
end M15.Semantic504Batch10.G012
#print axioms M15.Semantic504Batch10.G012.checked
-- END G012
-- BEGIN G013
namespace M15.Semantic504Batch10.G013
/-- M15 eq:xi-weyl-24: Reduction of ζ(8) prefactor to ζ(4) prefactor -/
theorem checked (c : ℝ) :
    (Real.pi^8/9450)/c^6 = Real.pi^4*(Real.pi^4/90)/(105*c^6) := by
  by_cases h : c=0
  · simp [h]
  · field_simp [h] <;> ring
end M15.Semantic504Batch10.G013
#print axioms M15.Semantic504Batch10.G013.checked
-- END G013
-- BEGIN G014
namespace M15.Semantic504Batch10.G014
/-- M15 eq:xi-weyl-28: Quadratic equivalence for n≥2 -/
theorem checked (n : ℝ) (hn : 2 ≤ n) :
    n*(n-1)/2 = 2*n-2 ↔ n=4 := by
  constructor
  · intro h
    have h0 : (n-1)*(n-4)=0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h1|h2 <;> linarith
  · rintro rfl; norm_num
end M15.Semantic504Batch10.G014
#print axioms M15.Semantic504Batch10.G014.checked
-- END G014
-- BEGIN G015
namespace M15.Semantic504Batch10.G015
/-- M15 eq:cusp-quotient-definition: Quotient of explicit reconstruction coordinates -/
theorem checked (a t f g : ℝ) (ha : a ≠ 0) (ht : t ≠ 0) (hf : f ≠ 0) :
    (a*t*(1-g))^2/(a*t^2/2*f^2)^3 = 8*(1-g)^2/(a*t^4*f^6) := by
  field_simp [ha,ht,hf] <;> ring
end M15.Semantic504Batch10.G015
#print axioms M15.Semantic504Batch10.G015.checked
-- END G015
-- BEGIN G016
namespace M15.Semantic504Batch10.G016
/-- M15 eq:cusp-sixth-square: Exact squared-root quotient factorization -/
theorem checked (a t v f g : ℝ) (ha : a ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) (hf : f ≠ 0) :
    8*(1-g)^2/(a*t^4*f^6) = 32*v^2/a*((1-g)/(2*v*t^2*f^3))^2 := by
  field_simp [ha,ht,hv,hf] <;> ring
end M15.Semantic504Batch10.G016
#print axioms M15.Semantic504Batch10.G016.checked
-- END G016
-- BEGIN G021
namespace M15.Semantic504Batch10.G021
/-- M15 eq:curvature-jet-K: Determinant and speed factorization used in normalized curvature jet -/
theorem checked (t p q r s : ℝ) :
    (t^2*p)*s - (t*r)*(t*q) = t^2*(p*s-r*q) ∧ (t^2*p)^2+(t*r)^2 = t^2*(r^2+t^2*p^2) := by
  constructor <;> ring
end M15.Semantic504Batch10.G021
#print axioms M15.Semantic504Batch10.G021.checked
-- END G021
-- BEGIN G024
namespace M15.Semantic504Batch10.G024
/-- M15 eq:terminal-local-parameter: Exact local parameter for positive integer M -/
theorem checked (u : ℝ) (m : ℕ) (h : 2*Real.pi+u ≠ 0) :
    (2*Real.pi+u)*(1-(Real.sin u/(2*Real.pi+u))^(m+1))-2*Real.pi = u-(Real.sin u)^(m+1)/(2*Real.pi+u)^m := by
  rw [div_pow,pow_succ (2*Real.pi+u)]
  field_simp [h] <;> ring
end M15.Semantic504Batch10.G024
#print axioms M15.Semantic504Batch10.G024.checked
-- END G024
-- BEGIN G025
namespace M15.Semantic504Batch10.G025
/-- M15 eq:terminal-lagrange-phi: Factorization of local parameter into u and Lagrange factor -/
theorem checked (u : ℝ) (m : ℕ) (h : 2*Real.pi+u ≠ 0) (hu : u ≠ 0) :
    u*(1-(u/(2*Real.pi+u))^m*(Real.sin u/u)^(m+1)) = u-(Real.sin u)^(m+1)/(2*Real.pi+u)^m := by
  rw [div_pow,div_pow,pow_succ u]
  field_simp [h,hu] <;> ring
end M15.Semantic504Batch10.G025
#print axioms M15.Semantic504Batch10.G025.checked
-- END G025
-- BEGIN G027
namespace M15.Semantic504Batch10.G027
/-- M15 eq:m17-res-e-derivative: Strict sign of elasticity derivative from positive variance -/
theorem checked (m v : ℝ) (hv : 0 < v) (hm : m ≠ 1) :
    -(2*v/(m-1)^2) < 0 := by
  exact neg_lt_zero.mpr (div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hm)))
end M15.Semantic504Batch10.G027
#print axioms M15.Semantic504Batch10.G027.checked
-- END G027
-- BEGIN G028
namespace M15.Semantic504Batch10.G028
/-- M15 eq:m17-res-h-mean: Recovery of inverse elasticity from mean -/
theorem checked (m : ℝ) (hm : m ≠ 1) :
    (1/(1/(m-1))-1) = m-2 := by
  field_simp [sub_ne_zero.mpr hm] <;> ring
end M15.Semantic504Batch10.G028
#print axioms M15.Semantic504Batch10.G028.checked
-- END G028
-- BEGIN G029
namespace M15.Semantic504Batch10.G029
/-- M15 eq:m17-res-normalised-series: First-order normalized scalar symbol with exact cubic residual -/
theorem checked (a x : ℝ) :
    2*(24+48/5*(2+x)*a+48/175*(35+45*x+22*x^2)*a^2)-(24+48/5*a+576/175*a^2)-(24+144/5*a+4896/175*a^2) = ((24+144/5*a+4896/175*a^2)-(24+48/5*a+576/175*a^2))*(x-22/35*a*(1-x^2)) + (4320/175)*(22/35)*a^3*(1-x^2) := by
  ring
end M15.Semantic504Batch10.G029
#print axioms M15.Semantic504Batch10.G029.checked
-- END G029
-- BEGIN G030
namespace M15.Semantic504Batch10.G030
/-- M15 eq:m17-res-aP: Product derivative under stated integral relation -/
theorem checked (P : ℝ → ℝ) (a p φ : ℝ) (h : HasDerivAt P p a) (hrel : P a+a*p=Real.pi*φ/a) :
    HasDerivAt (fun x => x*P x) (Real.pi*φ/a) a := by
  convert (hasDerivAt_id a).mul h using 1
  · simpa [id,mul_comm,add_comm] using hrel.symm
end M15.Semantic504Batch10.G030
#print axioms M15.Semantic504Batch10.G030.checked
-- END G030
-- BEGIN G031
namespace M15.Semantic504Batch10.G031
/-- M15 eq:m17-hopf-op: Sharp reciprocal eigenvalue bound at j=1 -/
theorem checked (j : ℝ) (hj : 1 ≤ j) :
    1/(4*j*(j+1)) ≤ 1/8 ∧ (1/(4*j*(j+1)) = 1/8 ↔ j=1) := by
  have hp : 0 < 4*j*(j+1) := by positivity
  constructor
  · apply (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<8)).2; nlinarith
  · constructor
    · intro h; have h1 := (div_eq_div_iff hp.ne' (by norm_num : (8:ℝ) ≠ 0)).mp h; nlinarith
    · rintro rfl; norm_num
end M15.Semantic504Batch10.G031
#print axioms M15.Semantic504Batch10.G031.checked
-- END G031
-- BEGIN G032
namespace M15.Semantic504Batch10.G032
/-- M15 eq:m17-hopf-hs: Exact finite Hilbert–Schmidt spectral sum by telescoping -/
theorem checked (N : ℕ) :
    (∑ k ∈ Finset.range N, ((2*(k:ℝ)+3)/(16*((k:ℝ)+1)^2*((k:ℝ)+2)^2))) = 1/16*(1-1/((N:ℝ)+1)^2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]; push_cast
    have h1 : (N:ℝ)+1 ≠ 0 := by positivity
    have h2 : (N:ℝ)+2 ≠ 0 := by positivity
    field_simp [h1,h2] <;> ring
end M15.Semantic504Batch10.G032
#print axioms M15.Semantic504Batch10.G032.checked
-- END G032
-- BEGIN G033
namespace M15.Semantic504Batch10.G033
/-- M15 eq:m17-hopf-res-multiplier: Exact composition of multiplier symbols -/
theorem checked (q : ℝ) (G : ℝ → ℝ) :
    G (Real.cos (Real.pi/2*(1-q))) = G (Real.sin (Real.pi*q/2)) := by
  rw [show Real.pi/2*(1-q)=Real.pi/2-Real.pi*q/2 by ring,Real.cos_pi_div_two_sub]
end M15.Semantic504Batch10.G033
#print axioms M15.Semantic504Batch10.G033.checked
-- END G033
-- BEGIN G034
namespace M15.Semantic504Batch10.G034
/-- M15 eq:m17-hopf-differential: Principal differential coefficient under affine zonal change -/
theorem checked (θ : ℝ) :
    (1-(1-2*θ/Real.pi)^2)*(Real.pi/2)^2 = θ*(Real.pi-θ) := by
  field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch10.G034
#print axioms M15.Semantic504Batch10.G034.checked
-- END G034
-- BEGIN G035
namespace M15.Semantic504Batch10.G035
/-- M15 eq:m17-hopf-commutator: Exact differential commutator on second-order product jets -/
theorem checked (p pp g gp gpp v vp vpp : ℝ) :
    -4*(pp*(gp*v+g*vp)+p*(gpp*v+2*gp*vp+g*vpp))-g*(-4*(pp*vp+p*vpp)) = -4*((pp*gp+p*gpp)*v+2*p*gp*vp) := by
  ring
end M15.Semantic504Batch10.G035
#print axioms M15.Semantic504Batch10.G035.checked
-- END G035
-- BEGIN G036
namespace M15.Semantic504Batch10.G036
/-- M15 eq:m17-hopf-commutator-part2: Derivative of the stated commutator weight p -/
theorem checked (θ : ℝ) :
    HasDerivAt (fun t => t*(Real.pi-t)) (Real.pi-2*θ) θ := by
  convert (hasDerivAt_id θ).mul ((hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ)) using 1 <;> simp [id] <;> ring
end M15.Semantic504Batch10.G036
#print axioms M15.Semantic504Batch10.G036.checked
-- END G036
-- BEGIN G037
namespace M15.Semantic504Batch10.G037
/-- M15 eq:m15-cone-pi3-explicit: Exact matching of adjacent formulas at the transition points -/
theorem checked  :
    (16*(1/3:ℝ)=36*(1/3)*(1+1/3)/(3*(1/3)^2+2*(1/3)+2)) ∧ (36*(1/2:ℝ)*(1+1/2)/(3*(1/2)^2+2*(1/2)+2)=24*(1/2)*(1+1/2)/(4*(1/2)^2+1/2+1)) := by
  norm_num
end M15.Semantic504Batch10.G037
#print axioms M15.Semantic504Batch10.G037.checked
-- END G037
-- BEGIN G039
namespace M15.Semantic504Batch10.G039
/-- M15 eq:m17-res-r-derivative: Derivative of square-root radial variable -/
theorem checked (p η : ℝ) (h : 0 < η^2+p*(1-η^2)) :
    HasDerivAt (fun x => Real.sqrt (η^2+x*(1-η^2))) ((1-η^2)/(2*Real.sqrt (η^2+p*(1-η^2)))) p := by
  convert ((hasDerivAt_const p (η^2)).add ((hasDerivAt_id p).mul_const (1-η^2))).sqrt h.ne' using 1 <;> simp [id]
end M15.Semantic504Batch10.G039
#print axioms M15.Semantic504Batch10.G039.checked
-- END G039
-- BEGIN G041
namespace M15.Semantic504Batch10.G041
/-- M15 eq:m17-res-h-W: Langevin regularized h expression after substitution -/
theorem checked (u L : ℝ) (hu : u ≠ 0) (hL : L ≠ 0) :
    8/(1-(1-2*L/u)) = 4*u/L := by
  have h : 1-(1-2*L/u)=2*L/u := by ring
  rw [h]; field_simp [hu,hL] <;> ring
end M15.Semantic504Batch10.G041
#print axioms M15.Semantic504Batch10.G041.checked
-- END G041
-- BEGIN G045
namespace M15.Semantic504Batch10.G045
/-- M15 eq:stirling-remainder: Logarithmic decomposition of the stated Stirling remainder -/
theorem checked (n : ℕ) (hn : 0<n) :
    Real.log ((n.factorial:ℝ)*Real.exp n/((n:ℝ)^n*Real.sqrt (2*Real.pi*n))) = Real.log n.factorial+n-(n:ℝ)*Real.log n-Real.log (Real.sqrt (2*Real.pi*n)) := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hfac : (n.factorial:ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (2*Real.pi*n) ≠ 0 := by positivity
  rw [Real.log_div (mul_ne_zero hfac (Real.exp_ne_zero _)) (mul_ne_zero (pow_ne_zero _ hnR) hs),Real.log_mul hfac (Real.exp_ne_zero _),Real.log_exp,Real.log_mul (pow_ne_zero _ hnR) hs,Real.log_pow]; ring
end M15.Semantic504Batch10.G045
#print axioms M15.Semantic504Batch10.G045.checked
-- END G045
-- BEGIN G048
namespace M15.Semantic504Batch10.G048
/-- M15 eq:gaussian-cycloid-vertex: Exact equality of cycloid vertex ratio and Eulerian sinc -/
theorem checked (a : ℝ) (ha : a≠0) :
    a*(1-Real.cos Real.pi)/(a*(Real.pi-Real.sin Real.pi))=Real.sin (Real.pi/2)/(Real.pi/2) := by
  rw [Real.cos_pi,Real.sin_pi,Real.sin_pi_div_two]; field_simp [ha,Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch10.G048
#print axioms M15.Semantic504Batch10.G048.checked
-- END G048
-- BEGIN G050
namespace M15.Semantic504Batch10.G050
/-- M15 eq:eulerian-triangle-profile: Bounds of actual triangular profile on its support -/
theorem checked (x : ℝ) (h1 : 1/4≤x) (h2 : x≤3/4) :
    0 ≤ 2*(1/3-|x-1/2|) ∧ 2*(1/3-|x-1/2|) ≤ 2/3 := by
  constructor
  · have h : |x-1/2| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩; linarith
  · linarith [abs_nonneg (x-1/2)]
end M15.Semantic504Batch10.G050
#print axioms M15.Semantic504Batch10.G050.checked
-- END G050
-- BEGIN G051
namespace M15.Semantic504Batch10.G051
/-- M15 eq:cardioid-half-angle: Exact exponential half-angle factorization -/
theorem checked (θ : ℂ) :
    Complex.exp (Complex.I*θ)-1 = Complex.exp (Complex.I*(θ/2))*(Complex.exp (Complex.I*(θ/2))-Complex.exp (-(Complex.I*(θ/2)))) := by
  rw [mul_sub,← Complex.exp_add,← Complex.exp_add,show Complex.I*(θ/2)+Complex.I*(θ/2)=Complex.I*θ by ring,add_neg_cancel,Complex.exp_zero]
end M15.Semantic504Batch10.G051
#print axioms M15.Semantic504Batch10.G051.checked
-- END G051
-- BEGIN G052
namespace M15.Semantic504Batch10.G052
/-- M15 eq:cardioid-stability: Norm estimate for difference of squared characteristic functions -/
theorem checked (f g : ℂ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖f^2-g^2‖ ≤ 2*‖f-g‖ := by
  rw [show f^2-g^2=(f-g)*(f+g) by ring,norm_mul]
  have hh : ‖f+g‖ ≤ 2 := le_trans (norm_add_le _ _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg (f-g))]
end M15.Semantic504Batch10.G052
#print axioms M15.Semantic504Batch10.G052.checked
-- END G052
-- BEGIN G053
namespace M15.Semantic504Batch10.G053
/-- M15 eq:mm-quadratic-family: Viète relations for complementary root -/
theorem checked (a w : ℂ) (h : w^2-a*w-1=0) :
    (a-w)^2-a*(a-w)-1=0 ∧ w*(a-w)=-1 := by
  constructor
  · linear_combination h
  · linear_combination -h
end M15.Semantic504Batch10.G053
#print axioms M15.Semantic504Batch10.G053.checked
-- END G053
-- BEGIN G054
namespace M15.Semantic504Batch10.G054
/-- M15 eq:agnesi-CM: Exact modular squared-point sum -/
theorem checked (s : ℝ) (hs : s^2=2) (hn : s≠0) :
    -((Complex.I/(s:ℂ))^2+(Complex.I*(s:ℂ))^2) = (5/2:ℂ) := by
  have hc : (s:ℂ)^2=2 := by exact_mod_cast hs
  have hcn : (s:ℂ)≠0 := by exact_mod_cast hn
  rw [div_pow,mul_pow,Complex.I_sq,hc]; norm_num
end M15.Semantic504Batch10.G054
#print axioms M15.Semantic504Batch10.G054.checked
-- END G054
-- BEGIN G055
namespace M15.Semantic504Batch10.G055
/-- M15 eq:agnesi-CM-decimal: Rational enclosure of printed C6 value, independently verified -/
theorem checked  :
    (1.58113883008418966599944677221635926685976:ℝ) < Real.sqrt (5/2) ∧ Real.sqrt (5/2) < 1.58113883008418966599944677221635926685978 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤5/2 by norm_num)
  have hs := Real.sqrt_nonneg (5/2:ℝ)
  constructor <;> nlinarith
end M15.Semantic504Batch10.G055
#print axioms M15.Semantic504Batch10.G055.checked
-- END G055
-- BEGIN G057
namespace M15.Semantic504Batch10.G057
/-- M15 eq:ridge-agnesi-profile: Exact derivative of Agnesi profile -/
theorem checked (x : ℝ) :
    HasDerivAt (fun y => 1/(1+y^2)) (-2*x/(1+x^2)^2) x := by
  have h : 1+x^2 ≠ 0 := by positivity
  convert (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)) h using 1 <;> simp [id] <;> ring
end M15.Semantic504Batch10.G057
#print axioms M15.Semantic504Batch10.G057.checked
-- END G057
-- BEGIN G059
namespace M15.Semantic504Batch10.G059
/-- M15 eq:kv-golden: Strict negative polar curvature from explicit golden expression -/
theorem checked (M : ℝ) (hM : M ≠ 0) :
    (3*Real.sqrt 5-7)/(8*M^2)<0 := by
  apply div_neg_of_neg_of_pos
  · have h := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num); have hp := Real.sqrt_nonneg 5; nlinarith
  · positivity
end M15.Semantic504Batch10.G059
#print axioms M15.Semantic504Batch10.G059.checked
-- END G059
-- BEGIN G061
namespace M15.Semantic504Batch10.G061
/-- M15 eq:eb-optical-critical-curvature: Curvature formula after substitution of impact parameter -/
theorem checked (n m z : ℝ) (h : 0≤n^2+3*m^2) :
    -1/(Real.sqrt (n^2+3*m^2)*Real.exp z)^2 = -1/((n^2+3*m^2)*Real.exp (2*z)) := by
  rw [mul_pow,Real.sq_sqrt h,← Real.exp_nat_mul]; norm_num
end M15.Semantic504Batch10.G061
#print axioms M15.Semantic504Batch10.G061.checked
-- END G061
-- BEGIN G062
namespace M15.Semantic504Batch10.G062
/-- M15 eq:eb-emission-agnesi: Derivative of normalized arctangent emission intensity -/
theorem checked (r : ℝ) :
    HasDerivAt (fun x => (Real.pi/2-Real.arctan (x-5))/(Real.pi/2-Real.arctan (-3))) (-(1/(1+(r-5)^2))/(Real.pi/2-Real.arctan (-3))) r := by
  have h := (Real.hasDerivAt_arctan (r-5)).comp r ((hasDerivAt_id r).sub_const 5)
  convert ((hasDerivAt_const r (Real.pi/2)).sub h).div_const (Real.pi/2-Real.arctan (-3)) using 1 <;> simp [Function.comp_def,id]
end M15.Semantic504Batch10.G062
#print axioms M15.Semantic504Batch10.G062.checked
-- END G062
-- BEGIN G063
namespace M15.Semantic504Batch10.G063
/-- M15 eq:eb-asymmetric-factorisation: Expansion of first-order factorization on function jets -/
theorem checked (W Wp V f fp fpp : ℝ) :
    -fpp+Wp*f+W*fp+W*(-fp+W*f)+V*f = -fpp+(Wp+W^2+V)*f := by
  ring
end M15.Semantic504Batch10.G063
#print axioms M15.Semantic504Batch10.G063.checked
-- END G063
-- BEGIN G064
namespace M15.Semantic504Batch10.G064
/-- M15 eq:eb-em-positive-defect: Explicit positive-frequency commutator defect from differentiating q/f² -/
theorem checked (x μ k q f fp qp v : ℝ) (hf : f≠0) (h : qp=2*x) (hfp : fp=2*μ*f/q) (hq : q≠0) :
    -k^2*q*(qp/f^2-2*q*fp/f^3)-2*x*k^2*q/f^2 = -4*k^2*(x-μ)*q/f^2 := by
  rw [h,hfp]; field_simp [hf,hq] <;> ring
end M15.Semantic504Batch10.G064
#print axioms M15.Semantic504Batch10.G064.checked
-- END G064
-- BEGIN G067
namespace M15.Semantic504Batch10.G067
/-- M15 eq:eb-band-weighted: Two-sided weighted estimate from absolute power error -/
theorem checked (η x y : ℝ) (hx : 0≤x) (h : |y-x|≤η*x) :
    (1-η)*x≤y ∧ y≤(1+η)*x := by
  have hh := abs_le.mp h; constructor <;> linarith [hh.1,hh.2]
end M15.Semantic504Batch10.G067
#print axioms M15.Semantic504Batch10.G067.checked
-- END G067
-- BEGIN G068
namespace M15.Semantic504Batch10.G068
/-- M15 eq:ultrastationary-inverse-metric: Inverse metric identity in one spatial dimension -/
theorem checked (a h : ℝ) (hh : h≠0) :
    (!![-1,a;a,h-a^2] : Matrix (Fin 2) (Fin 2) ℝ)*!![-1+a^2/h,a/h;a/h,1/h] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> field_simp [hh] <;> ring
end M15.Semantic504Batch10.G068
#print axioms M15.Semantic504Batch10.G068.checked
-- END G068
-- BEGIN G070
namespace M15.Semantic504Batch10.G070
/-- M15 eq:ultrastationary-gauge-covariance: First-order gauge covariance with derivative of phase included -/
theorem checked (E ψ ψp a χp ω : ℂ) :
    E*ψp+Complex.I*ω*χp*E*ψ-Complex.I*ω*(a+χp)*(E*ψ)=E*(ψp-Complex.I*ω*a*ψ) := by
  ring
end M15.Semantic504Batch10.G070
#print axioms M15.Semantic504Batch10.G070.checked
-- END G070
-- BEGIN G071
namespace M15.Semantic504Batch10.G071
/-- M15 eq:ultrastationary-covariant-commutator: Exact commutator of magnetic derivative jets -/
theorem checked (ω ai aj aij aji ψ ψi ψj ψij : ℂ) :
    (ψij-Complex.I*ω*aij*ψ-Complex.I*ω*aj*ψi-Complex.I*ω*ai*(ψj-Complex.I*ω*aj*ψ))-(ψij-Complex.I*ω*aji*ψ-Complex.I*ω*ai*ψj-Complex.I*ω*aj*(ψi-Complex.I*ω*ai*ψ)) = -Complex.I*ω*(aij-aji)*ψ := by
  ring
end M15.Semantic504Batch10.G071
#print axioms M15.Semantic504Batch10.G071.checked
-- END G071
-- BEGIN G072
namespace M15.Semantic504Batch10.G072
/-- M15 eq:mellin-monodromy-norm: Pointwise sharp multiplier upper bound on frequency window -/
theorem checked (n ξ : ℝ) (hξ : |ξ|≤1/2) :
    Real.exp (-2*Real.pi*n*ξ)≤Real.exp (Real.pi*|n|) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hξ (abs_nonneg n)
  have h2 := neg_le_abs (n*ξ)
  rw [abs_mul] at h2
  nlinarith [mul_le_mul_of_nonneg_left (le_trans h2 h) Real.pi_pos.le]
end M15.Semantic504Batch10.G072
#print axioms M15.Semantic504Batch10.G072.checked
-- END G072
-- BEGIN G075
namespace M15.Semantic504Batch10.G075
/-- M15 eq:m17-res-f-series: Composition of inverse Langevin polynomial through degree five -/
theorem checked (x : ℝ) :
    ((2 * x) + ((-1/45) * (((6 * x) + ((72/5) * (x ^ 3)) + ((9504/175) * (x ^ 5))) ^ 3)) + ((2/945) * (((6 * x) + ((72/5) * (x ^ 3)) + ((9504/175) * (x ^ 5))) ^ 5)) + ((24/5) * (x ^ 3)) + ((3168/175) * (x ^ 5))) = (2 * x) + x^7*((-13824/875) + ((30647808/30625) * (x ^ 2)) + ((1147613184/153125) * (x ^ 4)) + ((209669824512/5359375) * (x ^ 6)) + ((3644739846144/26796875) * (x ^ 8)) + ((14246153551872/37515625) * (x ^ 10)) + ((144845354041344/187578125) * (x ^ 12)) + ((329648047128576/262609375) * (x ^ 14)) + ((43513542220972032/32826171875) * (x ^ 16)) + ((5743787573168308224/5744580078125) * (x ^ 18))) := by
  ring
end M15.Semantic504Batch10.G075
#print axioms M15.Semantic504Batch10.G075.checked
-- END G075
-- BEGIN G076
namespace M15.Semantic504Batch10.G076
/-- M15 eq:ew-xseries: Squared arclength derivative polynomial has coefficients through x⁴ -/
theorem checked (n x : ℝ) :
    ((1 + ((1/2) * (x ^ 2)) + (5 * (x ^ 4) * ((-1/40) + ((1/30) * n)))) ^ 2) = (1 + ((x + ((1/6) * n * (x ^ 3)) + ((1/480) * n * (x ^ 5) * (-1 + (5 * n)))) ^ 2)) + x^6*((-1/8) + ((-7/144) * (n ^ 2)) + ((1/64) * (x ^ 2)) + ((41/240) * n) + ((-1/24) * n * (x ^ 2)) + ((-1/288) * (n ^ 3) * (x ^ 2)) + ((-1/9216) * (n ^ 4) * (x ^ 4)) + ((-1/230400) * (n ^ 2) * (x ^ 4)) + ((1/23040) * (n ^ 3) * (x ^ 4)) + ((41/1440) * (n ^ 2) * (x ^ 2))) := by
  ring
end M15.Semantic504Batch10.G076
#print axioms M15.Semantic504Batch10.G076.checked
-- END G076
-- BEGIN G077
namespace M15.Semantic504Batch10.G077
/-- M15 eq:ew-useries: Composition of proposed inverse arclength expansion through degree five -/
theorem checked (n x : ℝ) :
    (x + ((-1/6) * (x ^ 3)) + ((1/6) * ((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-1/30) * n)))) ^ 3)) + ((x ^ 5) * ((13/120) + ((-1/30) * n))) + (((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-1/30) * n)))) ^ 5) * ((-1/40) + ((1/30) * n)))) = x + x^7*((4/45) + ((-371293/995328000000) * (x ^ 18)) + ((-129623/4976640000) * (x ^ 14)) + ((-35633/62208000) * (x ^ 10)) + ((-1019/25920) * (x ^ 2)) + ((-203/32400) * (x ^ 6)) + ((-2/45) * n) + ((1517/86400) * (x ^ 4)) + ((1859/15552000) * (x ^ 12)) + ((28561/9953280000) * (x ^ 16)) + ((60121/31104000) * (x ^ 8)) + ((-80953/23328000) * n * (x ^ 8)) + ((-41743/37324800000) * (n ^ 2) * (x ^ 18)) + ((-12389/46656000) * n * (x ^ 12)) + ((-2197/298598400) * n * (x ^ 16)) + ((-2069/2916000) * (n ^ 2) * (x ^ 10)) + ((-533/10368000) * (n ^ 2) * (x ^ 14)) + ((-377/2332800000) * (n ^ 4) * (x ^ 18)) + ((-331/16200) * n * (x ^ 4)) + ((-131/2916000) * (n ^ 3) * (x ^ 12)) + ((-37/11664000) * (n ^ 4) * (x ^ 14)) + ((-31/162000) * (n ^ 3) * (x ^ 8)) + ((-13/5184000) * (n ^ 3) * (x ^ 16)) + ((-1/180) * (n ^ 2) * (x ^ 2)) + ((-1/270) * (n ^ 2) * (x ^ 6)) + ((-1/81000) * (n ^ 4) * (x ^ 10)) + ((-1/29160000) * (n ^ 5) * (x ^ 16)) + ((-1/729000000) * (n ^ 6) * (x ^ 18)) + ((1/27) * n * (x ^ 2)) + ((1/2700) * (n ^ 3) * (x ^ 6)) + ((1/243000) * (n ^ 4) * (x ^ 12)) + ((1/4860000) * (n ^ 5) * (x ^ 14)) + ((11/23328000) * (n ^ 4) * (x ^ 16)) + ((13/81000) * (n ^ 3) * (x ^ 10)) + ((17/729000000) * (n ^ 5) * (x ^ 18)) + ((23/5400) * (n ^ 2) * (x ^ 4)) + ((29/1555200) * (n ^ 3) * (x ^ 14)) + ((169/291600000) * (n ^ 3) * (x ^ 18)) + ((1183/186624000) * (n ^ 2) * (x ^ 16)) + ((2017/11664000) * (n ^ 2) * (x ^ 12)) + ((2927/1944000) * (n ^ 2) * (x ^ 8)) + ((3947/388800) * n * (x ^ 6)) + ((14123/11664000) * n * (x ^ 10)) + ((47827/746496000) * n * (x ^ 14)) + ((199927/186624000000) * n * (x ^ 18))) := by
  ring
end M15.Semantic504Batch10.G077
#print axioms M15.Semantic504Batch10.G077.checked
-- END G077
-- BEGIN G078
namespace M15.Semantic504Batch10.G078
/-- M15 eq:ew-rjet: Arclength composition of radius jet through fourth order -/
theorem checked (n x : ℝ) :
    (1 + ((1/2) * ((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-1/30) * n)))) ^ 2)) + ((1/24) * n * ((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-1/30) * n)))) ^ 4)) + ((1/2880) * n * ((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-1/30) * n)))) ^ 6) * (-1 + (5 * n)))) = (1 + ((1/2) * (x ^ 2)) + ((1/24) * (x ^ 4) * (-4 + n))) + x^6*((11/90) + ((-59/960) * n) + ((-13/720) * (x ^ 2)) + ((1/576) * (n ^ 2)) + ((169/28800) * (x ^ 4)) + ((-4826809/8599633920000000) * n * (x ^ 24)) + ((-1861873/1074954240000) * (n ^ 2) * (x ^ 18)) + ((-721123/1791590400000) * (n ^ 3) * (x ^ 20)) + ((-537589/358318080000) * n * (x ^ 16)) + ((-485537/14332723200000) * (n ^ 2) * (x ^ 22)) + ((-192071/22394880000) * (n ^ 3) * (x ^ 16)) + ((-99169/186624000) * (n ^ 2) * (x ^ 10)) + ((-32947/829440000) * (n ^ 2) * (x ^ 14)) + ((-29597/24883200) * n * (x ^ 8)) + ((-28561/559872000000) * n * (x ^ 20)) + ((-28561/4777574400000) * (n ^ 3) * (x ^ 24)) + ((-25741/33592320000) * (n ^ 4) * (x ^ 18)) + ((-18547/335923200) * n * (x ^ 12)) + ((-10661/3110400) * (n ^ 2) * (x ^ 6)) + ((-3887/149299200000) * (n ^ 4) * (x ^ 22)) + ((-3547/466560000) * (n ^ 4) * (x ^ 14)) + ((-2873/1679616000000) * (n ^ 5) * (x ^ 24)) + ((-1091/18662400000) * (n ^ 5) * (x ^ 20)) + ((-893/64800) * n * (x ^ 4)) + ((-649/7464960) * (n ^ 3) * (x ^ 12)) + ((-397/1036800) * (n ^ 3) * (x ^ 8)) + ((-329/279936000000) * (n ^ 6) * (x ^ 22)) + ((-197/4199040000000) * (n ^ 7) * (x ^ 24)) + ((-31/58320000) * (n ^ 5) * (x ^ 16)) + ((-11/432000) * (n ^ 4) * (x ^ 10)) + ((-7/960) * (n ^ 2) * (x ^ 2)) + ((-1/2880) * (n ^ 3) * (x ^ 4)) + ((-1/777600) * (n ^ 5) * (x ^ 12)) + ((-1/93312000) * (n ^ 6) * (x ^ 18)) + ((-1/2332800000) * (n ^ 7) * (x ^ 20)) + ((1/34560) * (n ^ 4) * (x ^ 8)) + ((1/1440000) * (n ^ 5) * (x ^ 14)) + ((1/31104000) * (n ^ 6) * (x ^ 16)) + ((1/13996800000) * (n ^ 7) * (x ^ 22)) + ((1/419904000000) * (n ^ 8) * (x ^ 24)) + ((29/1555200) * (n ^ 4) * (x ^ 12)) + ((49/86400) * (n ^ 3) * (x ^ 6)) + ((89/2880) * n * (x ^ 2)) + ((139/17496000000) * (n ^ 6) * (x ^ 20)) + ((227/43200) * (n ^ 2) * (x ^ 4)) + ((481/1244160000000) * (n ^ 6) * (x ^ 24)) + ((619/4199040000) * (n ^ 5) * (x ^ 18)) + ((829/3888000) * (n ^ 3) * (x ^ 10)) + ((871/111974400000) * (n ^ 5) * (x ^ 22)) + ((2249/1244160000) * (n ^ 3) * (x ^ 18)) + ((10979/8294400) * (n ^ 2) * (x ^ 8)) + ((14591/3110400) * n * (x ^ 6)) + ((24089/111974400000) * (n ^ 4) * (x ^ 20)) + ((35941/11197440000) * (n ^ 4) * (x ^ 16)) + ((49301/335923200) * (n ^ 2) * (x ^ 12)) + ((64361/186624000) * n * (x ^ 10)) + ((159697/5598720000) * (n ^ 3) * (x ^ 14)) + ((160381/3583180800000) * (n ^ 3) * (x ^ 22)) + ((195533/597196800000) * (n ^ 2) * (x ^ 20)) + ((300989/1074954240000) * n * (x ^ 18)) + ((371293/71663616000000) * n * (x ^ 22)) + ((463567/107495424000000) * (n ^ 4) * (x ^ 24)) + ((506779/44789760000) * n * (x ^ 14)) + ((3258073/358318080000) * (n ^ 2) * (x ^ 16)) + ((33045077/8599633920000000) * (n ^ 2) * (x ^ 24))) := by
  ring
end M15.Semantic504Batch10.G078
#print axioms M15.Semantic504Batch10.G078.checked
-- END G078
-- BEGIN G079
namespace M15.Semantic504Batch10.G079
/-- M15 eq:ew-angular-numerator: Exact numerator jet via differentiation and product -/
theorem checked (n x : ℝ) :
    (1 + ((x + ((1/6) * n * (x ^ 3)) + ((1/480) * n * (x ^ 5) * (-1 + (5 * n)))) ^ 2) + (-1 * (1 + ((1/2) * n * (x ^ 2)) + ((1/96) * n * (x ^ 4) * (-1 + (5 * n)))) * (1 + ((1/2) * (x ^ 2)) + ((1/24) * n * (x ^ 4)) + ((1/2880) * n * (x ^ 6) * (-1 + (5 * n)))))) = (((1/2) * (x ^ 2) * (1 + (-1 * n))) + ((-5/96) * n * (x ^ 4) * (-1 + n))) + x^6*(((1/720) * n) + ((-1/11520) * (n ^ 2) * (x ^ 2)) + ((-1/138240) * (n ^ 3) * (x ^ 4)) + ((1/2304) * (n ^ 3) * (x ^ 2)) + ((1/55296) * (n ^ 4) * (x ^ 4)) + ((1/1382400) * (n ^ 2) * (x ^ 4))) := by
  ring
end M15.Semantic504Batch10.G079
#print axioms M15.Semantic504Batch10.G079.checked
-- END G079
-- BEGIN G080
namespace M15.Semantic504Batch10.G080
/-- M15 eq:ew-scalar-jet: Cross-multiplied scalar curvature jet through degree two -/
theorem checked (n x : ℝ) :
    (2 + (-2 * ((x + ((1/6) * (x ^ 3) * (-4 + n))) ^ 2)) + (-1 * (1 + ((1/2) * (x ^ 2) * (-4 + n))) * (4 + (2 * (x ^ 2)) + ((1/6) * (x ^ 4) * (-4 + n))))) = (((1 + ((1/2) * (x ^ 2)) + ((1/24) * (x ^ 4) * (-4 + n))) ^ 2) * (-2 + ((x ^ 2) * (6 + (-2 * n))))) + x^4*((7/6) + ((-37/18) * (x ^ 2)) + ((-1/6) * (x ^ 6)) + ((1/3) * n) + ((19/18) * (x ^ 4)) + ((-11/18) * n * (x ^ 4)) + ((-11/288) * (n ^ 2) * (x ^ 6)) + ((1/36) * (n ^ 2) * (x ^ 2)) + ((1/288) * (n ^ 3) * (x ^ 6)) + ((5/36) * n * (x ^ 6)) + ((19/36) * n * (x ^ 2)) + ((25/288) * (n ^ 2) * (x ^ 4))) := by
  ring
end M15.Semantic504Batch10.G080
#print axioms M15.Semantic504Batch10.G080.checked
-- END G080
-- BEGIN G081
namespace M15.Semantic504Batch10.G081
/-- M15 eq:ew-angular-jet: Reciprocal squared radius expansion by exact product residual -/
theorem checked (n x : ℝ) :
    1 = (((1 + ((1/2) * (x ^ 2)) + ((1/24) * (x ^ 4) * (-4 + n))) ^ 2) * (1 + (-1 * (x ^ 2)) + ((1/12) * (x ^ 4) * (13 + (-1 * n))))) + x^6*(-1 + ((-13/432) * (x ^ 6)) + ((-5/48) * (x ^ 2)) + ((1/8) * n) + ((5/24) * (x ^ 4)) + ((-7/96) * n * (x ^ 4)) + ((-7/2304) * (n ^ 2) * (x ^ 6)) + ((-1/24) * n * (x ^ 2)) + ((1/192) * (n ^ 2) * (x ^ 2)) + ((1/192) * (n ^ 2) * (x ^ 4)) + ((1/6912) * (n ^ 3) * (x ^ 6)) + ((5/288) * n * (x ^ 6))) := by
  ring
end M15.Semantic504Batch10.G081
#print axioms M15.Semantic504Batch10.G081.checked
-- END G081
-- BEGIN G082
namespace M15.Semantic504Batch10.G082
/-- M15 eq:ew-jg-rho-jet: Square of normal radius jet -/
theorem checked (n x : ℝ) :
    (((1 + ((1/2) * (x ^ 2)) + ((1/24) * n * (x ^ 4)) + ((1/2880) * n * (x ^ 6) * (-1 + (5 * n)))) ^ 2) + (-1 * (x ^ 2))) = ((1 + ((1/24) * (x ^ 4) * (3 + n))) ^ 2) + x^6*(((-1/64) * (x ^ 2)) + ((1/288) * (n ^ 2)) + ((59/1440) * n) + ((-31/2880) * n * (x ^ 2)) + ((-1/34560) * (n ^ 2) * (x ^ 4)) + ((-1/829440) * (n ^ 3) * (x ^ 6)) + ((1/576) * (n ^ 2) * (x ^ 2)) + ((1/6912) * (n ^ 3) * (x ^ 4)) + ((1/331776) * (n ^ 4) * (x ^ 6)) + ((1/8294400) * (n ^ 2) * (x ^ 6))) := by
  ring
end M15.Semantic504Batch10.G082
#print axioms M15.Semantic504Batch10.G082.checked
-- END G082
-- BEGIN G083
namespace M15.Semantic504Batch10.G083
/-- M15 eq:ew-jg-r2-jet: Exact squared radius jet -/
theorem checked (n x : ℝ) :
    ((1 + ((1/2) * (x ^ 2)) + ((1/24) * (x ^ 4) * (-4 + n))) ^ 2) = (1 + (x ^ 2) + ((1/12) * (x ^ 4) * (-1 + n))) + x^6*((-1/6) + ((1/24) * n) + ((1/36) * (x ^ 2)) + ((-1/72) * n * (x ^ 2)) + ((1/576) * (n ^ 2) * (x ^ 2))) := by
  ring
end M15.Semantic504Batch10.G083
#print axioms M15.Semantic504Batch10.G083.checked
-- END G083
-- BEGIN G084
namespace M15.Semantic504Batch10.G084
/-- M15 eq:ew-jg-vol-jet: Antiderivative coefficients of squared radius (dimensionless) -/
theorem checked (n x : ℝ) :
    (2 + (2 * (x ^ 2)) + ((1/6) * (x ^ 4) * (-1 + n))) = ((1 + ((1/2) * (x ^ 2)) + ((1/24) * (x ^ 4) * (-4 + n))) * (2 + (x ^ 2) + ((1/12) * (x ^ 4) * (-4 + n)))) + x^6*((1/3) + ((-1/12) * n) + ((-1/18) * (x ^ 2)) + ((-1/288) * (n ^ 2) * (x ^ 2)) + ((1/36) * n * (x ^ 2))) := by
  ring
end M15.Semantic504Batch10.G084
#print axioms M15.Semantic504Batch10.G084.checked
-- END G084
-- BEGIN G085
namespace M15.Semantic504Batch10.G085
/-- M15 eq:ew-law-r4: Fourth derivative coefficient via characteristic-law and arclength composition -/
theorem checked (v w x : ℝ) :
    (1 + ((1/2) * ((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-2/5) * v)))) ^ 2)) + (((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-2/5) * v)))) ^ 6) * (((1/8) * (v ^ 2)) + ((1/24) * w))) + ((1/2) * v * ((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-2/5) * v)))) ^ 4))) = (1 + ((1/2) * (x ^ 2)) + ((x ^ 4) * ((-1/6) + ((1/2) * v)))) + x^6*((11/90) + ((-13/720) * (x ^ 2)) + ((-11/15) * v) + ((1/8) * (v ^ 2)) + ((1/24) * w) + ((169/28800) * (x ^ 4)) + ((-940693/311040000) * (v ^ 2) * (x ^ 14)) + ((-371293/82944000000) * (v ^ 3) * (x ^ 24)) + ((-371293/199065600000) * (v ^ 2) * (x ^ 22)) + ((-371293/597196800000) * w * (x ^ 22)) + ((-300989/2985984000) * (v ^ 2) * (x ^ 18)) + ((-300989/8957952000) * w * (x ^ 18)) + ((-139753/2592000) * (v ^ 2) * (x ^ 10)) + ((-129623/414720000) * (v ^ 3) * (x ^ 20)) + ((-35633/5184000) * (v ^ 3) * (x ^ 16)) + ((-24973/37324800) * w * (x ^ 14)) + ((-17537/43200) * (v ^ 2) * (x ^ 6)) + ((-17449/216000) * (v ^ 3) * (x ^ 12)) + ((-3799/45000) * (v ^ 4) * (x ^ 14)) + ((-2197/5184000) * v * (x ^ 12)) + ((-2197/8640000) * (v ^ 4) * (x ^ 22)) + ((-2197/10800000) * (v ^ 5) * (x ^ 24)) + ((-1921/311040) * w * (x ^ 10)) + ((-1651/129600) * v * (x ^ 8)) + ((-1651/216000) * (v ^ 4) * (x ^ 18)) + ((-869/5400) * v * (x ^ 4)) + ((-637/90000) * (v ^ 5) * (x ^ 20)) + ((-487/1200) * (v ^ 3) * (x ^ 8)) + ((-137/5184) * w * (x ^ 6)) + ((-49/750) * (v ^ 5) * (x ^ 16)) + ((-41/125) * (v ^ 4) * (x ^ 10)) + ((-37/40) * (v ^ 2) * (x ^ 2)) + ((-24/3125) * (v ^ 7) * (x ^ 20)) + ((-13/7500) * (v ^ 6) * (x ^ 22)) + ((-13/15625) * (v ^ 7) * (x ^ 24)) + ((-4/25) * (v ^ 5) * (x ^ 12)) + ((-3/10) * (v ^ 3) * (x ^ 4)) + ((-2/125) * (v ^ 6) * (x ^ 18)) + ((-1/24) * w * (x ^ 2)) + ((2/45) * w * (x ^ 4)) + ((3/10) * (v ^ 4) * (x ^ 8)) + ((4/3125) * (v ^ 7) * (x ^ 22)) + ((6/125) * (v ^ 6) * (x ^ 16)) + ((8/15625) * (v ^ 8) * (x ^ 24)) + ((11/30) * v * (x ^ 2)) + ((22/1875) * (v ^ 6) * (x ^ 20)) + ((46/75) * (v ^ 2) * (x ^ 4)) + ((58/625) * (v ^ 5) * (x ^ 14)) + ((61/3375) * (v ^ 5) * (x ^ 18)) + ((73/100) * (v ^ 3) * (x ^ 6)) + ((151/750) * (v ^ 4) * (x ^ 12)) + ((169/48000) * v * (x ^ 10)) + ((169/80000) * (v ^ 4) * (x ^ 20)) + ((169/180000) * (v ^ 5) * (x ^ 22)) + ((169/300000) * (v ^ 6) * (x ^ 24)) + ((539/2250) * (v ^ 3) * (x ^ 10)) + ((1859/1296000) * (v ^ 3) * (x ^ 18)) + ((3181/207360) * w * (x ^ 8)) + ((4177/1749600) * w * (x ^ 12)) + ((6953/129600) * v * (x ^ 6)) + ((6953/216000) * (v ^ 4) * (x ^ 16)) + ((17287/1458000) * (v ^ 2) * (x ^ 12)) + ((28561/414720000) * v * (x ^ 14)) + ((28561/691200000) * (v ^ 4) * (x ^ 24)) + ((28561/829440000) * (v ^ 3) * (x ^ 22)) + ((28561/1555200000) * (v ^ 2) * (x ^ 20)) + ((28561/4665600000) * w * (x ^ 20)) + ((47137/345600) * (v ^ 2) * (x ^ 8)) + ((170329/6480000) * (v ^ 3) * (x ^ 14)) + ((537589/995328000) * (v ^ 2) * (x ^ 16)) + ((537589/2985984000) * w * (x ^ 16)) + ((4826809/23887872000000) * (v ^ 2) * (x ^ 24)) + ((4826809/71663616000000) * w * (x ^ 24)) + ((-371293/248832000000) * v * w * (x ^ 24)) + ((-129623/1244160000) * v * w * (x ^ 20)) + ((-35633/15552000) * v * w * (x ^ 16)) + ((-2741/129600) * v * w * (x ^ 12)) + ((-2197/25920000) * w * (v ^ 2) * (x ^ 22)) + ((-2197/32400000) * w * (v ^ 3) * (x ^ 24)) + ((-1651/648000) * w * (v ^ 2) * (x ^ 18)) + ((-637/270000) * w * (v ^ 3) * (x ^ 20)) + ((-127/5400) * w * (v ^ 2) * (x ^ 14)) + ((-59/720) * v * w * (x ^ 8)) + ((-49/2250) * w * (v ^ 3) * (x ^ 16)) + ((-13/22500) * w * (v ^ 4) * (x ^ 22)) + ((-13/46875) * w * (v ^ 5) * (x ^ 24)) + ((-8/3125) * w * (v ^ 5) * (x ^ 20)) + ((-4/75) * w * (v ^ 3) * (x ^ 12)) + ((-2/375) * w * (v ^ 4) * (x ^ 18)) + ((-1/10) * v * w * (x ^ 4)) + ((-1/15) * w * (v ^ 2) * (x ^ 10)) + ((1/10) * w * (v ^ 2) * (x ^ 8)) + ((1/12) * v * w * (x ^ 6)) + ((2/75) * w * (v ^ 3) * (x ^ 14)) + ((2/125) * w * (v ^ 4) * (x ^ 16)) + ((3/50) * w * (v ^ 2) * (x ^ 12)) + ((4/9375) * w * (v ^ 5) * (x ^ 22)) + ((8/46875) * w * (v ^ 6) * (x ^ 24)) + ((11/270) * v * w * (x ^ 10)) + ((22/5625) * w * (v ^ 4) * (x ^ 20)) + ((61/10125) * w * (v ^ 3) * (x ^ 18)) + ((169/240000) * w * (v ^ 2) * (x ^ 20)) + ((169/540000) * w * (v ^ 3) * (x ^ 22)) + ((169/900000) * w * (v ^ 4) * (x ^ 24)) + ((1859/3888000) * v * w * (x ^ 18)) + ((5353/777600) * v * w * (x ^ 14)) + ((6953/648000) * w * (v ^ 2) * (x ^ 16)) + ((28561/2073600000) * w * (v ^ 2) * (x ^ 24)) + ((28561/2488320000) * v * w * (x ^ 22))) := by
  ring
end M15.Semantic504Batch10.G085
#print axioms M15.Semantic504Batch10.G085.checked
-- END G085
-- BEGIN G086
namespace M15.Semantic504Batch10.G086
/-- M15 eq:ew-law-r6: Sixth derivative coefficient via characteristic-law and arclength composition -/
theorem checked (v w x : ℝ) :
    (1 + ((1/2) * ((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-2/5) * v)))) ^ 2)) + (((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-2/5) * v)))) ^ 6) * (((1/8) * (v ^ 2)) + ((1/24) * w))) + ((1/2) * v * ((x + ((-1/6) * (x ^ 3)) + ((x ^ 5) * ((13/120) + ((-2/5) * v)))) ^ 4))) = (1 + ((1/2) * (x ^ 2)) + ((x ^ 4) * ((-1/6) + ((1/2) * v))) + ((x ^ 6) * ((11/90) + ((-11/15) * v) + ((1/8) * (v ^ 2)) + ((1/24) * w)))) + x^8*((-13/720) + ((-37/40) * (v ^ 2)) + ((-1/24) * w) + ((11/30) * v) + ((169/28800) * (x ^ 2)) + ((-940693/311040000) * (v ^ 2) * (x ^ 12)) + ((-371293/82944000000) * (v ^ 3) * (x ^ 22)) + ((-371293/199065600000) * (v ^ 2) * (x ^ 20)) + ((-371293/597196800000) * w * (x ^ 20)) + ((-300989/2985984000) * (v ^ 2) * (x ^ 16)) + ((-300989/8957952000) * w * (x ^ 16)) + ((-139753/2592000) * (v ^ 2) * (x ^ 8)) + ((-129623/414720000) * (v ^ 3) * (x ^ 18)) + ((-35633/5184000) * (v ^ 3) * (x ^ 14)) + ((-24973/37324800) * w * (x ^ 12)) + ((-17537/43200) * (v ^ 2) * (x ^ 4)) + ((-17449/216000) * (v ^ 3) * (x ^ 10)) + ((-3799/45000) * (v ^ 4) * (x ^ 12)) + ((-2197/5184000) * v * (x ^ 10)) + ((-2197/8640000) * (v ^ 4) * (x ^ 20)) + ((-2197/10800000) * (v ^ 5) * (x ^ 22)) + ((-1921/311040) * w * (x ^ 8)) + ((-1651/129600) * v * (x ^ 6)) + ((-1651/216000) * (v ^ 4) * (x ^ 16)) + ((-869/5400) * v * (x ^ 2)) + ((-637/90000) * (v ^ 5) * (x ^ 18)) + ((-487/1200) * (v ^ 3) * (x ^ 6)) + ((-137/5184) * w * (x ^ 4)) + ((-49/750) * (v ^ 5) * (x ^ 14)) + ((-41/125) * (v ^ 4) * (x ^ 8)) + ((-24/3125) * (v ^ 7) * (x ^ 18)) + ((-13/7500) * (v ^ 6) * (x ^ 20)) + ((-13/15625) * (v ^ 7) * (x ^ 22)) + ((-4/25) * (v ^ 5) * (x ^ 10)) + ((-3/10) * (v ^ 3) * (x ^ 2)) + ((-2/125) * (v ^ 6) * (x ^ 16)) + ((2/45) * w * (x ^ 2)) + ((3/10) * (v ^ 4) * (x ^ 6)) + ((4/3125) * (v ^ 7) * (x ^ 20)) + ((6/125) * (v ^ 6) * (x ^ 14)) + ((8/15625) * (v ^ 8) * (x ^ 22)) + ((22/1875) * (v ^ 6) * (x ^ 18)) + ((46/75) * (v ^ 2) * (x ^ 2)) + ((58/625) * (v ^ 5) * (x ^ 12)) + ((61/3375) * (v ^ 5) * (x ^ 16)) + ((73/100) * (v ^ 3) * (x ^ 4)) + ((151/750) * (v ^ 4) * (x ^ 10)) + ((169/48000) * v * (x ^ 8)) + ((169/80000) * (v ^ 4) * (x ^ 18)) + ((169/180000) * (v ^ 5) * (x ^ 20)) + ((169/300000) * (v ^ 6) * (x ^ 22)) + ((539/2250) * (v ^ 3) * (x ^ 8)) + ((1859/1296000) * (v ^ 3) * (x ^ 16)) + ((3181/207360) * w * (x ^ 6)) + ((4177/1749600) * w * (x ^ 10)) + ((6953/129600) * v * (x ^ 4)) + ((6953/216000) * (v ^ 4) * (x ^ 14)) + ((17287/1458000) * (v ^ 2) * (x ^ 10)) + ((28561/414720000) * v * (x ^ 12)) + ((28561/691200000) * (v ^ 4) * (x ^ 22)) + ((28561/829440000) * (v ^ 3) * (x ^ 20)) + ((28561/1555200000) * (v ^ 2) * (x ^ 18)) + ((28561/4665600000) * w * (x ^ 18)) + ((47137/345600) * (v ^ 2) * (x ^ 6)) + ((170329/6480000) * (v ^ 3) * (x ^ 12)) + ((537589/995328000) * (v ^ 2) * (x ^ 14)) + ((537589/2985984000) * w * (x ^ 14)) + ((4826809/23887872000000) * (v ^ 2) * (x ^ 22)) + ((4826809/71663616000000) * w * (x ^ 22)) + ((-371293/248832000000) * v * w * (x ^ 22)) + ((-129623/1244160000) * v * w * (x ^ 18)) + ((-35633/15552000) * v * w * (x ^ 14)) + ((-2741/129600) * v * w * (x ^ 10)) + ((-2197/25920000) * w * (v ^ 2) * (x ^ 20)) + ((-2197/32400000) * w * (v ^ 3) * (x ^ 22)) + ((-1651/648000) * w * (v ^ 2) * (x ^ 16)) + ((-637/270000) * w * (v ^ 3) * (x ^ 18)) + ((-127/5400) * w * (v ^ 2) * (x ^ 12)) + ((-59/720) * v * w * (x ^ 6)) + ((-49/2250) * w * (v ^ 3) * (x ^ 14)) + ((-13/22500) * w * (v ^ 4) * (x ^ 20)) + ((-13/46875) * w * (v ^ 5) * (x ^ 22)) + ((-8/3125) * w * (v ^ 5) * (x ^ 18)) + ((-4/75) * w * (v ^ 3) * (x ^ 10)) + ((-2/375) * w * (v ^ 4) * (x ^ 16)) + ((-1/10) * v * w * (x ^ 2)) + ((-1/15) * w * (v ^ 2) * (x ^ 8)) + ((1/10) * w * (v ^ 2) * (x ^ 6)) + ((1/12) * v * w * (x ^ 4)) + ((2/75) * w * (v ^ 3) * (x ^ 12)) + ((2/125) * w * (v ^ 4) * (x ^ 14)) + ((3/50) * w * (v ^ 2) * (x ^ 10)) + ((4/9375) * w * (v ^ 5) * (x ^ 20)) + ((8/46875) * w * (v ^ 6) * (x ^ 22)) + ((11/270) * v * w * (x ^ 8)) + ((22/5625) * w * (v ^ 4) * (x ^ 18)) + ((61/10125) * w * (v ^ 3) * (x ^ 16)) + ((169/240000) * w * (v ^ 2) * (x ^ 18)) + ((169/540000) * w * (v ^ 3) * (x ^ 20)) + ((169/900000) * w * (v ^ 4) * (x ^ 22)) + ((1859/3888000) * v * w * (x ^ 16)) + ((5353/777600) * v * w * (x ^ 12)) + ((6953/648000) * w * (v ^ 2) * (x ^ 14)) + ((28561/2073600000) * w * (v ^ 2) * (x ^ 22)) + ((28561/2488320000) * v * w * (x ^ 20))) := by
  ring
end M15.Semantic504Batch10.G086
#print axioms M15.Semantic504Batch10.G086.checked
-- END G086
-- BEGIN G087
namespace M15.Semantic504Batch10.G087
/-- M15 eq:ew-v-jet: Cross-multiplied radial potential jet through fourth order -/
theorem checked (n x : ℝ) :
    (1 + (-2 * (x ^ 2)) + ((11/3) * (x ^ 4)) + ((1/2) * n * (x ^ 2)) + ((-59/32) * n * (x ^ 4)) + ((5/96) * (n ^ 2) * (x ^ 4))) = ((1 + ((1/2) * (x ^ 2) * (-5 + n)) + ((1/96) * (x ^ 4) * (488 + (-205 * n) + (5 * (n ^ 2))))) * (1 + ((1/2) * (x ^ 2)) + ((-1/6) * (x ^ 4)) + ((11/90) * (x ^ 6)) + ((-59/960) * n * (x ^ 6)) + ((1/24) * n * (x ^ 4)) + ((1/576) * (n ^ 2) * (x ^ 6)))) + x^6*((-1109/360) + ((-671/1080) * (x ^ 4)) + ((-7/144) * (n ^ 2)) + ((79/60) * n) + ((83/72) * (x ^ 2)) + ((-4507/5760) * n * (x ^ 2)) + ((-2699/18432) * (n ^ 2) * (x ^ 4)) + ((-7/2304) * (n ^ 3) * (x ^ 2)) + ((-5/55296) * (n ^ 4) * (x ^ 4)) + ((191/27648) * (n ^ 3) * (x ^ 4)) + ((1529/11520) * (n ^ 2) * (x ^ 2)) + ((19817/34560) * n * (x ^ 4))) := by
  ring
end M15.Semantic504Batch10.G087
#print axioms M15.Semantic504Batch10.G087.checked
-- END G087
-- BEGIN G088
namespace M15.Semantic504Batch10.G088
/-- M15 eq:ew-jg-kmer-jet: Squared meridional curvature polynomial relation through second order -/
theorem checked (n x : ℝ) :
    ((1 + ((1/2) * n * (x ^ 2)) + ((1/96) * n * (x ^ 4) * (-1 + (5 * n)))) ^ 2) = (((1 + ((x + ((1/6) * n * (x ^ 3)) + ((1/480) * n * (x ^ 5) * (-1 + (5 * n)))) ^ 2)) ^ 3) * ((1 + ((1/2) * (x ^ 2) * (-3 + n))) ^ 2)) + x^4*((15/4) + ((-121/48) * n) + ((-15/4) * (x ^ 4)) + ((-9/4) * (x ^ 6)) + ((5/4) * (x ^ 2)) + ((5/48) * (n ^ 2)) + ((-33631997/2654208000) * (n ^ 5) * (x ^ 16)) + ((-4721261/31850496000) * (n ^ 7) * (x ^ 20)) + ((-4266953/55296000) * (n ^ 4) * (x ^ 14)) + ((-1601549/955514880) * (n ^ 7) * (x ^ 16)) + ((-643421/59719680) * (n ^ 6) * (x ^ 14)) + ((-632761/106168320000) * (n ^ 5) * (x ^ 20)) + ((-383761/12230590464000000) * (n ^ 6) * (x ^ 26)) + ((-359353/1911029760) * (n ^ 8) * (x ^ 18)) + ((-355311/1024000) * (n ^ 3) * (x ^ 12)) + ((-337877/307200) * (n ^ 2) * (x ^ 10)) + ((-274441/8847360000) * (n ^ 4) * (x ^ 18)) + ((-250271/159252480) * (n ^ 6) * (x ^ 18)) + ((-148117/3317760) * (n ^ 5) * (x ^ 12)) + ((-128497/169869312000) * (n ^ 6) * (x ^ 22)) + ((-120701/7644119040) * (n ^ 9) * (x ^ 20)) + ((-107629/10192158720) * (n ^ 8) * (x ^ 22)) + ((-94637/1382400) * (n ^ 4) * (x ^ 10)) + ((-66059/1019215872000) * (n ^ 7) * (x ^ 24)) + ((-65563/46080) * (n ^ 2) * (x ^ 4)) + ((-27811/12230590464000000) * (n ^ 7) * (x ^ 28)) + ((-23933/6522981580800) * (n ^ 8) * (x ^ 26)) + ((-22757/23040) * (n ^ 3) * (x ^ 6)) + ((-12209/12230590464) * (n ^ 10) * (x ^ 22)) + ((-7513/27648) * (n ^ 4) * (x ^ 8)) + ((-5341/260919263232) * (n ^ 10) * (x ^ 26)) + ((-4109/32614907904000) * (n ^ 9) * (x ^ 28)) + ((-3611/36864000) * (n ^ 3) * (x ^ 16)) + ((-1877/4608) * (n ^ 3) * (x ^ 4)) + ((-1201/782757789696) * (n ^ 12) * (x ^ 26)) + ((-1141/24461180928) * (n ^ 11) * (x ^ 24)) + ((-1099/221184) * (n ^ 6) * (x ^ 12)) + ((-889/12230590464000000) * (n ^ 8) * (x ^ 30)) + ((-707/1274019840) * (n ^ 9) * (x ^ 24)) + ((-623/1304596316160) * (n ^ 11) * (x ^ 28)) + ((-545/28311552) * (n ^ 8) * (x ^ 16)) + ((-357/160) * n * (x ^ 8)) + ((-301/1415577600000) * (n ^ 5) * (x ^ 24)) + ((-167/442368) * (n ^ 7) * (x ^ 14)) + ((-145/3072) * (n ^ 4) * (x ^ 6)) + ((-133/65229815808000) * (n ^ 10) * (x ^ 30)) + ((-97/2160) * (n ^ 5) * (x ^ 10)) + ((-61/32) * (n ^ 2) * (x ^ 2)) + ((-25/782757789696) * (n ^ 13) * (x ^ 28)) + ((-17/28311552) * (n ^ 9) * (x ^ 18)) + ((-11/320) * n * (x ^ 6)) + ((-7/1304596316160) * (n ^ 12) * (x ^ 30)) + ((-3/1024) * (n ^ 5) * (x ^ 8)) + ((-3/20480) * (n ^ 2) * (x ^ 14)) + ((-1/12288) * (n ^ 6) * (x ^ 10)) + ((-1/113246208) * (n ^ 10) * (x ^ 20)) + ((-1/1572864000) * (n ^ 4) * (x ^ 22)) + ((-1/3131031158784) * (n ^ 14) * (x ^ 30)) + ((-1/5435817984000000) * (n ^ 6) * (x ^ 30)) + ((1/2457600) * (n ^ 3) * (x ^ 18)) + ((1/434865438720) * (n ^ 13) * (x ^ 30)) + ((1/1887436800000) * (n ^ 5) * (x ^ 26)) + ((5/96) * (n ^ 3) * (x ^ 2)) + ((9/320) * n * (x ^ 10)) + ((23/4076863488000000) * (n ^ 7) * (x ^ 30)) + ((25/9216) * (n ^ 4) * (x ^ 4)) + ((91/19568944742400) * (n ^ 11) * (x ^ 30)) + ((201/80) * n * (x ^ 2)) + ((287/1304596316160) * (n ^ 12) * (x ^ 28)) + ((361/4076863488000000) * (n ^ 6) * (x ^ 28)) + ((413/815372697600000) * (n ^ 9) * (x ^ 30)) + ((499/80) * n * (x ^ 4)) + ((1201/51200) * (n ^ 2) * (x ^ 12)) + ((2401/8153726976) * (n ^ 10) * (x ^ 24)) + ((3857/163074539520000) * (n ^ 8) * (x ^ 28)) + ((4817/23592960000) * (n ^ 4) * (x ^ 20)) + ((6601/652298158080) * (n ^ 11) * (x ^ 26)) + ((6937/19568944742400) * (n ^ 10) * (x ^ 28)) + ((8185/1358954496) * (n ^ 9) * (x ^ 22)) + ((32647/3456000) * (n ^ 3) * (x ^ 14)) + ((33703/38400) * (n ^ 3) * (x ^ 10)) + ((63133/4892236185600) * (n ^ 9) * (x ^ 26)) + ((72453/25600) * (n ^ 2) * (x ^ 6)) + ((89467/305764761600) * (n ^ 8) * (x ^ 24)) + ((113957/76800) * (n ^ 2) * (x ^ 8)) + ((160657/25480396800000) * (n ^ 6) * (x ^ 24)) + ((201001/4246732800000) * (n ^ 5) * (x ^ 22)) + ((207641/407686348800000) * (n ^ 7) * (x ^ 26)) + ((285101/691200) * (n ^ 3) * (x ^ 8)) + ((696761/152882380800) * (n ^ 7) * (x ^ 22)) + ((1536827/5529600) * (n ^ 4) * (x ^ 12)) + ((1953409/33177600) * (n ^ 5) * (x ^ 14)) + ((2319781/25480396800) * (n ^ 8) * (x ^ 20)) + ((3314377/3185049600) * (n ^ 7) * (x ^ 18)) + ((5755937/637009920) * (n ^ 6) * (x ^ 16)) + ((21802277/53084160000) * (n ^ 5) * (x ^ 18)) + ((42041759/17694720000) * (n ^ 4) * (x ^ 16)) + ((97131283/1911029760000) * (n ^ 6) * (x ^ 20))) := by
  ring
end M15.Semantic504Batch10.G088
#print axioms M15.Semantic504Batch10.G088.checked
-- END G088
-- BEGIN G089
namespace M15.Semantic504Batch10.G089
/-- M15 eq:ew-N-jet: Cross-multiplied NEC combination through second order -/
theorem checked (n x : ℝ) :
    (1 + ((x + ((1/6) * n * (x ^ 3)) + ((1/480) * n * (x ^ 5) * (-1 + (5 * n)))) ^ 2) + (-1 * (1 + ((1/2) * n * (x ^ 2)) + ((1/96) * n * (x ^ 4) * (-1 + (5 * n)))) * (1 + ((1/2) * (x ^ 2)) + ((1/24) * n * (x ^ 4)) + ((1/2880) * n * (x ^ 6) * (-1 + (5 * n)))))) = ((1/2) * (x ^ 2) * ((1 + ((1/2) * (x ^ 2)) + ((1/24) * n * (x ^ 4)) + ((1/2880) * n * (x ^ 6) * (-1 + (5 * n)))) ^ 2) * (1 + ((x + ((1/6) * n * (x ^ 3)) + ((1/480) * n * (x ^ 5) * (-1 + (5 * n)))) ^ 2)) * (1 + (-1 * n))) + x^4*(-1 + ((-5/8) * (x ^ 2)) + ((-5/96) * (n ^ 2)) + ((-1/8) * (x ^ 4)) + ((101/96) * n) + ((-12523/5529600) * (n ^ 3) * (x ^ 10)) + ((-6821/460800) * (n ^ 2) * (x ^ 8)) + ((-3853/16588800) * (n ^ 4) * (x ^ 12)) + ((-3203/199065600) * (n ^ 5) * (x ^ 14)) + ((-577/1990656000) * (n ^ 3) * (x ^ 14)) + ((-377/11943936000) * (n ^ 4) * (x ^ 16)) + ((-293/2880) * n * (x ^ 4)) + ((-71/95551488) * (n ^ 6) * (x ^ 16)) + ((-23/384) * n * (x ^ 6)) + ((-17/382205952000) * (n ^ 6) * (x ^ 20)) + ((-11/8294400) * (n ^ 2) * (x ^ 12)) + ((-1/47775744) * (n ^ 7) * (x ^ 18)) + ((-1/597196800) * (n ^ 5) * (x ^ 18)) + ((-1/3397386240) * (n ^ 8) * (x ^ 20)) + ((-1/3822059520000) * (n ^ 4) * (x ^ 20)) + ((1/1440) * n * (x ^ 8)) + ((1/18432) * (n ^ 5) * (x ^ 8)) + ((1/5308416) * (n ^ 7) * (x ^ 14)) + ((1/106168320) * (n ^ 6) * (x ^ 18)) + ((1/995328000) * (n ^ 3) * (x ^ 16)) + ((1/6115295232) * (n ^ 9) * (x ^ 20)) + ((1/9555148800) * (n ^ 4) * (x ^ 18)) + ((5/24) * (n ^ 2) * (x ^ 2)) + ((5/382205952) * (n ^ 8) * (x ^ 18)) + ((7/24576) * (n ^ 5) * (x ^ 10)) + ((7/663552) * (n ^ 6) * (x ^ 12)) + ((7/1274019840000) * (n ^ 5) * (x ^ 20)) + ((13/76441190400) * (n ^ 7) * (x ^ 20)) + ((49/95551488) * (n ^ 7) * (x ^ 16)) + ((61/2304) * (n ^ 3) * (x ^ 4)) + ((97/55296) * (n ^ 4) * (x ^ 6)) + ((139/3317760) * (n ^ 3) * (x ^ 12)) + ((239/19906560) * (n ^ 6) * (x ^ 14)) + ((301/720) * n * (x ^ 2)) + ((601/3317760) * (n ^ 5) * (x ^ 12)) + ((623/2388787200) * (n ^ 5) * (x ^ 16)) + ((1153/663552) * (n ^ 4) * (x ^ 10)) + ((1199/276480) * (n ^ 4) * (x ^ 8)) + ((2083/497664000) * (n ^ 4) * (x ^ 14)) + ((2311/11520) * (n ^ 2) * (x ^ 4)) + ((4019/16588800) * (n ^ 2) * (x ^ 10)) + ((5471/138240) * (n ^ 3) * (x ^ 6)) + ((13433/1382400) * (n ^ 3) * (x ^ 8)) + ((25681/1382400) * (n ^ 2) * (x ^ 6))) := by
  ring
end M15.Semantic504Batch10.G089
#print axioms M15.Semantic504Batch10.G089.checked
-- END G089
-- BEGIN G090
namespace M15.Semantic504Batch10.G090
/-- M15 eq:ew-kretschmann-jet: Cross-multiplied Kretschmann scalar through quartic order -/
theorem checked (n x : ℝ) :
    ((4 * ((1 + (-1 * ((x + ((-2/3) * (x ^ 3)) + ((11/15) * (x ^ 5)) + ((-59/160) * n * (x ^ 5)) + ((1/6) * n * (x ^ 3)) + ((1/96) * (n ^ 2) * (x ^ 5))) ^ 2))) ^ 2)) + (8 * ((1 + (-2 * (x ^ 2)) + ((11/3) * (x ^ 4)) + ((1/2) * n * (x ^ 2)) + ((-59/32) * n * (x ^ 4)) + ((5/96) * (n ^ 2) * (x ^ 4))) ^ 2) * ((1 + ((1/2) * (x ^ 2)) + ((-1/6) * (x ^ 4)) + ((11/90) * (x ^ 6)) + ((-59/960) * n * (x ^ 6)) + ((1/24) * n * (x ^ 4)) + ((1/576) * (n ^ 2) * (x ^ 6))) ^ 2))) = (((1 + ((1/2) * (x ^ 2)) + ((-1/6) * (x ^ 4)) + ((11/90) * (x ^ 6)) + ((-59/960) * n * (x ^ 6)) + ((1/24) * n * (x ^ 4)) + ((1/576) * (n ^ 2) * (x ^ 6))) ^ 4) * (12 + ((x ^ 2) * (-56 + (8 * n))) + ((1/6) * (x ^ 4) * (1048 + (-345 * n) + (17 * (n ^ 2)))))) + x^6*((-5278/15) + ((-6252191/5467500) * (x ^ 18)) + ((-1917971/49207500) * (x ^ 22)) + ((-1211161/60750) * (x ^ 12)) + ((-51169/202500) * (x ^ 14)) + ((-25223/180) * (x ^ 2)) + ((-843/20) * (x ^ 6)) + ((-733/36) * (n ^ 2)) + ((-224/3) * (x ^ 8)) + ((5/12) * (n ^ 3)) + ((15013/90) * n) + ((151367/1350) * (x ^ 4)) + ((570658/273375) * (x ^ 16)) + ((1846097/8201250) * (x ^ 20)) + ((6054811/121500) * (x ^ 10)) + ((-132498007831/10319560704000) * (n ^ 4) * (x ^ 22)) + ((-78069863957/412782428160000) * (n ^ 6) * (x ^ 22)) + ((-23849507941/134369280000) * (n ^ 3) * (x ^ 20)) + ((-17245949437/2866544640000) * (n ^ 5) * (x ^ 20)) + ((-9747589489/4976640000) * (n ^ 3) * (x ^ 14)) + ((-7558840321/70778880000) * (n ^ 4) * (x ^ 18)) + ((-2142197531/1399680000) * (n ^ 2) * (x ^ 18)) + ((-1160826593/2985984000) * (n ^ 3) * (x ^ 16)) + ((-442346597/5038848000) * (n ^ 2) * (x ^ 22)) + ((-312629783/41472000) * (n ^ 3) * (x ^ 10)) + ((-267348679/331776000) * (n ^ 4) * (x ^ 12)) + ((-129507173/3981312000) * (n ^ 5) * (x ^ 14)) + ((-61775219/131220000) * n * (x ^ 20)) + ((-42331793/14580000) * n * (x ^ 14)) + ((-28305961/1296000) * (n ^ 2) * (x ^ 12)) + ((-18800783/11943936000) * (n ^ 5) * (x ^ 16)) + ((-14221313/1036800) * (n ^ 2) * (x ^ 8)) + ((-12473599/22932357120) * (n ^ 6) * (x ^ 18)) + ((-6405991/207360) * (n ^ 2) * (x ^ 6)) + ((-4388179/1458000) * n * (x ^ 16)) + ((-2954651/171992678400) * (n ^ 7) * (x ^ 20)) + ((-2281369/8255648563200) * (n ^ 8) * (x ^ 22)) + ((-1397897/10800) * n * (x ^ 4)) + ((-281503/4000) * n * (x ^ 10)) + ((-253669/7166361600) * (n ^ 6) * (x ^ 16)) + ((-155593/8294400) * (n ^ 3) * (x ^ 8)) + ((-39119/39813120) * (n ^ 6) * (x ^ 12)) + ((-15881/829440) * (n ^ 5) * (x ^ 10)) + ((-9731/477757440) * (n ^ 7) * (x ^ 14)) + ((-2479/864) * (n ^ 3) * (x ^ 4)) + ((-2051/331776) * (n ^ 5) * (x ^ 8)) + ((-1181/4608) * (n ^ 4) * (x ^ 6)) + ((-1153/9172942848) * (n ^ 8) * (x ^ 18)) + ((-271/192) * (n ^ 3) * (x ^ 2)) + ((-35/13759414272) * (n ^ 9) * (x ^ 20)) + ((-17/286654464) * (n ^ 8) * (x ^ 16)) + ((-17/660451885056) * (n ^ 10) * (x ^ 22)) + ((5/1536) * (n ^ 5) * (x ^ 6)) + ((23/360) * n * (x ^ 2)) + ((25/1152) * (n ^ 4) * (x ^ 2)) + ((25/331776) * (n ^ 6) * (x ^ 8)) + ((43/382205952) * (n ^ 8) * (x ^ 14)) + ((59/7962624) * (n ^ 7) * (x ^ 12)) + ((79/1728) * (n ^ 4) * (x ^ 4)) + ((191/53084160) * (n ^ 7) * (x ^ 16)) + ((365/1990656) * (n ^ 6) * (x ^ 10)) + ((1529/366917713920) * (n ^ 9) * (x ^ 22)) + ((22927/68797071360) * (n ^ 8) * (x ^ 20)) + ((35191/1920) * (n ^ 2) * (x ^ 2)) + ((66917/552960) * (n ^ 4) * (x ^ 8)) + ((153637/11466178560) * (n ^ 7) * (x ^ 18)) + ((438847/6480) * n * (x ^ 6)) + ((1116701/207360) * (n ^ 3) * (x ^ 6)) + ((1373413/21600) * n * (x ^ 8)) + ((1733819/43200) * (n ^ 2) * (x ^ 4)) + ((1942027/1592524800) * (n ^ 6) * (x ^ 14)) + ((1995169/21870000) * n * (x ^ 22)) + ((2888561/66355200) * (n ^ 5) * (x ^ 12)) + ((8427839/243000) * n * (x ^ 12)) + ((10270111/16588800) * (n ^ 4) * (x ^ 10)) + ((13727279/2211840) * (n ^ 3) * (x ^ 12)) + ((26263193/65610000) * (n ^ 2) * (x ^ 20)) + ((44198593/4586471424000) * (n ^ 7) * (x ^ 22)) + ((83665481/1990656000) * (n ^ 4) * (x ^ 16)) + ((89918497/55987200) * (n ^ 2) * (x ^ 16)) + ((92074367/43740000) * n * (x ^ 18)) + ((203344867/19110297600) * (n ^ 5) * (x ^ 18)) + ((244475789/6912000) * (n ^ 2) * (x ^ 10)) + ((380158387/859963392000) * (n ^ 6) * (x ^ 20)) + ((399797299/8957952000) * (n ^ 3) * (x ^ 22)) + ((1902535699/466560000) * (n ^ 2) * (x ^ 14)) + ((4158547283/7464960000) * (n ^ 3) * (x ^ 18)) + ((31644042521/79626240000) * (n ^ 4) * (x ^ 14)) + ((32008299899/15288238080000) * (n ^ 5) * (x ^ 22)) + ((125692644277/2866544640000) * (n ^ 4) * (x ^ 20))) := by
  ring
end M15.Semantic504Batch10.G090
#print axioms M15.Semantic504Batch10.G090.checked
-- END G090
-- BEGIN G091
namespace M15.Semantic504Batch10.G091
/-- M15 eq:ew-hjet: Binomial coefficients of hyperbolic profile through sixth order -/
theorem checked (n x : ℝ) :
    (1 + ((1/2) * (x ^ 2) * (1 + ((x ^ 4) * (((1/960) * n) + ((1/576) * n * (-1 + (2 * n))))) + ((1/12) * n * (x ^ 2))))) = (1 + ((1/2) * (x ^ 2)) + ((1/24) * n * (x ^ 4)) + ((1/2880) * n * (x ^ 6) * (-1 + (5 * n)))) + x^8*0 := by
  ring
end M15.Semantic504Batch10.G091
#print axioms M15.Semantic504Batch10.G091.checked
-- END G091
-- BEGIN G093
namespace M15.Semantic504Batch10.G093
/-- M15 eq:ew-real-qsecond: Strict second log-derivative inequality under strict sinh comparison -/
theorem checked (u : ℝ) (hu : 0<u) (h : u/2<Real.sinh (u/2)) :
    0<1/u^2-1/(4*Real.sinh (u/2)^2) := by
  have hp : 0<Real.sinh (u/2) := by linarith
  have hu2 : 0<u^2 := by positivity
  have hs2 : 0<4*Real.sinh (u/2)^2 := by positivity
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ hs2 hu2).2
  nlinarith [mul_pos (sub_pos.mpr h) (show 0<Real.sinh (u/2)+u/2 by positivity)]
end M15.Semantic504Batch10.G093
#print axioms M15.Semantic504Batch10.G093.checked
-- END G093
-- BEGIN G094
namespace M15.Semantic504Batch10.G094
/-- M15 eq:ew-real-qprime: Strict first log-derivative inequality under sinh/cosh comparison -/
theorem checked (u : ℝ) (hu : 0<u) (h : Real.sinh (u/2)<u/2*Real.cosh (u/2)) :
    0<Real.cosh (u/2)/(2*Real.sinh (u/2))-1/u := by
  have hs : 0<Real.sinh (u/2) := Real.sinh_pos_iff.mpr (by positivity)
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ hu (show 0<2*Real.sinh (u/2) by positivity)).2
  nlinarith
end M15.Semantic504Batch10.G094
#print axioms M15.Semantic504Batch10.G094.checked
-- END G094
-- BEGIN G096
namespace M15.Semantic504Batch10.G096
/-- M15 eq:ew-v0: Throat potential from curvature and radius values -/
theorem checked (a : ℝ) (ha : a≠0) :
    (1/a)/a=1/a^2 := by
  field_simp [ha] <;> ring
end M15.Semantic504Batch10.G096
#print axioms M15.Semantic504Batch10.G096.checked
-- END G096
-- BEGIN G097
namespace M15.Semantic504Batch10.G097
/-- M15 eq:ew-jg-normal: Normal radius under scaled Lorentz quadratic form -/
theorem checked (a h u : ℝ) (ha : 0≤a) (hh : u^2≤h^2) :
    Real.sqrt ((a*h)^2-(a*u)^2)=a*Real.sqrt (h^2-u^2) := by
  rw [show (a*h)^2-(a*u)^2=a^2*(h^2-u^2) by ring,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
end M15.Semantic504Batch10.G097
#print axioms M15.Semantic504Batch10.G097.checked
-- END G097
-- BEGIN G098
namespace M15.Semantic504Batch10.G098
/-- M15 eq:ew-jg-rho-index: Index recovery from fourth Taylor coefficient -/
theorem checked (a n : ℝ) (ha : a≠0) :
    a^3*(24*((n+3)/(24*a^3)))-3=n := by
  field_simp [ha] <;> ring
end M15.Semantic504Batch10.G098
#print axioms M15.Semantic504Batch10.G098.checked
-- END G098
-- BEGIN G099
namespace M15.Semantic504Batch10.G099
/-- M15 eq:ew-jg-vol-index: Index recovery from fifth volume derivative -/
theorem checked (a n : ℝ) (ha : a≠0) :
    1+a^2/(16*Real.pi)*(120*(2*Real.pi*(n-1)/(15*a^2)))=n := by
  field_simp [ha,Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch10.G099
#print axioms M15.Semantic504Batch10.G099.checked
-- END G099
-- BEGIN G100
namespace M15.Semantic504Batch10.G100
/-- M15 eq:ew-jg-aperture-critical: Actual aperture derivative and stationary condition -/
theorem checked (h : ℝ → ℝ) (u d : ℝ) (hh : h u≠0) (hd : HasDerivAt h d u) :
    HasDerivAt (fun x => x/h x) ((h u-u*d)/(h u)^2) u ∧ ((h u-u*d)/(h u)^2=0 ↔ u*d=h u) := by
  constructor
  · convert (hasDerivAt_id u).div hd hh using 1 <;> simp [id]
  · rw [div_eq_zero_iff]; simp [hh]; constructor <;> intro hx <;> linarith
end M15.Semantic504Batch10.G100
#print axioms M15.Semantic504Batch10.G100.checked
-- END G100
-- BEGIN G101
namespace M15.Semantic504Batch10.G101
/-- M15 eq:ew-jg-critical-exact: Exact aperture critical equation after profile logarithmic differentiation -/
theorem checked (u A L n p : ℝ) (hp : u*p=2*A*(1+n*L)) :
    u*p=1+A ↔ A*(1+2*n*L)=1 := by
  rw [hp]; constructor <;> intro h <;> nlinarith
end M15.Semantic504Batch10.G101
#print axioms M15.Semantic504Batch10.G101.checked
-- END G101
-- BEGIN G103
namespace M15.Semantic504Batch10.G103
/-- M15 eq:ew-jg-kennedy-poly4: Exact vanishing of stated polynomial at explicit reciprocal packing radical -/
theorem checked  :
    (-3 + ((1 + (Real.sqrt 2)) ^ 2) + (-2 * (Real.sqrt 2))) = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  nlinarith
end M15.Semantic504Batch10.G103
#print axioms M15.Semantic504Batch10.G103.checked
-- END G103
-- BEGIN G104
namespace M15.Semantic504Batch10.G104
/-- M15 eq:ew-jg-kennedy-poly7: Exact vanishing of stated polynomial at explicit reciprocal packing radical -/
theorem checked  :
    ((-13/2) + (((3/2) + ((1/2) * (Real.sqrt 17))) ^ 2) + ((-3/2) * (Real.sqrt 17))) = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤17 by norm_num)
  nlinarith
end M15.Semantic504Batch10.G104
#print axioms M15.Semantic504Batch10.G104.checked
-- END G104
-- BEGIN G105
namespace M15.Semantic504Batch10.G105
/-- M15 eq:ew-jg-kennedy-poly8: Exact vanishing of stated polynomial at explicit reciprocal packing radical -/
theorem checked  :
    (-21 + ((3 + (2 * (Real.sqrt 3))) ^ 2) + (-12 * (Real.sqrt 3))) = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  nlinarith
end M15.Semantic504Batch10.G105
#print axioms M15.Semantic504Batch10.G105.checked
-- END G105
-- BEGIN G106
namespace M15.Semantic504Batch10.G106
/-- M15 eq:ew-jg-kennedy-poly9: Exact vanishing of stated polynomial at explicit reciprocal packing radical -/
theorem checked  :
    (-49 + ((5 + (2 * (Real.sqrt 6))) ^ 2) + (-20 * (Real.sqrt 6))) = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤6 by norm_num)
  nlinarith
end M15.Semantic504Batch10.G106
#print axioms M15.Semantic504Batch10.G106.checked
-- END G106
-- BEGIN G111
namespace M15.Semantic504Batch10.G111
/-- M15 eq:aj-blue: Agnesi shift along hyperbolic coordinate -/
theorem checked (h u j : ℝ) (hh : 0<h) (hu : u^2<h^2) (hj : j^2=h^2-u^2) :
    1/(1+((h+u)/j)^2)-1/2 = -u/(2*h) := by
  have hn : j≠0 := by intro hz; simp [hz] at hj; linarith
  have hsum : 1+((h+u)/j)^2≠0 := by positivity
  field_simp [hn,hh.ne',hsum] <;> nlinarith [congrArg (fun z : ℝ => u*z) hj,congrArg (fun z : ℝ => h*z) hj]
end M15.Semantic504Batch10.G111
#print axioms M15.Semantic504Batch10.G111.checked
-- END G111
-- BEGIN G112
namespace M15.Semantic504Batch10.G112
/-- M15 eq:aj-small: Exact rational strict bound in small-index aperture argument -/
theorem checked  :
    1+(1:ℝ)/2*(24/23)^6<5/3 := by
  norm_num
end M15.Semantic504Batch10.G112
#print axioms M15.Semantic504Batch10.G112.checked
-- END G112
-- BEGIN G113
namespace M15.Semantic504Batch10.G113
/-- M15 eq:aj-eight: Monotonicity of hyperbolic powers for n≥4 -/
theorem checked (W : ℝ) (n : ℕ) (hW : 1≤W) (hn : 4≤n) :
    W^8≤W^(2*n) := by
  exact pow_le_pow_right₀ hW (by omega)
end M15.Semantic504Batch10.G113
#print axioms M15.Semantic504Batch10.G113.checked
-- END G113
-- BEGIN G114
namespace M15.Semantic504Batch10.G114
/-- M15 eq:aj-quartic: Positive quartic factor lower bound from profile estimate -/
theorem checked (u h : ℝ) (hh : 1+u^2/2+u^4/6<h) :
    0<6*h-10*u := by
  have hp : 0≤(u-1)^2*(u^2+2*u+6) := by apply mul_nonneg (sq_nonneg _); nlinarith [sq_nonneg (u+1)]
  nlinarith
end M15.Semantic504Batch10.G114
#print axioms M15.Semantic504Batch10.G114.checked
-- END G114
-- BEGIN G115
namespace M15.Semantic504Batch10.G115
/-- M15 eq:xi-pot: Recovery of radius square from Maxwell potential and scalar potential difference -/
theorem checked (R V : ℝ) (hR : R≠0) :
    2/(2/R^2)=R^2 ∧ 2/((V+2/R^2)-V)=R^2 := by
  constructor <;> field_simp [hR] <;> ring
end M15.Semantic504Batch10.G115
#print axioms M15.Semantic504Batch10.G115.checked
-- END G115
-- BEGIN G116
namespace M15.Semantic504Batch10.G116
/-- M15 eq:xi-order: Fourth derivative invariant from squared radius jet -/
theorem checked (a n : ℝ) (ha : a≠0) :
    a^2*(24*(n-1)/(12*a^2))=2*n-2 := by
  field_simp [ha] <;> ring
end M15.Semantic504Batch10.G116
#print axioms M15.Semantic504Batch10.G116.checked
-- END G116
-- BEGIN G117
namespace M15.Semantic504Batch10.G117
/-- M15 eq:xi-ratio: Exact ratio of first two round-sphere eigenvalues -/
theorem checked (D R : ℝ) (hD : 2<D) (hR : R≠0) :
    (2*(D-1)/R^2)/((D-2)/R^2)=2*(D-1)/(D-2) := by
  have h : D-2≠0 := by linarith
  field_simp [h,hR] <;> ring
end M15.Semantic504Batch10.G117
#print axioms M15.Semantic504Batch10.G117.checked
-- END G117
-- BEGIN G118
namespace M15.Semantic504Batch10.G118
/-- M15 eq:xi-ratio-part2: Sixth-power scale conversion from spectral ratio -/
theorem checked (b c l1 l2 : ℝ) (h1 : l1≠0) (h2 : l2≠0) (h : c^2=l2/l1) :
    b/c^6=(l1/l2)^3*b := by
  rw [show c^6=(c^2)^3 by ring,h,div_pow]; field_simp [h1,h2] <;> ring
end M15.Semantic504Batch10.G118
#print axioms M15.Semantic504Batch10.G118.checked
-- END G118
-- BEGIN G119
namespace M15.Semantic504Batch10.G119
/-- M15 eq:xi-scalar-part2: Second derivative coefficient of scalar power potential -/
theorem checked (n D p : ℝ) (h : p=(D-2)/2) :
    p*(n-5)+2*p*(p-1)=p*(n+D-9) := by
  rw [h]; ring
end M15.Semantic504Batch10.G119
#print axioms M15.Semantic504Batch10.G119.checked
-- END G119
-- BEGIN G120
namespace M15.Semantic504Batch10.G120
/-- M15 eq:ew-kretschmann-pbound: Lower derivative-square bound from positive profile factors -/
theorem checked (u E b : ℝ) (hu : 0≤u) (hE : 1≤E) (hb : 0≤b) :
    u^2 ≤ (u*E*(1+b))^2 := by
  have h1 : 0≤u*E := by positivity
  have h2 : u≤u*E := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hE)]
  have h3 : u*E≤u*E*(1+b) := by nlinarith [mul_nonneg h1 hb]
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans h2 h3)) (show 0≤u*E*(1+b)+u by positivity)]
end M15.Semantic504Batch10.G120
#print axioms M15.Semantic504Batch10.G120.checked
-- END G120
-- BEGIN G121
namespace M15.Semantic504Batch10.G121
/-- M15 eq:ew-p-order: Strict positivity of order derivative expression under log-concavity -/
theorem checked (D n u g gp gpp : ℝ) (hD : 0<D) (hn : 0≤n) (hu : 0<u) (hg : 0<g) (hgp : 0≤gp) (h : g*gpp<gp^2) :
    0<2/D*(2*gp/u+2*g/u^2+2*n*(gp^2-g*gpp)) := by
  have h1 : 0≤2*gp/u := by positivity
  have h2 : 0<2*g/u^2 := by positivity
  have h3 : 0≤2*n*(gp^2-g*gpp) := mul_nonneg (by positivity) (sub_nonneg.mpr h.le)
  exact mul_pos (by positivity) (by linarith)
end M15.Semantic504Batch10.G121
#print axioms M15.Semantic504Batch10.G121.checked
-- END G121
-- BEGIN G122
namespace M15.Semantic504Batch10.G122
/-- M15 eq:uniform-arcsine-W1: Strict positivity of explicit W1 expression -/
theorem checked  :
    0<2/Real.pi-1/2 := by
  have hp:=Real.pi_lt_four
  have hpp:=Real.pi_pos
  apply sub_pos.mpr; exact (lt_div_iff₀ hpp).2 (by linarith)
end M15.Semantic504Batch10.G122
#print axioms M15.Semantic504Batch10.G122.checked
-- END G122
-- BEGIN G123
namespace M15.Semantic504Batch10.G123
/-- M15 eq:transport-eulerian-B: Exact normalization of Eulerian sinc in transport identity -/
theorem checked  :
    8/Real.pi^2=2*(Real.sin (Real.pi/2)/(Real.pi/2))^2 := by
  rw [Real.sin_pi_div_two]; field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch10.G123
#print axioms M15.Semantic504Batch10.G123.checked
-- END G123
-- BEGIN G124
namespace M15.Semantic504Batch10.G124
/-- M15 eq:transport-W2-L2: W2 expression using principal Dirichlet normalization -/
theorem checked (L : ℝ) (h : L=Real.pi^2/8) :
    5/6-1/L=5/6-8/Real.pi^2 := by
  rw [h]; field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch10.G124
#print axioms M15.Semantic504Batch10.G124.checked
-- END G124
-- BEGIN G125
namespace M15.Semantic504Batch10.G125
/-- M15 eq:transport-zeta-principal: Principal-character zeta subtraction normalization -/
theorem checked (z L : ℝ) (hL : L=Real.pi^2/8) :
    5/6*(124/125*z)-1/L=62/75*z-8/Real.pi^2 := by
  rw [hL]; field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch10.G125
#print axioms M15.Semantic504Batch10.G125.checked
-- END G125
-- BEGIN G129
namespace M15.Semantic504Batch10.G129
/-- M15 eq:arcsine-kahler-density: Positivity of stated Kähler density away from branch points -/
theorem checked (z : ℂ) (h : z^2≠1) :
    0 < 1/‖1-z^2‖ := by
  have hn : (1:ℂ)-z^2≠0 := sub_ne_zero.mpr (Ne.symm h)
  exact div_pos one_pos (norm_pos_iff.mpr hn)
end M15.Semantic504Batch10.G129
#print axioms M15.Semantic504Batch10.G129.checked
-- END G129
-- BEGIN G131
namespace M15.Semantic504Batch10.G131
/-- M15 eq:cat-special-product: Exact positive square root of the special Catalan product -/
theorem checked  :
    (2/Real.sqrt 5)*(10/Real.sqrt 32)=Real.sqrt (5/2) := by
  have h5:=Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have h32:=Real.sq_sqrt (show (0:ℝ)≤32 by norm_num)
  have h52:=Real.sq_sqrt (show (0:ℝ)≤5/2 by norm_num)
  have hpos : 0≤(2/Real.sqrt 5)*(10/Real.sqrt 32) := by positivity
  have hsq : ((2/Real.sqrt 5)*(10/Real.sqrt 32))^2=5/2 := by rw [mul_pow,div_pow,div_pow,h5,h32]; norm_num
  nlinarith [Real.sqrt_nonneg (5/2:ℝ)]
end M15.Semantic504Batch10.G131
#print axioms M15.Semantic504Batch10.G131.checked
-- END G131
-- BEGIN G132
namespace M15.Semantic504Batch10.G132
/-- M15 eq:solid-angle-cm: Alternating coefficient normalization -/
theorem checked (m : ℕ) :
    (-(((-2:ℝ)^m)))/(m:ℝ)=(-1:ℝ)^(m+1)*2^m/(m:ℝ) := by
  rw [pow_succ,show (-2:ℝ)=(-1)*2 by norm_num,mul_pow]; ring
end M15.Semantic504Batch10.G132
#print axioms M15.Semantic504Batch10.G132.checked
-- END G132
-- BEGIN G136
namespace M15.Semantic504Batch10.G136
/-- M15 eq:ridge-area-normalisation: Area scaling identity under asserted original area -/
theorem checked (A I : ℝ) (hA : 0<A) (hI : I=A) :
    (Real.sqrt (Real.pi/A))^2*I=Real.pi := by
  rw [Real.sq_sqrt (by positivity),hI]; field_simp [hA.ne']
end M15.Semantic504Batch10.G136
#print axioms M15.Semantic504Batch10.G136.checked
-- END G136
-- BEGIN G137
namespace M15.Semantic504Batch10.G137
/-- M15 eq:ridge-guide-scale: Exact derivative of ridge scale -/
theorem checked (x : ℝ) :
    HasDerivAt (fun y => Real.sqrt (1+y^2)) (x/Real.sqrt (1+x^2)) x := by
  have h : 1+x^2≠0 := by positivity
  convert ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)).sqrt h using 1 <;> simp [id] <;> ring
end M15.Semantic504Batch10.G137
#print axioms M15.Semantic504Batch10.G137.checked
-- END G137
-- BEGIN G138
namespace M15.Semantic504Batch10.G138
/-- M15 eq:ridge-coefficient-D-new: Tracelessness of selectivity deviation matrix -/
theorem checked (a b c d : ℝ) :
    Matrix.trace ((!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ) - (Matrix.trace (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ)/2) • 1)=0 := by
  simp [Matrix.trace,Fin.sum_univ_two,Matrix.one_apply]; ring
end M15.Semantic504Batch10.G138
#print axioms M15.Semantic504Batch10.G138.checked
-- END G138
-- BEGIN G139
namespace M15.Semantic504Batch10.G139
/-- M15 eq:ridge-coefficient-bloch-new: Trace pairing of real two-component Pauli matrices -/
theorem checked (b1 b2 b3 d1 d2 d3 : ℝ) :
    Matrix.trace ((!![b3,b1;b1,-b3] : Matrix (Fin 2) (Fin 2) ℝ)*!![d3,d1;d1,-d3]) = 2*(b1*d1+b3*d3) := by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]; ring
end M15.Semantic504Batch10.G139
#print axioms M15.Semantic504Batch10.G139.checked
-- END G139
-- BEGIN G140
namespace M15.Semantic504Batch10.G140
/-- M15 eq:ridge-coefficient-difference-new: First variation of difference of eigenvalues -/
theorem checked (p q dp dq t : ℝ) :
    (p+t*dp)-(q+t*dq)-(p-q)=t*(dp-dq) := by
  ring
end M15.Semantic504Batch10.G140
#print axioms M15.Semantic504Batch10.G140.checked
-- END G140
-- BEGIN G142
namespace M15.Semantic504Batch10.G142
/-- M15 eq:grav-pf: Coefficient recurrence of Picard–Fuchs differential equation -/
theorem checked (j c d : ℝ) (h : (j+1)^2*d=(j+1/6)*(j+5/6)*c) :
    (j+1)^2*d-j*(j-1)*c-2*j*c-5/36*c=0 := by
  linear_combination h
end M15.Semantic504Batch10.G142
#print axioms M15.Semantic504Batch10.G142.checked
-- END G142
-- BEGIN G143
namespace M15.Semantic504Batch10.G143
/-- M15 eq:grav-legendre-j: Exact symmetry of Legendre j-invariant under λ↦1−λ -/
theorem checked (l : ℝ) :
    256*(1-(1-l)+(1-l)^2)^3/((1-l)^2*(1-(1-l))^2)=256*(1-l+l^2)^3/(l^2*(1-l)^2) := by
  congr 1 <;> ring
end M15.Semantic504Batch10.G143
#print axioms M15.Semantic504Batch10.G143.checked
-- END G143
-- BEGIN G144
namespace M15.Semantic504Batch10.G144
/-- M15 eq:grav-marked-q: Exact marked critical point solves derivative quadratic -/
theorem checked (l : ℝ) :
    let q := (1+l+Real.sqrt (1-l+l^2))/3; 3*q^2-2*(1+l)*q+l=0 := by
  dsimp
  have h := Real.sq_sqrt (show 0≤1-l+l^2 by nlinarith [sq_nonneg (l-1/2)])
  nlinarith
end M15.Semantic504Batch10.G144
#print axioms M15.Semantic504Batch10.G144.checked
-- END G144
-- BEGIN G145
namespace M15.Semantic504Batch10.G145
/-- M15 eq:grav-static-scalar: Both scalar branches satisfy squared constraint -/
theorem checked (L : ℝ) (hL : L≠0) :
    (Real.sqrt 3/L)^2=3/L^2 ∧ (-Real.sqrt 3/L)^2=3/L^2 := by
  constructor <;> rw [div_pow] <;> simp [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
end M15.Semantic504Batch10.G145
#print axioms M15.Semantic504Batch10.G145.checked
-- END G145
-- BEGIN G146
namespace M15.Semantic504Batch10.G146
/-- M15 eq:grav-antipodal-Gpm: Even/odd projection identities for scalar generating function -/
theorem checked (G E O : ℝ → ℝ) (u : ℝ) (h1 : E u + O u = G u) (h2 : E u - O u = G (-u)) :
    E u=(G u+G (-u))/2 ∧ O u=(G u-G (-u))/2 := by
  constructor <;> linarith
end M15.Semantic504Batch10.G146
#print axioms M15.Semantic504Batch10.G146.checked
-- END G146
-- BEGIN G147
namespace M15.Semantic504Batch10.G147
/-- M15 eq:grav-tensor-monodromy-det: Determinant-trace relation of unimodular monodromy -/
theorem checked (a b c d : ℝ) (h : a*d-b*c=1) :
    Matrix.det ((!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ)-1) = 2-Matrix.trace (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.one_apply]; linarith
end M15.Semantic504Batch10.G147
#print axioms M15.Semantic504Batch10.G147.checked
-- END G147
-- BEGIN G148
namespace M15.Semantic504Batch10.G148
/-- M15 eq:grav-homogeneous-operator: Actual second derivative of Fourier cosine mode and operator eigenvalue -/
theorem checked (k x : ℝ) :
    HasDerivAt (fun t => -k*Real.sin (k*t)) (-k^2*Real.cos (k*x)) x ∧ -(-k^2*Real.cos (k*x))-4*Real.cos (k*x)=(k^2-4)*Real.cos (k*x) := by
  constructor
  · have h := (Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k); convert h.const_mul (-k) using 1 <;> simp [Function.comp_def,id] <;> ring
  · ring
end M15.Semantic504Batch10.G148
#print axioms M15.Semantic504Batch10.G148.checked
-- END G148
-- BEGIN G151
namespace M15.Semantic504Batch10.G151
/-- M15 eq:grav-nonstatic-W: Single rational expression for superpotential -/
theorem checked (H z n : ℝ) (h : n^2-4+9*z≠0) :
    -H+18*H*z/(n^2-4+9*z)=H*(4-n^2+9*z)/(n^2-4+9*z) := by
  field_simp [h] <;> ring
end M15.Semantic504Batch10.G151
#print axioms M15.Semantic504Batch10.G151.checked
-- END G151
-- BEGIN G153
namespace M15.Semantic504Batch10.G153
/-- M15 eq:overlap-unit-phase: Exact unit modulus of defined phase -/
theorem checked (z : ℂ) (hz : z≠0) :
    ‖z/(‖z‖:ℂ)‖=1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)]
end M15.Semantic504Batch10.G153
#print axioms M15.Semantic504Batch10.G153.checked
-- END G153
-- BEGIN G154
namespace M15.Semantic504Batch10.G154
/-- M15 eq:overlap-placement: Difference relation for affine complex placement -/
theorem checked (c1 c2 z w β : ℂ) :
    (c1+Complex.exp β*(z-c2))-(c1+Complex.exp β*(w-c2))=Complex.exp β*(z-w) := by
  ring
end M15.Semantic504Batch10.G154
#print axioms M15.Semantic504Batch10.G154.checked
-- END G154
-- BEGIN G155
namespace M15.Semantic504Batch10.G155
/-- M15 eq:ph-puiseux: Exact square-root series coefficient matching through order six -/
theorem checked  :
    ((1:ℝ)/12)^2+2/1440=1/120 ∧ 2*(-1/24192:ℝ)-2/(12*1440)=-1/5040 := by
  norm_num
end M15.Semantic504Batch10.G155
#print axioms M15.Semantic504Batch10.G155.checked
-- END G155
-- BEGIN G157
namespace M15.Semantic504Batch10.G157
/-- M15 eq:ph-dyn-beta-curv: Derivative of connection coefficient yielding curvature sign after wedge reversal -/
theorem checked (y : ℝ) (hy : y≠0) :
    HasDerivAt (fun t => 1/(4*t)) (-(1/(4*y^2))) y := by
  convert (hasDerivAt_const y (1:ℝ)).div ((hasDerivAt_id y).const_mul 4) (mul_ne_zero (by norm_num) hy) using 1 <;> simp [id] <;> field_simp [hy] <;> ring
end M15.Semantic504Batch10.G157
#print axioms M15.Semantic504Batch10.G157.checked
-- END G157
-- BEGIN G160
namespace M15.Semantic504Batch10.G160
/-- M15 eq:ph-shell-phase: Square of stated shell phase -/
theorem checked (m : ℕ) :
    Complex.exp (Complex.I*Real.pi*((m:ℂ)-2)/2)^2 = Complex.exp (Complex.I*Real.pi*((m:ℂ)-2)) := by
  rw [pow_two,← Complex.exp_add]; congr 1; ring
end M15.Semantic504Batch10.G160
#print axioms M15.Semantic504Batch10.G160.checked
-- END G160
-- BEGIN G162
namespace M15.Semantic504Batch10.G162
/-- M15 eq:ph-edge-real-Y: Exact endpoint Pauli σ2 relation -/
theorem checked  :
    (Complex.I:ℂ) • ((!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℂ)*!![1/2,0;0,-1/2]) = !![0,-Complex.I/2;Complex.I/2,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring
end M15.Semantic504Batch10.G162
#print axioms M15.Semantic504Batch10.G162.checked
-- END G162
-- BEGIN G163
namespace M15.Semantic504Batch10.G163
/-- M15 eq:ph-J: Quarter-turn matrix squares to negative identity -/
theorem checked  :
    (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℝ)*(!![0,-1;1,0]) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
end M15.Semantic504Batch10.G163
#print axioms M15.Semantic504Batch10.G163.checked
-- END G163
-- BEGIN G164
namespace M15.Semantic504Batch10.G164
/-- M15 eq:ph-dyn-radial: Decomposition into positive speed and phantom charge contributions -/
theorem checked (v q I Q a d : ℝ) (hd : d≠0) (ha : a≠0) (hI : I≠0) :
    1+(v^2+q^2/I-Q^2)/(2*d*a^2)=1+(v^2+q^2/I)/(2*d*a^2)-Q^2/(2*d*a^2) := by
  field_simp [hd,ha,hI] <;> ring
end M15.Semantic504Batch10.G164
#print axioms M15.Semantic504Batch10.G164.checked
-- END G164
-- BEGIN G166
namespace M15.Semantic504Batch10.G166
/-- M15 eq:ph-F-mixing: Exact square of mixing matrix -/
theorem checked (Δ η : ℂ) :
    (!![0,Δ*Complex.exp η;Δ/Complex.exp η,0] : Matrix (Fin 2) (Fin 2) ℂ)^2 = (Δ^2) • 1 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> field_simp [Complex.exp_ne_zero] <;> ring
end M15.Semantic504Batch10.G166
#print axioms M15.Semantic504Batch10.G166.checked
-- END G166
-- BEGIN G167
namespace M15.Semantic504Batch10.G167
/-- M15 eq:ph-F-circle-square: Scalar spectral bound on endpoint interval -/
theorem checked (x κ : ℝ) (hx : |x|≤1/2) (hκ : κ^2=9/5) :
    x^2-κ^2/4≤ -1/5 := by
  have h := abs_le.mp hx; nlinarith [mul_nonneg (show 0≤1/2-x by linarith [h.2]) (show 0≤x+1/2 by linarith [h.1])]
end M15.Semantic504Batch10.G167
#print axioms M15.Semantic504Batch10.G167.checked
-- END G167
-- BEGIN G168
namespace M15.Semantic504Batch10.G168
/-- M15 eq:jc-antipodes: Exact antipodal angle complement -/
theorem checked (c : ℝ) (hc : -1≤c) (hd : c≤1) :
    Real.arccos c+Real.arccos (-c)=Real.pi := by
  rw [Real.arccos_neg]; ring
end M15.Semantic504Batch10.G168
#print axioms M15.Semantic504Batch10.G168.checked
-- END G168
-- BEGIN G169
namespace M15.Semantic504Batch10.G169
/-- M15 eq:jc-induced: Null radial component of induced metric -/
theorem checked (τ : ℝ) :
    -(1:ℝ)^2+Real.cos τ^2+Real.sin τ^2=0 := by
  nlinarith [Real.sin_sq_add_cos_sq τ]
end M15.Semantic504Batch10.G169
#print axioms M15.Semantic504Batch10.G169.checked
-- END G169
-- BEGIN G170
namespace M15.Semantic504Batch10.G170
/-- M15 eq:ph-susp-map: Map lands on unit sphere for unit input direction -/
theorem checked (u : ℝ) (v : Fin 3 → ℝ) (hv : ∑ i, v i^2=1) :
    (∑ i, (Real.sin (Real.pi*u)*v i)^2)+(Real.cos (Real.pi*u))^2=1 := by
  simp_rw [mul_pow]; rw [← Finset.mul_sum,hv,mul_one]; exact Real.sin_sq_add_cos_sq _
end M15.Semantic504Batch10.G170
#print axioms M15.Semantic504Batch10.G170.checked
-- END G170
-- BEGIN G171
namespace M15.Semantic504Batch10.G171
/-- M15 eq:grav-transit-weighted-asymptotic-ce: Exact equivalence between fourth-root and cE prefactors -/
theorem checked  :
    Real.sqrt (3*(1/Real.sqrt 32))=Real.sqrt (Real.sqrt (9/32)) := by
  have h32:=Real.sq_sqrt (show (0:ℝ)≤32 by norm_num)
  have hh : (3*(1/Real.sqrt 32))^2=9/32 := by rw [mul_pow,div_pow,h32]; norm_num
  congr 1
  have hs:=Real.sq_sqrt (show (0:ℝ)≤9/32 by norm_num)
  have hp : 0≤3*(1/Real.sqrt 32) := by positivity
  nlinarith [Real.sqrt_nonneg (9/32:ℝ)]
end M15.Semantic504Batch10.G171
#print axioms M15.Semantic504Batch10.G171.checked
-- END G171
-- BEGIN G173
namespace M15.Semantic504Batch10.G173
/-- M15 eq:grav-elastic-energy-ineq: Energy derivative bound before division by positive energy norm -/
theorem checked (f D Ω W ξ v : ℝ) (hf : 0≤f) (hD : 0≤D) (hΩ : 0<Ω) (hW : 0≤W) (hξ : Ω*|ξ|≤W) (hv : |v|≤W) :
    f*(D+ξ)*v≤W*(f*(D+W/Ω)) := by
  have h1 : |ξ|≤W/Ω := (le_div_iff₀ hΩ).2 (by linarith)
  have h2 : |D+ξ|≤D+W/Ω := le_trans (abs_add_le _ _) (by rw [abs_of_nonneg hD]; linarith)
  have h3 : |(D+ξ)*v|≤(D+W/Ω)*W := by rw [abs_mul]; exact mul_le_mul h2 hv (abs_nonneg _) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h3) hf
  nlinarith
end M15.Semantic504Batch10.G173
#print axioms M15.Semantic504Batch10.G173.checked
-- END G173
-- BEGIN G174
namespace M15.Semantic504Batch10.G174
/-- M15 eq:cross-curveZ: Rational-map substitution identity for quartic normalization -/
theorem checked (t : ℝ) (ht : 1-t^2≠0) :
    1+(Real.sqrt 2*t/(1-t^2))^2 = (1+t^4)/(1-t^2)^2 := by
  rw [div_pow,mul_pow,Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]; field_simp [ht] <;> ring
end M15.Semantic504Batch10.G174
#print axioms M15.Semantic504Batch10.G174.checked
-- END G174
-- BEGIN G175
namespace M15.Semantic504Batch10.G175
/-- M15 eq:cross-curveW: Square of normalized W coordinate under quartic equation -/
theorem checked (t Y : ℝ) (ht : 1-t^2≠0) (hY : Y^2=1+t^4) :
    (((1+t^2)*Y)/(1-t^2)^2)^2=(1+t^2)^2*(1+t^4)/(1-t^2)^4 := by
  rw [div_pow,mul_pow,hY]; congr 1; ring
end M15.Semantic504Batch10.G175
#print axioms M15.Semantic504Batch10.G175.checked
-- END G175
-- BEGIN G176
namespace M15.Semantic504Batch10.G176
/-- M15 eq:ellis-eulerian-closed: Derivative of p times explicit Eulerian profile away from zero -/
theorem checked (a p : ℝ) (ha : a≠0) (hp : 0<p) :
    HasDerivAt (fun x => Real.pi/(2*a^2)*(2-(2+a*x)*Real.exp (-a*x))) (Real.pi/(2*a)*(1+a*p)*Real.exp (-a*p)) p := by
  have hE := (((hasDerivAt_id p).const_mul (-a)).exp)
  have h := ((hasDerivAt_const p (2:ℝ)).add ((hasDerivAt_id p).const_mul a)).mul hE
  convert ((hasDerivAt_const p (2:ℝ)).sub h).const_mul (Real.pi/(2*a^2)) using 1 <;> simp [id,neg_mul] <;> field_simp [ha] <;> ring
end M15.Semantic504Batch10.G176
#print axioms M15.Semantic504Batch10.G176.checked
-- END G176
-- BEGIN G178
namespace M15.Semantic504Batch10.G178
/-- M15 eq:penrose-dirichlet-argument: Exact inversion of logarithmic Dirichlet argument -/
theorem checked (F : ℝ) :
    Real.exp (2*Real.log 2*(Real.log (1+F^2)/(2*Real.log 2)))=1+F^2 := by
  have h : Real.log 2≠0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [show 2*Real.log 2*(Real.log (1+F^2)/(2*Real.log 2))=Real.log (1+F^2) by field_simp [h],Real.exp_log (by positivity)]
end M15.Semantic504Batch10.G178
#print axioms M15.Semantic504Batch10.G178.checked
-- END G178
-- BEGIN G179
namespace M15.Semantic504Batch10.G179
/-- M15 eq:central-eulerian-slope: Slope between adjacent normalized Eulerian histogram heights -/
theorem checked (n m e0 e1 : ℝ) (hn : n+1≠0) (hm : m≠0) :
    (e1/m-e0/m)/((1/(n+1)))=(n+1)/m*(e1-e0) := by
  field_simp [hn,hm] <;> ring
end M15.Semantic504Batch10.G179
#print axioms M15.Semantic504Batch10.G179.checked
-- END G179
-- BEGIN G182
namespace M15.Semantic504Batch10.G182
/-- M15 eq:reconstruction-X: Derivative of actual reconstructed X coordinate -/
theorem checked (a t : ℝ) (f : ℝ → ℝ) (d : ℝ) (h : HasDerivAt f d (2*t)) :
    HasDerivAt (fun x => a*x*(1-f (2*x))) (a*(1-f (2*t))-2*a*t*d) t := by
  have h2 : HasDerivAt (fun x : ℝ => 2*x) 2 t := by simpa [id] using (hasDerivAt_id t).const_mul (2:ℝ)
  have h3 := h.comp t h2
  convert ((hasDerivAt_id t).const_mul a).mul ((hasDerivAt_const t (1:ℝ)).sub h3) using 1 <;> simp [Function.comp_def,id] <;> ring
end M15.Semantic504Batch10.G182
#print axioms M15.Semantic504Batch10.G182.checked
-- END G182
-- BEGIN G183
namespace M15.Semantic504Batch10.G183
/-- M15 eq:reconstruction-Y: Derivative of actual reconstructed Y coordinate -/
theorem checked (a t : ℝ) (f : ℝ → ℝ) (d : ℝ) (h : HasDerivAt f d t) :
    HasDerivAt (fun x => a*x^2/2*(f x)^2) (a*t*(f t)^2+a*t^2*f t*d) t := by
  convert ((((hasDerivAt_id t).pow 2).const_mul a).div_const 2).mul (h.pow 2) using 1 <;> simp [id] <;> ring
end M15.Semantic504Batch10.G183
#print axioms M15.Semantic504Batch10.G183.checked
-- END G183
-- BEGIN G186
namespace M15.Semantic504Batch10.G186
/-- M15 eq:hierarchy-moments: Fourth moment reduction from variance and independent fourth moments -/
theorem checked (M : ℝ) :
    M/80+3*M*(M-1)*(1/12)^2=M/48*(M-2/5) := by
  ring
end M15.Semantic504Batch10.G186
#print axioms M15.Semantic504Batch10.G186.checked
-- END G186
-- BEGIN G187
namespace M15.Semantic504Batch10.G187
/-- M15 eq:hierarchy-fourth: Second-order quotient coefficient after variance and fourth moment substitution -/
theorem checked (M : ℝ) (hM : M≠0) :
    3*(M/12)-2*(M/48*(M-2/5))/(3*(M/12))=(5*M+4)/60 := by
  field_simp [hM] <;> ring
end M15.Semantic504Batch10.G187
#print axioms M15.Semantic504Batch10.G187.checked
-- END G187
-- BEGIN G188
namespace M15.Semantic504Batch10.G188
/-- M15 eq:moment-derivative-recovery: Inversion of general derivative-moment coefficient -/
theorem checked (a d m : ℝ) (j : ℕ) (ha : a≠0) (h : d=(-1:ℝ)^(j+1)*a*2^(2*j)*(2*(j:ℝ)+1)*m) :
    (-1:ℝ)^(j+1)*d/(a*2^(2*j)*(2*(j:ℝ)+1))=m := by
  rw [h]; have he : ((-1:ℝ)^(j+1))^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hj : (2*(j:ℝ)+1)≠0 := by positivity
  field_simp [ha,hj] <;> nlinarith [congrArg (fun x : ℝ => x*a*2^(2*j)*(2*(j:ℝ)+1)*m) he]
end M15.Semantic504Batch10.G188
#print axioms M15.Semantic504Batch10.G188.checked
-- END G188
-- BEGIN G189
namespace M15.Semantic504Batch10.G189
/-- M15 eq:curvature-jet-A: Exact polynomial A jet from input through degree six -/
theorem checked (v w z x : ℝ) (hx : x≠0) :
    (1-(1-v*(4*x)/2+w*(4*x)^2/24-z*(4*x)^3/720))/x=2*v-2*w*x/3+4*z*x^2/45 := by
  field_simp [hx] <;> ring
end M15.Semantic504Batch10.G189
#print axioms M15.Semantic504Batch10.G189.checked
-- END G189
-- BEGIN G190
namespace M15.Semantic504Batch10.G190
/-- M15 eq:curvature-jet-B: Exact polynomial B jet with higher terms -/
theorem checked (v w x : ℝ) :
    (1-v*x/2+w*x^2/24)^2=1-v*x+(v^2/4+w/12)*x^2+x^3*(-v*w/24+w^2*x/576) := by
  ring
end M15.Semantic504Batch10.G190
#print axioms M15.Semantic504Batch10.G190.checked
-- END G190
-- BEGIN G191
namespace M15.Semantic504Batch10.G191
/-- M15 eq:m17-res-poly: Monotonicity of displayed quadratic polynomial symbol on [-1,1] -/
theorem checked (a x : ℝ) (ha : 0<a) (hx : -1≤x) (hx2 : x≤1) :
    0<48/5*a+48/175*(45+44*x)*a^2 := by
  have h : 0≤45+44*x := by linarith
  have hh : 0≤48/175*(45+44*x)*a^2 := by positivity
  linarith
end M15.Semantic504Batch10.G191
#print axioms M15.Semantic504Batch10.G191.checked
-- END G191
-- BEGIN G192
namespace M15.Semantic504Batch10.G192
/-- M15 eq:m17-res-monomial3: Sharp endpoint bounds for cubic monomial symbol -/
theorem checked (x : ℝ) (hx : -1≤x) (hx2 : x≤1) :
    1/4≤5/4+x ∧ 5/4+x≤9/4 := by
  constructor <;> linarith
end M15.Semantic504Batch10.G192
#print axioms M15.Semantic504Batch10.G192.checked
-- END G192
-- BEGIN G193
namespace M15.Semantic504Batch10.G193
/-- M15 eq:m17-res-monomial3-part-2: Sharp endpoint bounds for quintic symbol -/
theorem checked (x : ℝ) (hx : -1≤x) (hx2 : x≤1) :
    1/8≤9/8+3/2*x+x^2/2 ∧ 9/8+3/2*x+x^2/2≤25/8 := by
  constructor
  · nlinarith [mul_nonneg (show 0≤x+1 by linarith) (show 0≤x+2 by linarith)]
  · nlinarith [mul_nonneg (show 0≤1-x by linarith) (show 0≤x+4 by linarith)]
end M15.Semantic504Batch10.G193
#print axioms M15.Semantic504Batch10.G193.checked
-- END G193
-- BEGIN G194
namespace M15.Semantic504Batch10.G194
/-- M15 eq:m17-res-first-variation: Actual scalar first variation of truncated symbol -/
theorem checked (x : ℝ) :
    HasDerivAt (fun a => 24+48/5*(2+x)*a+48/175*(35+45*x+22*x^2)*a^2) (48/5*(2+x)) 0 := by
  convert ((hasDerivAt_const (0:ℝ) (24:ℝ)).add ((hasDerivAt_id (0:ℝ)).const_mul (48/5*(2+x)))).add (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (48/175*(35+45*x+22*x^2))) using 1 <;> simp [id]
end M15.Semantic504Batch10.G194
#print axioms M15.Semantic504Batch10.G194.checked
-- END G194
-- BEGIN G195
namespace M15.Semantic504Batch10.G195
/-- M15 eq:m17-res-e-mean: Positivity of mean-derived elasticity -/
theorem checked (m : ℝ) (hm : 1<m) :
    0<1/(m-1) := by
  exact div_pos one_pos (by linarith)
end M15.Semantic504Batch10.G195
#print axioms M15.Semantic504Batch10.G195.checked
-- END G195
-- BEGIN G196
namespace M15.Semantic504Batch10.G196
/-- M15 eq:m17-res-W: Derivative of regularization W -/
theorem checked (L : ℝ → ℝ) (u d : ℝ) (hu : u≠0) (h : HasDerivAt L d u) :
    HasDerivAt (fun x => 1-2*L x/x) (2*(L u-u*d)/u^2) u := by
  convert (hasDerivAt_const u (1:ℝ)).sub ((h.const_mul 2).div (hasDerivAt_id u) hu) using 1 <;> simp [id] <;> ring
end M15.Semantic504Batch10.G196
#print axioms M15.Semantic504Batch10.G196.checked
-- END G196
-- BEGIN G197
namespace M15.Semantic504Batch10.G197
/-- M15 eq:m17-res-zminus: Squared lower modular endpoint -/
theorem checked (c : ℝ) (hc : 0<c) :
    (Complex.I/(Real.sqrt c:ℂ))^2 = -1/(c:ℂ) := by
  rw [div_pow,Complex.I_sq]; congr 1; exact_mod_cast Real.sq_sqrt hc.le
end M15.Semantic504Batch10.G197
#print axioms M15.Semantic504Batch10.G197.checked
-- END G197
-- BEGIN G201
namespace M15.Semantic504Batch10.G201
/-- M15 eq:m17-pi-z-plus: Square of upper modular point -/
theorem checked (p : ℝ) :
    (Complex.I*(p:ℂ)/2)^2= -((p:ℂ)^2)/4 := by
  rw [div_pow,mul_pow,Complex.I_sq]; ring
end M15.Semantic504Batch10.G201
#print axioms M15.Semantic504Batch10.G201.checked
-- END G201
-- BEGIN G202
namespace M15.Semantic504Batch10.G202
/-- M15 eq:m15-cone-eigenvalues: Ordering of azimuthal-one and azimuthal-zero eigenvalue formulas -/
theorem checked (k n : ℝ) (hk : 0<k) (hn : 0≤n) :
    n*(n+1)≤(n+1/k)*(n+1/k+1) := by
  have hp : 0<1/k := by positivity
  nlinarith [mul_nonneg hn hp.le,sq_nonneg (1/k)]
end M15.Semantic504Batch10.G202
#print axioms M15.Semantic504Batch10.G202.checked
-- END G202
-- BEGIN G204
namespace M15.Semantic504Batch10.G204
/-- M15 eq:eulerian-dominant-singularity: Derivative of explicit singularity function -/
theorem checked (u : ℝ) (hu : 0<u) (h1 : u≠1) :
    HasDerivAt (fun x => Real.log x/(x-1)) (((u-1)/u-Real.log u)/(u-1)^2) u := by
  convert (Real.hasDerivAt_log hu.ne').div ((hasDerivAt_id u).sub_const 1) (sub_ne_zero.mpr h1) using 1 <;> simp [id] <;> ring
end M15.Semantic504Batch10.G204
#print axioms M15.Semantic504Batch10.G204.checked
-- END G204
-- BEGIN G206
namespace M15.Semantic504Batch10.G206
/-- M15 eq:mm-cardioid-family: Expansion of family about cusp -/
theorem checked (z u : ℂ) :
    z^2/2*(u-1)^2 = z^2/2*(u^2-2*u+1) := by
  ring
end M15.Semantic504Batch10.G206
#print axioms M15.Semantic504Batch10.G206.checked
-- END G206
-- BEGIN G207
namespace M15.Semantic504Batch10.G207
/-- M15 eq:eb-kg-symmetric: Strict positivity of scalar symmetric potential -/
theorem checked (x l : ℝ) (hl : 0≤l) :
    0<l*(l+1)/(1+x^2)+(1/(1+x^2))^2 := by
  have hn : 0≤l*(l+1)/(1+x^2) := by positivity
  have hp : 0<(1/(1+x^2))^2 := by positivity
  linarith
end M15.Semantic504Batch10.G207
#print axioms M15.Semantic504Batch10.G207.checked
-- END G207
-- BEGIN G208
namespace M15.Semantic504Batch10.G208
/-- M15 eq:eb-em-symmetric: Strict positivity of Maxwell symmetric potential -/
theorem checked (x l : ℝ) (hl : 0<l) :
    0<l*(l+1)/(1+x^2) := by
  positivity
end M15.Semantic504Batch10.G208
#print axioms M15.Semantic504Batch10.G208.checked
-- END G208
-- BEGIN G209
namespace M15.Semantic504Batch10.G209
/-- M15 eq:eb-em-asymmetric: Strict positivity of Maxwell asymmetric potential -/
theorem checked (l f D : ℝ) (hl : 0<l) (hf : f≠0) (hD : 0<D) :
    0<l*(l+1)*f^2/D := by
  positivity
end M15.Semantic504Batch10.G209
#print axioms M15.Semantic504Batch10.G209.checked
-- END G209
-- BEGIN G210
namespace M15.Semantic504Batch10.G210
/-- M15 eq:eb-conformal-ricci-tt: Actual derivative of divergence-form numerator -/
theorem checked (R α : ℝ → ℝ) (x rp ap app : ℝ) (hR : HasDerivAt R rp x) (hα : HasDerivAt α app x) :
    HasDerivAt (fun y => (R y)^2*α y) (2*R x*rp*α x+(R x)^2*app) x := by
  convert (hR.pow 2).mul hα using 1 <;> ring
end M15.Semantic504Batch10.G210
#print axioms M15.Semantic504Batch10.G210.checked
-- END G210
-- BEGIN G211
namespace M15.Semantic504Batch10.G211
/-- M15 eq:octant-resolvent: Resolvent multiplier positivity and contraction bound -/
theorem checked (h θ : ℝ) (hh : h≠0) :
    0<1/(1+4/h^2*Real.sin (h*θ/2)^2) ∧ 1/(1+4/h^2*Real.sin (h*θ/2)^2)≤1 := by
  have hp : 0≤4/h^2*Real.sin (h*θ/2)^2 := by positivity
  constructor
  · positivity
  · exact (div_le_iff₀ (by positivity : 0<1+4/h^2*Real.sin (h*θ/2)^2)).2 (by linarith)
end M15.Semantic504Batch10.G211
#print axioms M15.Semantic504Batch10.G211.checked
-- END G211
-- BEGIN G212
namespace M15.Semantic504Batch10.G212
/-- M15 eq:mellin-monodromy-multiplier: Group multiplication of monodromy multipliers -/
theorem checked (n m ξ : ℝ) :
    (Real.exp (2*Real.pi*n*ξ))⁻¹*(Real.exp (2*Real.pi*m*ξ))⁻¹=(Real.exp (2*Real.pi*(n+m)*ξ))⁻¹ := by
  rw [← mul_inv,← Real.exp_add]; congr 2; ring
end M15.Semantic504Batch10.G212
#print axioms M15.Semantic504Batch10.G212.checked
-- END G212
-- BEGIN G213
namespace M15.Semantic504Batch10.G213
/-- M15 eq:ew-inverse-ode: Inverse ODE from radial potential -/
theorem checked (R V r2 : ℝ) (hR : R≠0) (h : V=r2/R) :
    r2=V*R := by
  rw [h]; field_simp [hR]
end M15.Semantic504Batch10.G213
#print axioms M15.Semantic504Batch10.G213.checked
-- END G213
-- BEGIN G214
namespace M15.Semantic504Batch10.G214
/-- M15 eq:ew-law-m4-j: Fourth moment simplification -/
theorem checked (n : ℝ) :
    n/80+n*(n-1)/48=n*(5*n-2)/240 := by
  ring
end M15.Semantic504Batch10.G214
#print axioms M15.Semantic504Batch10.G214.checked
-- END G214
-- BEGIN G215
namespace M15.Semantic504Batch10.G215
/-- M15 eq:ew-maxwell-potential: Exact derivative of Maxwell potential in radius -/
theorem checked (R l : ℝ) (hR : R≠0) (hl : 0<l) :
    HasDerivAt (fun x => l*(l+1)/x^2) (-2*l*(l+1)/R^3) R := by
  convert (hasDerivAt_const R (l*(l+1))).div ((hasDerivAt_id R).pow 2) (pow_ne_zero _ hR) using 1 <;> simp [id] <;> field_simp [hR] <;> ring
end M15.Semantic504Batch10.G215
#print axioms M15.Semantic504Batch10.G215.checked
-- END G215
-- BEGIN G216
namespace M15.Semantic504Batch10.G216
/-- M15 eq:ew-esgb-invariant: Derivative of nonlinear electromagnetic invariant -/
theorem checked (q R : ℝ) (hR : R≠0) :
    HasDerivAt (fun x => q^2/x^4) (-4*q^2/R^5) R := by
  convert (hasDerivAt_const R (q^2)).div ((hasDerivAt_id R).pow 4) (pow_ne_zero _ hR) using 1 <;> simp [id] <;> field_simp [hR] <;> ring
end M15.Semantic504Batch10.G216
#print axioms M15.Semantic504Batch10.G216.checked
-- END G216
-- BEGIN G217
namespace M15.Semantic504Batch10.G217
/-- M15 eq:ew-esgb-D0: Separation of geometry and scalar charge contributions -/
theorem checked (A σ q : ℝ) (hq : q≠0) :
    (A+σ^2/4)/(2*q^2)=A/(2*q^2)+σ^2/(8*q^2) := by
  field_simp [hq] <;> ring
end M15.Semantic504Batch10.G217
#print axioms M15.Semantic504Batch10.G217.checked
-- END G217
-- BEGIN G219
namespace M15.Semantic504Batch10.G219
/-- M15 eq:xi-round: Monotonicity of eigenvalue formula with j -/
theorem checked (j d R : ℝ) (hR : R≠0) (hj : 0≤j) (hd : 1≤d) :
    j*(j+d-1)/R^2≤(j+1)*(j+1+d-1)/R^2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _); nlinarith
end M15.Semantic504Batch10.G219
#print axioms M15.Semantic504Batch10.G219.checked
-- END G219
-- BEGIN G223
namespace M15.Semantic504Batch10.G223
/-- M15 eq:ph-complex-free-solution: Actual derivative of harmonic free solution -/
theorem checked (g d ω τ : ℝ) (hω : ω≠0) :
    HasDerivAt (fun t => g*Real.cos (ω*t)+d/ω*Real.sin (ω*t)) (-g*ω*Real.sin (ω*τ)+d*Real.cos (ω*τ)) τ := by
  have h := (hasDerivAt_id τ).const_mul ω
  have h1 := ((Real.hasDerivAt_cos (ω*τ)).comp τ h).const_mul g
  have h2 := ((Real.hasDerivAt_sin (ω*τ)).comp τ h).const_mul (d/ω)
  convert h1.add h2 using 1 <;> simp [Function.comp_def,id] <;> field_simp [hω] <;> ring
end M15.Semantic504Batch10.G223
#print axioms M15.Semantic504Batch10.G223.checked
-- END G223
-- BEGIN G225
namespace M15.Semantic504Batch10.G225
/-- M15 eq:ph-axion-circuit-K: Negative effective speed iff charge dominates -/
theorem checked (v q I Q : ℝ) (hI : 0<I) (h : Q^2>v^2+q^2/I) :
    v^2+q^2/I-Q^2<0 := by
  linarith
end M15.Semantic504Batch10.G225
#print axioms M15.Semantic504Batch10.G225.checked
-- END G225
-- BEGIN G227
namespace M15.Semantic504Batch10.G227
/-- M15 eq:grav-elastic-mode: Forced oscillator decomposition in stated elastic mode -/
theorem checked (Ω w V D ξ : ℝ) :
    w^2*V*(D+ξ)-Ω^2*ξ=w^2*V*D+(w^2*V-Ω^2)*ξ := by
  ring
end M15.Semantic504Batch10.G227
#print axioms M15.Semantic504Batch10.G227.checked
-- END G227
