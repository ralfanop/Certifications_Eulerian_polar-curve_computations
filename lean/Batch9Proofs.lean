import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Notation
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
namespace M15.Semantic504Batch9.G001
/-- M15 eq:fourfold-duplication: Hyperbolic duplication for nonzero argument -/
theorem checked (x : ℝ) (hx : x ≠ 0) :
    Real.sinh (2*x)/(2*x) = (Real.sinh x/x)*Real.cosh x := by
  rw [Real.sinh_two_mul]; field_simp [hx] <;> ring
end M15.Semantic504Batch9.G001
#print axioms M15.Semantic504Batch9.G001.checked
-- END G001
-- BEGIN G002
namespace M15.Semantic504Batch9.G002
/-- M15 eq:fourfold-brillouin: Derivative of log cosh on the real line -/
theorem checked (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (Real.cosh y)) (Real.tanh x) x := by
  simpa [Real.tanh_eq_sinh_div_cosh] using (Real.hasDerivAt_cosh x).log (ne_of_gt (Real.cosh_pos x))
end M15.Semantic504Batch9.G002
#print axioms M15.Semantic504Batch9.G002.checked
-- END G002
-- BEGIN G003
namespace M15.Semantic504Batch9.G003
/-- M15 eq:histogram-apex-cosine: Exact trigonometric value for the stated apex angle -/
theorem checked  :
    Real.cos (2 * Real.arctan (1/2)) = 3/5 := by
  rw [Real.cos_two_mul, Real.cos_arctan]
  have h := Real.sq_sqrt (show 0 ≤ 1 + ((1:ℝ)/2)^2 by positivity)
  have hn : Real.sqrt (1+((1:ℝ)/2)^2) ≠ 0 := by positivity
  field_simp [hn] <;> nlinarith
end M15.Semantic504Batch9.G003
#print axioms M15.Semantic504Batch9.G003.checked
-- END G003
-- BEGIN G005
namespace M15.Semantic504Batch9.G005
/-- M15 editorial-m15-1249-2: Inverse reconstruction of f from X at t/2 for nonzero t -/
theorem checked (a t : ℝ) (f : ℝ → ℝ) (ha : a ≠ 0) (ht : t ≠ 0) :
    1 - 2/(a*t)*(a*(t/2)*(1-f (2*(t/2)))) = f t := by
  have hh : 2*(t/2) = t := by ring
  rw [hh]; field_simp [ha,ht] <;> ring
end M15.Semantic504Batch9.G005
#print axioms M15.Semantic504Batch9.G005.checked
-- END G005
-- BEGIN G006
namespace M15.Semantic504Batch9.G006
/-- M15 eq:cusp-fourth-coordinates-Y: Exact polynomial remainder of fourth-moment Y jet -/
theorem checked (a v m t : ℝ) :
    a/2*t^2*(1-v*t^2/2+m*t^4/24)^2 = a/2*t^2*(1-v*t^2+(v^2/4+m/12)*t^4) + a/2*t^2*(-v*m*t^6/24+m^2*t^8/576) := by
  ring
end M15.Semantic504Batch9.G006
#print axioms M15.Semantic504Batch9.G006.checked
-- END G006
-- BEGIN G007
namespace M15.Semantic504Batch9.G007
/-- M15 eq:cusp-fourth-coordinates: Cubic and quintic X coefficients from characteristic fourth-order polynomial -/
theorem checked (a v m t : ℝ) :
    a*t*(1-(1-v*(2*t)^2/2+m*(2*t)^4/24)) = 2*a*v*t^3-2*a*m*t^5/3 := by
  ring
end M15.Semantic504Batch9.G007
#print axioms M15.Semantic504Batch9.G007.checked
-- END G007
-- BEGIN G008
namespace M15.Semantic504Batch9.G008
/-- M15 eq:cusp-curvature-determinant: Leading determinant of derivative jets -/
theorem checked (a v t : ℝ) :
    (6*a*v*t^2)*a-(a*t)*(12*a*v*t) = -6*a^2*v*t^2 := by
  ring
end M15.Semantic504Batch9.G008
#print axioms M15.Semantic504Batch9.G008.checked
-- END G008
-- BEGIN G009
namespace M15.Semantic504Batch9.G009
/-- M15 eq:cusp-curvature-speed: Squared speed of leading derivative jets with explicit higher-order term -/
theorem checked (a v t : ℝ) :
    (6*a*v*t^2)^2+(a*t)^2 = a^2*t^2+36*a^2*v^2*t^4 := by
  ring
end M15.Semantic504Batch9.G009
#print axioms M15.Semantic504Batch9.G009.checked
-- END G009
-- BEGIN G010
namespace M15.Semantic504Batch9.G010
/-- M15 eq:cusp-curvature-radius: Reciprocal leading curvature radius -/
theorem checked (a v t : ℝ) (ha : a ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0) :
    (6*v/(a*|t|))⁻¹ = a*|t|/(6*v) := by
  have h : |t| ≠ 0 := abs_ne_zero.mpr ht
  field_simp [ha,hv,h]
end M15.Semantic504Batch9.G010
#print axioms M15.Semantic504Batch9.G010.checked
-- END G010
-- BEGIN G016
namespace M15.Semantic504Batch9.G016
/-- M15 eq:hierarchy-cusp: Leading cusp coefficient from variance M/12 -/
theorem checked (a M : ℝ) :
    2*a*(M/12) = a*M/6 := by
  ring
end M15.Semantic504Batch9.G016
#print axioms M15.Semantic504Batch9.G016.checked
-- END G016
-- BEGIN G017
namespace M15.Semantic504Batch9.G017
/-- M15 eq:hierarchy-moments-fourth: Fourth moment of convolution when variance is 1/12 and fourth moment 1/80 -/
theorem checked (M : ℝ) :
    M/80+M*(M-1)/48 = M/48*(M-2/5) := by
  ring
end M15.Semantic504Batch9.G017
#print axioms M15.Semantic504Batch9.G017.checked
-- END G017
-- BEGIN G018
namespace M15.Semantic504Batch9.G018
/-- M15 eq:m17-res-poly-cheb: Chebyshev second-order polynomial coefficient -/
theorem checked (x : ℝ) :
    35+45*x+22*x^2 = 46+45*x+11*(2*x^2-1) := by
  ring
end M15.Semantic504Batch9.G018
#print axioms M15.Semantic504Batch9.G018.checked
-- END G018
-- BEGIN G019
namespace M15.Semantic504Batch9.G019
/-- M15 eq:hopf-fefferman-mode-spectrum: Mode eigenvalue from time and spherical eigenvalues -/
theorem checked (j m : ℝ) :
    -(2*m)^2+4*j*(j+1) = 4*(j*(j+1)-m^2) := by
  ring
end M15.Semantic504Batch9.G019
#print axioms M15.Semantic504Batch9.G019.checked
-- END G019
-- BEGIN G022
namespace M15.Semantic504Batch9.G022
/-- M15 eq:m17-res-kminus-series: Lower endpoint expansion coefficients -/
theorem checked (a : ℝ) :
    24+48/5*(2+(-1:ℝ))*a+48/175*(35+45*(-1)+22*(-1)^2)*a^2 = 24+48/5*a+576/175*a^2 := by
  ring
end M15.Semantic504Batch9.G022
#print axioms M15.Semantic504Batch9.G022.checked
-- END G022
-- BEGIN G023
namespace M15.Semantic504Batch9.G023
/-- M15 eq:m17-res-kminus-series-part-2: Upper endpoint expansion coefficients -/
theorem checked (a : ℝ) :
    24+48/5*(2+(1:ℝ))*a+48/175*(35+45+22)*a^2 = 24+144/5*a+4896/175*a^2 := by
  ring
end M15.Semantic504Batch9.G023
#print axioms M15.Semantic504Batch9.G023.checked
-- END G023
-- BEGIN G024
namespace M15.Semantic504Batch9.G024
/-- M15 eq:m17-res-condition-P: Condition number after substituting the angular integral expressions -/
theorem checked (a P Pp : ℝ) (hP : P ≠ 0) :
    (P+a*Pp)/P = 1+a*Pp/P := by
  field_simp [hP] <;> ring
end M15.Semantic504Batch9.G024
#print axioms M15.Semantic504Batch9.G024.checked
-- END G024
-- BEGIN G025
namespace M15.Semantic504Batch9.G025
/-- M15 eq:m17-res-condition-series: Quadratic ratio expansion with explicit residual polynomial -/
theorem checked (a : ℝ) :
    (1+4/5*a+124/175*a^2)*(24+48/5*a+576/175*a^2) = 24+144/5*a+4896/175*a^2+(4/5*(576/175)+124/175*(48/5))*a^3+(124/175*(576/175))*a^4 := by
  ring
end M15.Semantic504Batch9.G025
#print axioms M15.Semantic504Batch9.G025.checked
-- END G025
-- BEGIN G027
namespace M15.Semantic504Batch9.G027
/-- M15 eq:m17-hopf-cutoff: Normalization of finite spectral norm ratio -/
theorem checked (N : ℝ) (hN : 0 ≤ N) :
    Real.sqrt ((1/16)*(1-1/(N+1)^2))/(1/8) = 2*Real.sqrt (1-1/(N+1)^2) := by
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (1:ℝ)/16)]
  rw [show Real.sqrt (1/16:ℝ) = 1/4 by rw [show (1/16:ℝ)=(1/4)^2 by norm_num,Real.sqrt_sq (by norm_num : 0 ≤ (1/4:ℝ))]]
  ring
end M15.Semantic504Batch9.G027
#print axioms M15.Semantic504Batch9.G027.checked
-- END G027
-- BEGIN G028
namespace M15.Semantic504Batch9.G028
/-- M15 eq:m15-cone-pi1-explicit: Area-eigenvalue product on conical sphere -/
theorem checked (k : ℝ) :
    (4*Real.pi*k)/Real.pi*2 = 8*k := by
  field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch9.G028
#print axioms M15.Semantic504Batch9.G028.checked
-- END G028
-- BEGIN G029
namespace M15.Semantic504Batch9.G029
/-- M15 eq:ps-volume-count: Volume at unit parameter times factorial -/
theorem checked (n : ℕ) (hn : n ≠ 0) :
    (n.factorial : ℝ)*((1:ℝ)*(1+n)^(n-1)/(n.factorial:ℝ)) = (n+1:ℝ)^(n-1) := by
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h] <;> ring_nf
end M15.Semantic504Batch9.G029
#print axioms M15.Semantic504Batch9.G029.checked
-- END G029
-- BEGIN G030
namespace M15.Semantic504Batch9.G030
/-- M15 eq:ps-parking-variance: Variance of shifted binomial law from Bernoulli variance -/
theorem checked (n : ℝ) (hn : n ≠ -1) :
    (n-1)*(1/(n+1))*(1-1/(n+1)) = n*(n-1)/(n+1)^2 := by
  have h : n+1 ≠ 0 := by intro h; apply hn; linarith
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G030
#print axioms M15.Semantic504Batch9.G030.checked
-- END G030
-- BEGIN G031
namespace M15.Semantic504Batch9.G031
/-- M15 eq:hopf-thue-morse-sector-product: Product of explicit parity-sector determinants -/
theorem checked (c g : ℝ) (hc : c ≠ 0) :
    (4*Real.pi*c^2/Real.exp (2*g))*(Real.pi*Real.exp (2*g)/c^2) = 4*Real.pi^2 := by
  field_simp [hc,Real.exp_ne_zero] <;> ring
end M15.Semantic504Batch9.G031
#print axioms M15.Semantic504Batch9.G031.checked
-- END G031
-- BEGIN G032
namespace M15.Semantic504Batch9.G032
/-- M15 eq:hopf-thue-morse-ratio: Ratio of parity-sector determinant evaluations -/
theorem checked (c g : ℝ) (hc : c ≠ 0) :
    (4*Real.pi*c^2/Real.exp (2*g))/(Real.pi*Real.exp (2*g)/c^2) = 4*c^4/Real.exp (4*g) := by
  have h : Real.exp (4*g) = Real.exp (2*g)*Real.exp (2*g) := by rw [← Real.exp_add]; congr 1 <;> ring
  rw [h]; field_simp [hc,Real.exp_ne_zero,Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch9.G032
#print axioms M15.Semantic504Batch9.G032.checked
-- END G032
-- BEGIN G033
namespace M15.Semantic504Batch9.G033
/-- M15 eq:consecutive-central-differences: Central difference from Eulerian recurrence and reflection -/
theorem checked (m b c : ℝ) :
    (m+1)*b+(m+1)*b-(m*b+(m+2)*c) = (m+2)*(b-c) := by
  ring
end M15.Semantic504Batch9.G033
#print axioms M15.Semantic504Batch9.G033.checked
-- END G033
-- BEGIN G034
namespace M15.Semantic504Batch9.G034
/-- M15 eq:consecutive-central-slopes: Strict bounds for consecutive slope ratio with positive odd slope -/
theorem checked (n s : ℝ) (hn : 0 ≤ n) (hs : 0 < s) :
    0 < 2*(n+1)^2/((n+2)*(n+4))*s ∧ 2*(n+1)^2/((n+2)*(n+4))*s < 2*s := by
  have h : 0 < (n+2)*(n+4) := by positivity
  have hh : 0 < n+1 := by linarith
  constructor
  · positivity
  · rw [div_mul_eq_mul_div, div_lt_iff₀ h]
    nlinarith [mul_pos (show 0 < 4*n+7 by linarith) hs]
end M15.Semantic504Batch9.G034
#print axioms M15.Semantic504Batch9.G034.checked
-- END G034
-- BEGIN G035
namespace M15.Semantic504Batch9.G035
/-- M15 eq:slope-ratio-partial-fractions: Partial-fraction expansion of exact slope ratio -/
theorem checked (N : ℝ) (h : 0 < N) :
    2*N^2/((N+1)*(N+3)) = 2+1/(N+1)-9/(N+3) := by
  have h1 : N+1 ≠ 0 := by positivity
  have h3 : N+3 ≠ 0 := by positivity
  field_simp [h1,h3] <;> ring
end M15.Semantic504Batch9.G035
#print axioms M15.Semantic504Batch9.G035.checked
-- END G035
-- BEGIN G036
namespace M15.Semantic504Batch9.G036
/-- M15 eq:slope-ratio-deficit: Exact deficit and positivity -/
theorem checked (N : ℝ) (h : 0 < N) :
    2-2*N^2/((N+1)*(N+3)) = 2*(4*N+3)/((N+1)*(N+3)) ∧ 0 < 2*(4*N+3)/((N+1)*(N+3)) := by
  have h1 : N+1 ≠ 0 := by positivity
  have h3 : N+3 ≠ 0 := by positivity
  constructor
  · field_simp [h1,h3] <;> ring
  · positivity
end M15.Semantic504Batch9.G036
#print axioms M15.Semantic504Batch9.G036.checked
-- END G036
-- BEGIN G037
namespace M15.Semantic504Batch9.G037
/-- M15 eq:even-slope-first-coefficients: First even-slope coefficient from odd coefficient -/
theorem checked  :
    (-15/4 : ℚ)-9/2 = -33/4 := by
  norm_num
end M15.Semantic504Batch9.G037
#print axioms M15.Semantic504Batch9.G037.checked
-- END G037
-- BEGIN G038
namespace M15.Semantic504Batch9.G038
/-- M15 editorial-m15-2780-2: Second even-slope coefficient from odd coefficients -/
theorem checked  :
    (1829/160:ℚ)-11/2*(-15/4)+123/8 = 7589/160 := by
  norm_num
end M15.Semantic504Batch9.G038
#print axioms M15.Semantic504Batch9.G038.checked
-- END G038
-- BEGIN G039
namespace M15.Semantic504Batch9.G039
/-- M15 eq:cardioid-eulerian-factor: Cardioid factorization using generating function with log u = i theta -/
theorem checked (u th : ℂ) (h : th ≠ 0) :
    u/2-u^2/4-1/4 = th^2/4*((u-1)/(Complex.I*th))^2 := by
  field_simp [h,Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq] <;> ring
end M15.Semantic504Batch9.G039
#print axioms M15.Semantic504Batch9.G039.checked
-- END G039
-- BEGIN G040
namespace M15.Semantic504Batch9.G040
/-- M15 eq:cardioid-dominant-singularity: Product with reciprocal generating-function factor -/
theorem checked (u th : ℂ) (h : u ≠ 1) :
    ((Complex.I*th)/(u-1))^2*(u/2-u^2/4-1/4) = th^2/4 := by
  have hh : u-1 ≠ 0 := sub_ne_zero.mpr h
  field_simp [hh]
  ring_nf
  simp [Complex.I_sq] <;> ring
end M15.Semantic504Batch9.G040
#print axioms M15.Semantic504Batch9.G040.checked
-- END G040
-- BEGIN G041
namespace M15.Semantic504Batch9.G041
/-- M15 eq:cardioid-catalan-root: Square of proposed Catalan root -/
theorem checked (u : ℂ) :
    (1-u)^2 = 1-4*(u/2-u^2/4) := by
  ring
end M15.Semantic504Batch9.G041
#print axioms M15.Semantic504Batch9.G041.checked
-- END G041
-- BEGIN G042
namespace M15.Semantic504Batch9.G042
/-- M15 eq:mm-special-quadratic: Factorization of quadratic with two modular points -/
theorem checked (w z : ℂ) (hz : z^2 = -1/2) :
    (w-z)*(w-2*z)=w^2-3*z*w-1 := by
  linear_combination 2*hz
end M15.Semantic504Batch9.G042
#print axioms M15.Semantic504Batch9.G042.checked
-- END G042
-- BEGIN G043
namespace M15.Semantic504Batch9.G043
/-- M15 eq:mm-conformal-map: Affine map simplifies to stated form -/
theorem checked (c : ℂ) :
    1/4+4*(c-1/4)=4*c-3/4 := by
  ring
end M15.Semantic504Batch9.G043
#print axioms M15.Semantic504Batch9.G043.checked
-- END G043
-- BEGIN G044
namespace M15.Semantic504Batch9.G044
/-- M15 eq:mm-euclidean-metric: Squared tangent-vector norm under affine derivative -/
theorem checked (v : ℂ) :
    ‖(4:ℂ)*v‖^2 = 16*‖v‖^2 := by
  rw [norm_mul]; norm_num; ring
end M15.Semantic504Batch9.G044
#print axioms M15.Semantic504Batch9.G044.checked
-- END G044
-- BEGIN G045
namespace M15.Semantic504Batch9.G045
/-- M15 eq:fermat-agnesi-Weierstrass: Weierstrass coordinate substitution -/
theorem checked (s : ℝ) (hs : s ≠ 0) :
    432/(12/s)^3 = s^3/4 := by
  field_simp [hs] <;> ring
end M15.Semantic504Batch9.G045
#print axioms M15.Semantic504Batch9.G045.checked
-- END G045
-- BEGIN G046
namespace M15.Semantic504Batch9.G046
/-- M15 eq:fermat-agnesi-slope: Fermat cubic slope relation after clearing denominator -/
theorem checked (x y : ℝ) (h : x^3+y^3=1) (hs : x+y ≠ 0) :
    (x+y)^3/4*(1+3*((x-y)/(x+y))^2) = 1 := by
  field_simp [hs]
  linear_combination 4*(x+y)^2*h
end M15.Semantic504Batch9.G046
#print axioms M15.Semantic504Batch9.G046.checked
-- END G046
-- BEGIN G047
namespace M15.Semantic504Batch9.G047
/-- M15 eq:fermat-agnesi-genus: Genus determined by stated Riemann-Hurwitz count -/
theorem checked (g : ℤ) (h : 2*g-2 = -6+3*(3-1)) :
    g=1 := by
  omega
end M15.Semantic504Batch9.G047
#print axioms M15.Semantic504Batch9.G047.checked
-- END G047
-- BEGIN G048
namespace M15.Semantic504Batch9.G048
/-- M15 eq:catenoid-radius: Hyperbolic radius from imaginary characteristic continuation -/
theorem checked (a u : ℝ) :
    a*(1+2*(Real.sinh (u/2))^2)=a*Real.cosh u := by
  have hh : u=2*(u/2) := by ring
  conv_rhs => rw [hh,Real.cosh_two_mul]
  nlinarith [Real.cosh_sq_sub_sinh_sq (u/2),congrArg (fun z : ℝ => a*z) (Real.cosh_sq_sub_sinh_sq (u/2))]
end M15.Semantic504Batch9.G048
#print axioms M15.Semantic504Batch9.G048.checked
-- END G048
-- BEGIN G049
namespace M15.Semantic504Batch9.G049
/-- M15 eq:catenoid-eulerian-radius: Eulerian radius expression reduces to hyperbolic half-angle form -/
theorem checked (a u : ℝ) (hu : u ≠ 0) :
    a*(1+u^2/2*(2*Real.sinh (u/2)/u)^2)=a*(1+2*Real.sinh (u/2)^2) := by
  field_simp [hu] <;> ring
end M15.Semantic504Batch9.G049
#print axioms M15.Semantic504Batch9.G049.checked
-- END G049
-- BEGIN G050
namespace M15.Semantic504Batch9.G050
/-- M15 eq:catenoid-metric: Diagonal tangent metric entries -/
theorem checked (a u v : ℝ) :
    (a*Real.sinh u*Real.cos v)^2+(a*Real.sinh u*Real.sin v)^2+a^2 = a^2*Real.cosh u^2 ∧ (-(a*Real.cosh u*Real.sin v))^2+(a*Real.cosh u*Real.cos v)^2=a^2*Real.cosh u^2 := by
  constructor
  · linear_combination a^2*Real.sinh u^2*(Real.sin_sq_add_cos_sq v)-a^2*(Real.cosh_sq_sub_sinh_sq u)
  · linear_combination a^2*Real.cosh u^2*(Real.sin_sq_add_cos_sq v)
end M15.Semantic504Batch9.G050
#print axioms M15.Semantic504Batch9.G050.checked
-- END G050
-- BEGIN G051
namespace M15.Semantic504Batch9.G051
/-- M15 eq:kv-poles: Polar curvature from rational expression at cos² theta = 1 -/
theorem checked (M F : ℝ) (hM : M ≠ 0) :
    (1+F^2)^3/(4*M^2)*(1-3*F^2)/(1+F^2)^3=(1-3*F^2)/(4*M^2) := by
  have h : 1+F^2 ≠ 0 := by positivity
  field_simp [hM,h] <;> ring
end M15.Semantic504Batch9.G051
#print axioms M15.Semantic504Batch9.G051.checked
-- END G051
-- BEGIN G052
namespace M15.Semantic504Batch9.G052
/-- M15 eq:kv-radius: Horizon radius identity from Kerr relation -/
theorem checked (M r a F : ℝ) (hr : r ≠ 0) (hM : M ≠ 0) (ha : r^2+a^2=2*M*r) (hF : F=a/r) :
    r^2+a^2=4*M^2/(1+F^2) := by
  subst F
  have hh : 1+(a/r)^2 ≠ 0 := by positivity
  apply (eq_div_iff hh).2
  field_simp [hr]
  linear_combination (r^2+a^2+2*M*r)*ha
end M15.Semantic504Batch9.G052
#print axioms M15.Semantic504Batch9.G052.checked
-- END G052
-- BEGIN G053
namespace M15.Semantic504Batch9.G053
/-- M15 eq:eb-re-rho: Cotangent critical-angle simplification -/
theorem checked (m a th : ℝ) (ha : a ≠ 0) (hm : m ≠ 0) (h : Real.tan (th/2) = a/(2*m)) :
    th/2*(Real.tan (th/2))⁻¹=m*th/a := by
  rw [h]; field_simp [ha,hm] <;> ring
end M15.Semantic504Batch9.G053
#print axioms M15.Semantic504Batch9.G053.checked
-- END G053
-- BEGIN G054
namespace M15.Semantic504Batch9.G054
/-- M15 eq:eb-critical-arctan: Rescaling critical impact parameter to q=a/(2m) -/
theorem checked (m a : ℝ) (hm : 0 < m) (ha : a ≠ 0) :
    Real.sqrt (a^2+4*m^2)/(2*m)*Real.exp (2*m/a*Real.arctan (a/(2*m))) = Real.sqrt (1+(a/(2*m))^2)*Real.exp (Real.arctan (a/(2*m))/(a/(2*m))) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hh : a^2+4*m^2 = (2*m)^2*(1+(a/(2*m))^2) := by field_simp [hm0] <;> ring
  rw [hh,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ 2*m)]
  congr 1 <;> field_simp [hm0,ha] <;> ring
end M15.Semantic504Batch9.G054
#print axioms M15.Semantic504Batch9.G054.checked
-- END G054
-- BEGIN G056
namespace M15.Semantic504Batch9.G056
/-- M15 eq:modular-displacement-cosine: Cosine from squared modular endpoint ratio -/
theorem checked (z : ℂ) (hz : z ≠ 0) :
    ((2*z)^2-z^2)/((2*z)^2+z^2)=3/5 := by
  have h : (2*z)^2+z^2 ≠ 0 := by rw [show (2*z)^2+z^2=5*z^2 by ring]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G056
#print axioms M15.Semantic504Batch9.G056.checked
-- END G056
-- BEGIN G057
namespace M15.Semantic504Batch9.G057
/-- M15 eq:modular-displacement-sine: Sine from modular endpoint product -/
theorem checked (z : ℂ) (hz : z ≠ 0) :
    (2*z*(2*z))/((2*z)^2+z^2)=4/5 := by
  have h : (2*z)^2+z^2 ≠ 0 := by rw [show (2*z)^2+z^2=5*z^2 by ring]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G057
#print axioms M15.Semantic504Batch9.G057.checked
-- END G057
-- BEGIN G058
namespace M15.Semantic504Batch9.G058
/-- M15 eq:modular-displacement-coefficient: Normalized displacement square from modular points -/
theorem checked (z : ℂ) (h : z^2 = -1/2) :
    -(z^2+(2*z)^2)/4 = 5/8 := by
  linear_combination -5/4*h
end M15.Semantic504Batch9.G058
#print axioms M15.Semantic504Batch9.G058.checked
-- END G058
-- BEGIN G059
namespace M15.Semantic504Batch9.G059
/-- M15 eq:modular-displacement-Langle: Cosine identity from Dirichlet L-value square relation -/
theorem checked (L l : ℝ) (hl : l ≠ 0) (h : 5*L^2=4*l^2) :
    1-1/2*(L/l)^2 = 3/5 := by
  field_simp [hl]
  linear_combination -h
end M15.Semantic504Batch9.G059
#print axioms M15.Semantic504Batch9.G059.checked
-- END G059
-- BEGIN G060
namespace M15.Semantic504Batch9.G060
/-- M15 eq:meridional-radius: Radial curvature reciprocal -/
theorem checked (a p q : ℝ) (ha : a ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q/a)⁻¹=a/(p*q) := by
  field_simp [ha,hp,hq]
end M15.Semantic504Batch9.G060
#print axioms M15.Semantic504Batch9.G060.checked
-- END G060
-- BEGIN G061
namespace M15.Semantic504Batch9.G061
/-- M15 eq:eb-kg-em-difference: Pointwise scalar potential difference -/
theorem checked (D l x : ℝ) :
    (D+l*(l+1)/(1+x^2)+1/(1+x^2)^2)-(D+l*(l+1)/(1+x^2)) = 1/(1+x^2)^2 := by
  ring
end M15.Semantic504Batch9.G061
#print axioms M15.Semantic504Batch9.G061.checked
-- END G061
-- BEGIN G062
namespace M15.Semantic504Batch9.G062
/-- M15 eq:eb-em-static-p: Right hand side of static equation from p=D/f -/
theorem checked (f D : ℝ) (hf : f ≠ 0) (hD : D ≠ 0) :
    2*f/D*(D/f)=2 := by
  field_simp [hf,hD] <;> ring
end M15.Semantic504Batch9.G062
#print axioms M15.Semantic504Batch9.G062.checked
-- END G062
-- BEGIN G063
namespace M15.Semantic504Batch9.G063
/-- M15 eq:eb-em-raising-d: Polynomial-to-factored raising normalization -/
theorem checked (l mu : ℝ) (hl : l ≠ -1) :
    l*(l+2)*((l+1)^2+mu^2)/(l+1)^2=l*(l+2)*(1+mu^2/(l+1)^2) := by
  have h : l+1 ≠ 0 := by intro hh; apply hl; linarith
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G063
#print axioms M15.Semantic504Batch9.G063.checked
-- END G063
-- BEGIN G064
namespace M15.Semantic504Batch9.G064
/-- M15 eq:eb-conformal-scalar-difference: Conformal scalar difference using product second derivative -/
theorem checked (O Op Opp R Rp Rpp : ℝ) (hO : O ≠ 0) (hR : R ≠ 0) :
    (Opp*R+2*Op*Rp+O*Rpp)/(O*R)-Rpp/R=Opp/O+2*(Rp/R)*(Op/O) := by
  field_simp [hO,hR] <;> ring
end M15.Semantic504Batch9.G064
#print axioms M15.Semantic504Batch9.G064.checked
-- END G064
-- BEGIN G065
namespace M15.Semantic504Batch9.G065
/-- M15 eq:eb-em-projection: Threshold coefficient in terms of projection ratio -/
theorem checked (cR cC L : ℝ) (hr : cR ≠ 0) (hc : cC ≠ 0) (h : L=cC/cR) :
    2/(81*L^2)=2/81*(cR/cC)^2 := by
  rw [h]; field_simp [hr,hc] <;> ring
end M15.Semantic504Batch9.G065
#print axioms M15.Semantic504Batch9.G065.checked
-- END G065
-- BEGIN G067
namespace M15.Semantic504Batch9.G067
/-- M15 eq:eb-band-condition: Square-root prefactor of spectral condition number -/
theorem checked (c1 cL d : ℝ) (h1 : 0 ≤ c1) (hL : 0 < cL) (hd : 0 < d) :
    Real.sqrt (64*c1/cL)/d=8*Real.sqrt (c1/cL)/d := by
  rw [show 64*c1/cL=(64:ℝ)*(c1/cL) by ring,Real.sqrt_mul (by norm_num : 0 ≤ (64:ℝ))]; rw [show Real.sqrt (64:ℝ)=8 by rw [show (64:ℝ)=8^2 by norm_num,Real.sqrt_sq (by norm_num : 0 ≤ (8:ℝ))]]
end M15.Semantic504Batch9.G067
#print axioms M15.Semantic504Batch9.G067.checked
-- END G067
-- BEGIN G068
namespace M15.Semantic504Batch9.G068
/-- M15 eq:octant-agnesi-lipschitz: Agnesi value at half-argument and rational comparison -/
theorem checked  :
    1/(1+((1:ℝ)/2)^2)=4/5 ∧ (4/5:ℝ)=432/540 := by
  norm_num
end M15.Semantic504Batch9.G068
#print axioms M15.Semantic504Batch9.G068.checked
-- END G068
-- BEGIN G069
namespace M15.Semantic504Batch9.G069
/-- M15 eq:ultrastationary-gauge-intertwiner: Product-rule cancellation under gauge change -/
theorem checked (eta psi dp chi omega a : ℂ) :
    (Complex.I*omega*chi*eta)*psi+eta*dp-Complex.I*omega*(a+chi)*eta*psi = eta*(dp-Complex.I*omega*a*psi) := by
  ring
end M15.Semantic504Batch9.G069
#print axioms M15.Semantic504Batch9.G069.checked
-- END G069
-- BEGIN G070
namespace M15.Semantic504Batch9.G070
/-- M15 eq:ultrastationary-covariant-curvature: Gauge-covariant derivative commutator from commuting mixed derivatives -/
theorem checked (omega ai aj dij dji psi dpi dpj d2 : ℂ) :
    (d2-Complex.I*omega*dij*psi-Complex.I*omega*aj*dpi-Complex.I*omega*ai*dpj+(Complex.I*omega)^2*ai*aj*psi)-(d2-Complex.I*omega*dji*psi-Complex.I*omega*ai*dpj-Complex.I*omega*aj*dpi+(Complex.I*omega)^2*aj*ai*psi) = -Complex.I*omega*(dij-dji)*psi := by
  ring
end M15.Semantic504Batch9.G070
#print axioms M15.Semantic504Batch9.G070.checked
-- END G070
-- BEGIN G071
namespace M15.Semantic504Batch9.G071
/-- M15 eq:magnetic-kernel-sinc: Sinc normalization of imaginary kernel -/
theorem checked (k r : ℝ) (hk : k ≠ 0) (hr : r ≠ 0) :
    Real.sin (k*r)/(4*Real.pi*r)=k/(4*Real.pi)*(Real.sin (2*k*r/2)/(2*k*r/2)) := by
  have h : 2*k*r/2=k*r := by ring
  rw [h]; field_simp [hk,hr,Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch9.G071
#print axioms M15.Semantic504Batch9.G071.checked
-- END G071
-- BEGIN G072
namespace M15.Semantic504Batch9.G072
/-- M15 eq:ew-rsecond: Positivity of radial second derivative from convex h -/
theorem checked (a p h : ℝ) (ha : 0 < a) (hh : 0 < h) :
    0 < h/(a*(1+p^2)^2) := by
  positivity
end M15.Semantic504Batch9.G072
#print axioms M15.Semantic504Batch9.G072.checked
-- END G072
-- BEGIN G073
namespace M15.Semantic504Batch9.G073
/-- M15 eq:ew-areal: Areal-coordinate metric coefficient from slope -/
theorem checked (p : ℝ) (hp : p ≠ 0) :
    (1+p^2)/p^2=1+1/p^2 := by
  field_simp [hp] <;> ring
end M15.Semantic504Batch9.G073
#print axioms M15.Semantic504Batch9.G073.checked
-- END G073
-- BEGIN G074
namespace M15.Semantic504Batch9.G074
/-- M15 eq:ew-mass: Mass function from derivative-square relation -/
theorem checked (R p : ℝ) :
    R/2*(1-p^2/(1+p^2))=R/(2*(1+p^2)) := by
  have h : 1+p^2 ≠ 0 := by positivity
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G074
#print axioms M15.Semantic504Batch9.G074.checked
-- END G074
-- BEGIN G075
namespace M15.Semantic504Batch9.G075
/-- M15 eq:ew-scalar: Scalar trace of orthonormal Ricci entries -/
theorem checked (K V : ℝ) :
    0-2*V+(K-V)+(K-V)=2*K-4*V := by
  ring
end M15.Semantic504Batch9.G075
#print axioms M15.Semantic504Batch9.G075.checked
-- END G075
-- BEGIN G076
namespace M15.Semantic504Batch9.G076
/-- M15 eq:ew-fourth-index: Fourth derivative recovers integer hierarchy index -/
theorem checked (a n r4 : ℝ) (ha : a ≠ 0) (h : r4=(n-4)/a^3) :
    n=4+a^3*r4 := by
  rw [h]; field_simp [ha] <;> ring
end M15.Semantic504Batch9.G076
#print axioms M15.Semantic504Batch9.G076.checked
-- END G076
-- BEGIN G077
namespace M15.Semantic504Batch9.G077
/-- M15 eq:ew-box-scalar: Throat scalar second derivative normalization -/
theorem checked (a n : ℝ) (ha : a ≠ 0) :
    2*(2*(3-n)/a^4)=4*(3-n)/a^4 := by
  ring
end M15.Semantic504Batch9.G077
#print axioms M15.Semantic504Batch9.G077.checked
-- END G077
-- BEGIN G078
namespace M15.Semantic504Batch9.G078
/-- M15 eq:ew-rho: Time-time Einstein component from Ricci scalar -/
theorem checked (K V : ℝ) :
    0-(-1)*(2*K-4*V)/2=K-2*V := by
  ring
end M15.Semantic504Batch9.G078
#print axioms M15.Semantic504Batch9.G078.checked
-- END G078
-- BEGIN G079
namespace M15.Semantic504Batch9.G079
/-- M15 eq:ew-pr: Radial Einstein component -/
theorem checked (K V : ℝ) :
    -2*V-(2*K-4*V)/2 = -K := by
  ring
end M15.Semantic504Batch9.G079
#print axioms M15.Semantic504Batch9.G079.checked
-- END G079
-- BEGIN G080
namespace M15.Semantic504Batch9.G080
/-- M15 eq:ew-pt: Angular Einstein component -/
theorem checked (K V : ℝ) :
    K-V-(2*K-4*V)/2=V := by
  ring
end M15.Semantic504Batch9.G080
#print axioms M15.Semantic504Batch9.G080.checked
-- END G080
-- BEGIN G081
namespace M15.Semantic504Batch9.G081
/-- M15 eq:ew-phi-prime: Positive phantom derivative satisfies squared energy relation -/
theorem checked (M R rpp : ℝ) (hM : 0 ≤ M) (hR : 0 < R) (hr : 0 ≤ rpp) :
    (Real.sqrt (2*M^2*rpp/R))^2=2*M^2*rpp/R := by
  apply Real.sq_sqrt; positivity
end M15.Semantic504Batch9.G081
#print axioms M15.Semantic504Batch9.G081.checked
-- END G081
-- BEGIN G082
namespace M15.Semantic504Batch9.G082
/-- M15 eq:ew-N: Null-energy combination in radial variables -/
theorem checked (M R rp rpp : ℝ) (hR : R ≠ 0) :
    M^2*((1-rp^2)/R^2-rpp/R)=M^2*(1-rp^2-R*rpp)/R^2 := by
  field_simp [hR] <;> ring
end M15.Semantic504Batch9.G082
#print axioms M15.Semantic504Batch9.G082.checked
-- END G082
-- BEGIN G083
namespace M15.Semantic504Batch9.G083
/-- M15 eq:ew-test-potential: Nonnegative test potential from throat convexity -/
theorem checked (l R rpp mu : ℝ) (hl : 0 ≤ l) (hR : 0 < R) (hr : 0 ≤ rpp) :
    0 ≤ l*(l+1)/R^2+rpp/R+mu^2 := by
  positivity
end M15.Semantic504Batch9.G083
#print axioms M15.Semantic504Batch9.G083.checked
-- END G083
-- BEGIN G084
namespace M15.Semantic504Batch9.G084
/-- M15 eq:ew-law-A2: Quadratic V jet from quotient R second derivative over R -/
theorem checked (v : ℝ) :
    (12*v-4)-1=12*v-5 := by
  ring
end M15.Semantic504Batch9.G084
#print axioms M15.Semantic504Batch9.G084.checked
-- END G084
-- BEGIN G085
namespace M15.Semantic504Batch9.G085
/-- M15 eq:ew-law-A4: Fourth-order quotient coefficient relation -/
theorem checked (v m : ℝ) :
    (88-528*v+30*m+90*v^2)-7*(12*v-4)+6 = 122-612*v+30*m+90*v^2 := by
  ring
end M15.Semantic504Batch9.G085
#print axioms M15.Semantic504Batch9.G085.checked
-- END G085
-- BEGIN G086
namespace M15.Semantic504Batch9.G086
/-- M15 eq:ew-integrality-ode: Differentiation of integer power characteristic function -/
theorem checked (f : ℝ → ℝ) (x d : ℝ) (n : ℕ) (h : HasDerivAt f d x) :
    HasDerivAt (fun z => f z ^ (n+1)) ((n+1:ℝ)*f x^n*d) x := by
  convert h.pow (n+1) using 1 <;> simp
end M15.Semantic504Batch9.G086
#print axioms M15.Semantic504Batch9.G086.checked
-- END G086
-- BEGIN G088
namespace M15.Semantic504Batch9.G088
/-- M15 eq:ew-weak-C: Positive weak-field coefficient under nonzero parameters -/
theorem checked (k M a q n : ℝ) (hk : 0 < k) (hM : M ≠ 0) (ha : a ≠ 0) (hq : q ≠ 0) (hn : n ≠ 0) :
    0 < 16*k*M^2*a^2/(q^2*n^2) := by
  positivity
end M15.Semantic504Batch9.G088
#print axioms M15.Semantic504Batch9.G088.checked
-- END G088
-- BEGIN G089
namespace M15.Semantic504Batch9.G089
/-- M15 eq:ew-phi-ellis: Derivative of exact Ellis scalar profile -/
theorem checked (a M x : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.sqrt 2*M*Real.arctan (y/a)) (Real.sqrt 2*M*a/(a^2+x^2)) x := by
  have h := (Real.hasDerivAt_arctan (x/a)).comp x ((hasDerivAt_id x).div_const a)
  convert h.const_mul (Real.sqrt 2*M) using 1
  have hh : a^2+x^2 ≠ 0 := by positivity
  field_simp [ha,hh] <;> ring
end M15.Semantic504Batch9.G089
#print axioms M15.Semantic504Batch9.G089.checked
-- END G089
-- BEGIN G090
namespace M15.Semantic504Batch9.G090
/-- M15 eq:ew-jg-tidal-hsecond: Slope derivative combining logarithmic derivative of E -/
theorem checked (u E b bp Ep : ℝ) (h : u*Ep=2*b*E) :
    E*(1+b)+u*Ep*(1+b)+u*E*bp=E*((1+b)*(1+2*b)+u*bp) := by
  linear_combination (1+b)*h
end M15.Semantic504Batch9.G090
#print axioms M15.Semantic504Batch9.G090.checked
-- END G090
-- BEGIN G091
namespace M15.Semantic504Batch9.G091
/-- M15 eq:ew-jg-tidal-logp: Logarithmic slope derivative from h double derivative -/
theorem checked (u b bp E : ℝ) (hu : u ≠ 0) (hE : E ≠ 0) (hb : 1+b ≠ 0) :
    E*((1+b)*(1+2*b)+u*bp)/(u*E*(1+b))=(1+2*b)/u+bp/(1+b) := by
  field_simp [hu,hE,hb] <;> ring
end M15.Semantic504Batch9.G091
#print axioms M15.Semantic504Batch9.G091.checked
-- END G091
-- BEGIN G092
namespace M15.Semantic504Batch9.G092
/-- M15 eq:ew-kretschmann-rjet6: Sixth-order radius coefficient from moment jet -/
theorem checked (n : ℝ) :
    (88-528*(n/12)+30*(n/80+n*(n-1)/48)+90*(n/12)^2)/720=(5*n^2-177*n+352)/2880 := by
  ring
end M15.Semantic504Batch9.G092
#print axioms M15.Semantic504Batch9.G092.checked
-- END G092
-- BEGIN G093
namespace M15.Semantic504Batch9.G093
/-- M15 eq:ew-kretschmann-profile: Kretschmann scalar from radial and angular sectional curvatures -/
theorem checked (a h p q : ℝ) (ha : a ≠ 0) (hh : h ≠ 0) :
    8*(q/(a^2*h*(1+p^2)^2))^2+4*(1/(a^2*h^2*(1+p^2)))^2 = (8*q^2/(h^2*(1+p^2)^4)+4/(h^4*(1+p^2)^2))/a^4 := by
  have hp : 1+p^2 ≠ 0 := by positivity
  field_simp [ha,hh,hp] <;> ring
end M15.Semantic504Batch9.G093
#print axioms M15.Semantic504Batch9.G093.checked
-- END G093
-- BEGIN G094
namespace M15.Semantic504Batch9.G094
/-- M15 eq:ew-kretschmann-index: Second derivative normalization from curvature jet -/
theorem checked (a n : ℝ) (ha : a ≠ 0) :
    a^6*(2*(8*(n-7)/a^6))=16*(n-7) := by
  field_simp [ha] <;> ring
end M15.Semantic504Batch9.G094
#print axioms M15.Semantic504Batch9.G094.checked
-- END G094
-- BEGIN G095
namespace M15.Semantic504Batch9.G095
/-- M15 eq:ew-kretschmann-ratio-bound: Sharp rational bound 9/8 for logarithmic curvature ratio -/
theorem checked (b : ℝ) (hb : 0 ≤ b) :
    b*(b+3)/(1+b)^2 ≤ 9/8 := by
  have h : 0 < (1+b)^2 := by positivity
  apply (div_le_iff₀ h).2
  nlinarith [sq_nonneg (b-3)]
end M15.Semantic504Batch9.G095
#print axioms M15.Semantic504Batch9.G095.checked
-- END G095
-- BEGIN G096
namespace M15.Semantic504Batch9.G096
/-- M15 eq:ew-kretschmann-Plog: Logarithmic derivative of E times 1+y lambda -/
theorem checked (E y l lp : ℝ) (hE : E ≠ 0) (h : 1+y*l ≠ 0) :
    (E*l*(1+y*l)+E*(l+y*lp))/(E*(1+y*l))=l+(l+y*lp)/(1+y*l) := by
  field_simp [hE,h] <;> ring
end M15.Semantic504Batch9.G096
#print axioms M15.Semantic504Batch9.G096.checked
-- END G096
-- BEGIN G097
namespace M15.Semantic504Batch9.G097
/-- M15 eq:ew-kretschmann-bbound: Exact rational strict threshold in global curvature proof -/
theorem checked  :
    (4/3:ℚ)*(92/93+5/6*(92/93)^2)>54/25 := by
  norm_num
end M15.Semantic504Batch9.G097
#print axioms M15.Semantic504Batch9.G097.checked
-- END G097
-- BEGIN G099
namespace M15.Semantic504Batch9.G099
/-- M15 eq:ew-massive-ef: Eddington-Finkelstein radial metric transformation -/
theorem checked (F dv dr : ℝ) (h : F ≠ 0) :
    -F*(dv-dr/F)^2+dr^2/F = -F*dv^2+2*dv*dr := by
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G099
#print axioms M15.Semantic504Batch9.G099.checked
-- END G099
-- BEGIN G100
namespace M15.Semantic504Batch9.G100
/-- M15 eq:ew-massive-Kjet: Constant Kretschmann term from throat lapse jet -/
theorem checked (e f : ℝ) :
    (2*e)^2+8*f^2+4=4*e^2+8*f^2+4 := by
  ring
end M15.Semantic504Batch9.G100
#print axioms M15.Semantic504Batch9.G100.checked
-- END G100
-- BEGIN G102
namespace M15.Semantic504Batch9.G102
/-- M15 eq:ew-massive-N: Massive stress correction at zero radial slope -/
theorem checked (M P R q : ℝ) (hR : R ≠ 0) :
    P^2*((1-(1-2*M/R)*0)/R^2-(1-2*M/R)*q/R+M*q/R^2) = P^2*(1/R^2-q/R)+3*M*P^2*q/R^2 := by
  field_simp [hR] <;> ring
end M15.Semantic504Batch9.G102
#print axioms M15.Semantic504Batch9.G102.checked
-- END G102
-- BEGIN G104
namespace M15.Semantic504Batch9.G104
/-- M15 eq:cusp-metric-Xprime: Exact derivative of reconstruction X -/
theorem checked (a t : ℝ) (f : ℝ → ℝ) (d : ℝ) (h : HasDerivAt f d (2*t)) :
    HasDerivAt (fun x : ℝ => a*x*(1-f (2*x))) (a*(1-f (2*t))-2*a*t*d) t := by
  have hc := h.comp t ((hasDerivAt_id t).const_mul 2)
  have hh := ((hasDerivAt_id t).const_mul a).mul ((hasDerivAt_const t 1).sub hc)
  convert hh using 1 <;> simp [Function.comp_def,id] <;> ring
end M15.Semantic504Batch9.G104
#print axioms M15.Semantic504Batch9.G104.checked
-- END G104
-- BEGIN G105
namespace M15.Semantic504Batch9.G105
/-- M15 eq:cusp-metric-Yprime: Exact derivative of reconstruction Y -/
theorem checked (a t : ℝ) (f : ℝ → ℝ) (d : ℝ) (h : HasDerivAt f d t) :
    HasDerivAt (fun x : ℝ => a/2*x^2*f x^2) (a*t*f t^2+a*t^2*f t*d) t := by
  have hh := (((hasDerivAt_id t).pow 2).const_mul (a/2)).mul (h.pow 2)
  convert hh using 1 <;> simp [id] <;> ring
end M15.Semantic504Batch9.G105
#print axioms M15.Semantic504Batch9.G105.checked
-- END G105
-- BEGIN G106
namespace M15.Semantic504Batch9.G106
/-- M15 eq:inverse-Xsmall: Uniform reconstruction X estimate from Fourier difference bound -/
theorem checked (a t T r : ℝ) (N : ℕ) (ha : 0 ≤ a) (ht : |t| ≤ T) (hr : 0 ≤ r) (f g : ℝ) (h : |f-g| ≤ 2*r^N) :
    |a*t*(1-f)-a*t*(1-g)| ≤ 2*a*T*r^N := by
  rw [show a*t*(1-f)-a*t*(1-g)=-(a*t*(f-g)) by ring,abs_neg,abs_mul,abs_mul,abs_of_nonneg ha]
  have hT : 0 ≤ T := le_trans (abs_nonneg _) ht
  calc
    a * |t| * |f-g| ≤ a*T*(2*r^N) := mul_le_mul (mul_le_mul_of_nonneg_left ht ha) h (abs_nonneg _) (by positivity)
    _ = 2*a*T*r^N := by ring
end M15.Semantic504Batch9.G106
#print axioms M15.Semantic504Batch9.G106.checked
-- END G106
-- BEGIN G107
namespace M15.Semantic504Batch9.G107
/-- M15 eq:inverse-Ysmall: Uniform Y error using bounded characteristic functions and Fourier gap -/
theorem checked (a t T f g d : ℝ) (ha : 0 ≤ a) (ht : t^2 ≤ T^2) (hf : |f| ≤ 1) (hg : |g| ≤ 1) (hd : 0 ≤ d) (h : |f-g| ≤ 2*d) :
    |a/2*t^2*f^2-a/2*t^2*g^2| ≤ 2*a*T^2*d := by
  rw [show a/2*t^2*f^2-a/2*t^2*g^2 = a/2*t^2*(f-g)*(f+g) by ring,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a/2),abs_of_nonneg (sq_nonneg t)]
  have hfg : |f+g| ≤ 2 := by linarith [abs_add_le f g]
  calc
    a/2*t^2 * |f-g| * |f+g| ≤ a/2*T^2*(2*d)*2 := by gcongr
    _ = 2*a*T^2*d := by ring
end M15.Semantic504Batch9.G107
#print axioms M15.Semantic504Batch9.G107.checked
-- END G107
-- BEGIN G108
namespace M15.Semantic504Batch9.G108
/-- M15 eq:arcsine-prediff: Derivative of pre-Schwarzian rational expression on real slice -/
theorem checked (x : ℝ) (h : -1 < x) (hx : x < 1) :
    HasDerivAt (fun z : ℝ => z/(1-z^2)) ((1+x^2)/(1-x^2)^2) x := by
  have hn : 1-x^2 ≠ 0 := by nlinarith
  have hh := (hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)) hn
  convert hh using 1 <;> simp [id] <;> ring
end M15.Semantic504Batch9.G108
#print axioms M15.Semantic504Batch9.G108.checked
-- END G108
-- BEGIN G109
namespace M15.Semantic504Batch9.G109
/-- M15 eq:arcsine-schwarzian: Schwarzian from pre-Schwarzian and its derivative -/
theorem checked (z : ℂ) (h : 1-z^2 ≠ 0) :
    (1+z^2)/(1-z^2)^2-1/2*(z/(1-z^2))^2=(2+z^2)/(2*(1-z^2)^2) := by
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G109
#print axioms M15.Semantic504Batch9.G109.checked
-- END G109
-- BEGIN G110
namespace M15.Semantic504Batch9.G110
/-- M15 eq:arcsine-schwarzian-est: Exact constants in Schwarzian estimate -/
theorem checked  :
    (1/4:ℚ)*(17/8)*(16/25)=17/50 := by
  norm_num
end M15.Semantic504Batch9.G110
#print axioms M15.Semantic504Batch9.G110.checked
-- END G110
-- BEGIN G111
namespace M15.Semantic504Batch9.G111
/-- M15 eq:uniform-arcsine-W2: Dirichlet value form of Wasserstein squared result -/
theorem checked (L : ℝ) (hL : L^2=Real.pi^2/8) :
    5/6-8/Real.pi^2 = 5/6-1/L^2 := by
  rw [hL]; field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch9.G111
#print axioms M15.Semantic504Batch9.G111.checked
-- END G111
-- BEGIN G112
namespace M15.Semantic504Batch9.G112
/-- M15 eq:transport-W1-spectral: Green imaginary part normalization at distance pi -/
theorem checked  :
    (2/Real.pi)-(1/2)=8*Real.pi*(1/(4*Real.pi^2))-1/2 := by
  field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch9.G112
#print axioms M15.Semantic504Batch9.G112.checked
-- END G112
-- BEGIN G113
namespace M15.Semantic504Batch9.G113
/-- M15 eq:transport-W2-spectral: Wasserstein square from Green spectral amplitude -/
theorem checked (q G : ℝ) (h : q=8*Real.pi*G) :
    5/6-2*q^2=5/6-128*Real.pi^2*G^2 := by
  rw [h]; ring
end M15.Semantic504Batch9.G113
#print axioms M15.Semantic504Batch9.G113.checked
-- END G113
-- BEGIN G114
namespace M15.Semantic504Batch9.G114
/-- M15 eq:transport-limacon-coefficient: Limacon coefficient from Eulerian value -/
theorem checked (q : ℝ) (h : q=2/Real.pi) :
    (1-q)/2=1/2-1/Real.pi := by
  rw [h]; ring
end M15.Semantic504Batch9.G114
#print axioms M15.Semantic504Batch9.G114.checked
-- END G114
-- BEGIN G115
namespace M15.Semantic504Batch9.G115
/-- M15 eq:transport-W1-limacon: Wasserstein W1 in limacon parameter -/
theorem checked (q a : ℝ) (h : a=(1-q)/2) :
    q-1/2=1/2-2*a := by
  rw [h]; ring
end M15.Semantic504Batch9.G115
#print axioms M15.Semantic504Batch9.G115.checked
-- END G115
-- BEGIN G116
namespace M15.Semantic504Batch9.G116
/-- M15 eq:transport-W2-limacon: Wasserstein W2 squared in limacon parameter -/
theorem checked (q a : ℝ) (h : a=(1-q)/2) :
    5/6-2*q^2=5/6-2*(1-2*a)^2 := by
  rw [h]; ring
end M15.Semantic504Batch9.G116
#print axioms M15.Semantic504Batch9.G116.checked
-- END G116
-- BEGIN G117
namespace M15.Semantic504Batch9.G117
/-- M15 eq:transport-eulerian-factor: Reciprocal L-square and Eulerian factor -/
theorem checked (L q : ℝ) (hL : L^2=Real.pi^2/8) (hq : q=2/Real.pi) :
    1/L^2=2*q^2 := by
  rw [hL,hq]; field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch9.G117
#print axioms M15.Semantic504Batch9.G117.checked
-- END G117
-- BEGIN G118
namespace M15.Semantic504Batch9.G118
/-- M15 eq:transport-L5: Principal-character Euler factor at exponent 3 -/
theorem checked (z : ℝ) :
    (1-1/(5:ℝ)^3)*z=124/125*z := by
  ring
end M15.Semantic504Batch9.G118
#print axioms M15.Semantic504Batch9.G118.checked
-- END G118
-- BEGIN G119
namespace M15.Semantic504Batch9.G119
/-- M15 eq:transport-zeta-limacon: Zeta difference expressed through limacon coefficient -/
theorem checked (z a : ℝ) (h : a=1/2-1/Real.pi) :
    62/75*z-8/Real.pi^2=62/75*z-2*(1-2*a)^2 := by
  rw [h]; field_simp [Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch9.G119
#print axioms M15.Semantic504Batch9.G119.checked
-- END G119
-- BEGIN G120
namespace M15.Semantic504Batch9.G120
/-- M15 eq:transport-zeta-W2-relation: Difference from W2 squared as shifted L-value -/
theorem checked (L Q : ℝ) :
    5/6*L-Q=(5/6-Q)+5/6*(L-1) := by
  ring
end M15.Semantic504Batch9.G120
#print axioms M15.Semantic504Batch9.G120.checked
-- END G120
-- BEGIN G121
namespace M15.Semantic504Batch9.G121
/-- M15 eq:transport-wormhole-arithmetic: Wormhole arithmetic factor in transport square -/
theorem checked (D ell : ℝ) (hD : D ≠ 1) (h2 : D ≠ 2) (h : ell^2=Real.pi^2*2*(D-2)/(D-1)) :
    5/6-16*(D-2)/((D-1)*ell^2)=5/6-8/Real.pi^2 := by
  have h1 : D-1 ≠ 0 := sub_ne_zero.mpr hD
  have h3 : D-2 ≠ 0 := sub_ne_zero.mpr h2
  rw [h]; field_simp [h1,h3,Real.pi_ne_zero] <;> ring
end M15.Semantic504Batch9.G121
#print axioms M15.Semantic504Batch9.G121.checked
-- END G121
-- BEGIN G122
namespace M15.Semantic504Batch9.G122
/-- M15 eq:cat-bridge: Catalan generating value at 1/20 -/
theorem checked  :
    (Real.sqrt (1-4*(1/20:ℝ)))⁻¹=Real.sqrt 5/2 := by
  have h : Real.sqrt (1-4*(1/20:ℝ)) = 2/Real.sqrt 5 := by
    have hs := Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)
    have hp : 0 < Real.sqrt 5 := by positivity
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num : 0 ≤ 1-4*(1/20:ℝ))]
    field_simp [ne_of_gt hp] <;> nlinarith
  rw [h]; have hp : Real.sqrt 5 ≠ 0 := by positivity
  field_simp [hp]
end M15.Semantic504Batch9.G122
#print axioms M15.Semantic504Batch9.G122.checked
-- END G122
-- BEGIN G123
namespace M15.Semantic504Batch9.G123
/-- M15 eq:cat-operator-differentiation: Scalar rational simplification of Euler differential resolvent -/
theorem checked (x T : ℝ) (h : 1-x*T ≠ 0) :
    x*T/(1-x*T)^2+2*x^2*T^2/(1-x*T)^3=x*T*(1+x*T)/(1-x*T)^3 := by
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G123
#print axioms M15.Semantic504Batch9.G123.checked
-- END G123
-- BEGIN G125
namespace M15.Semantic504Batch9.G125
/-- M15 eq:solid-angle-modular-moment-pair: Even powers of product of modular points -/
theorem checked (z w : ℂ) (m : ℕ) (h : z*w = -1) :
    (z*w)^(2*m)=1 := by
  rw [h,pow_mul]; norm_num
end M15.Semantic504Batch9.G125
#print axioms M15.Semantic504Batch9.G125.checked
-- END G125
-- BEGIN G126
namespace M15.Semantic504Batch9.G126
/-- M15 eq:ridge-quartic-difference-new: Quartic regularization difference polynomial factorization -/
theorem checked (t : ℝ) :
    (3-8*t+6*t^2-t^4)/8 = (1-t)^3*(t+3)/8 := by
  ring
end M15.Semantic504Batch9.G126
#print axioms M15.Semantic504Batch9.G126.checked
-- END G126
-- BEGIN G127
namespace M15.Semantic504Batch9.G127
/-- M15 eq:ridge-hertz-new: Frequency scaling after substituting circular throat area -/
theorem checked (a c nu : ℝ) (ha : 0 < a) :
    c*nu/(2*Real.sqrt (Real.pi*(Real.pi*a^2))) = c*nu/(2*Real.pi*a) := by
  rw [show Real.pi*(Real.pi*a^2)=(Real.pi*a)^2 by ring,Real.sqrt_sq (by positivity : 0 ≤ Real.pi*a)]
  ring
end M15.Semantic504Batch9.G127
#print axioms M15.Semantic504Batch9.G127.checked
-- END G127
-- BEGIN G128
namespace M15.Semantic504Batch9.G128
/-- M15 eq:ridge-disk-upper-new: Exact rational upper bound for fifth eigenvalue estimate -/
theorem checked  :
    (53/2:ℚ)*(61/25)/((13/20)*(314159/100000)) < 31665/1000 := by
  norm_num
end M15.Semantic504Batch9.G128
#print axioms M15.Semantic504Batch9.G128.checked
-- END G128
-- BEGIN G129
namespace M15.Semantic504Batch9.G129
/-- M15 eq:ridge-disk-lower-new: Exact rational lower bound constant -/
theorem checked  :
    40*(119/50:ℚ)/((47/50)*(3927/1250))=50000/1551 := by
  norm_num
end M15.Semantic504Batch9.G129
#print axioms M15.Semantic504Batch9.G129.checked
-- END G129
-- BEGIN G130
namespace M15.Semantic504Batch9.G130
/-- M15 eq:ridge-lambda7-new: Strict seventh eigenvalue numeric threshold from rational bound -/
theorem checked  :
    (50000/1551:ℚ)>32237/1000 := by
  norm_num
end M15.Semantic504Batch9.G130
#print axioms M15.Semantic504Batch9.G130.checked
-- END G130
-- BEGIN G131
namespace M15.Semantic504Batch9.G131
/-- M15 eq:ridge-quartic-coeff-new: Strict positivity of quartic exponent coefficient -/
theorem checked (k r : ℝ) (hk : 0 < k) (hr : r ≠ 0) (hh : Real.pi+2*Real.arctan k ≠ 0) :
    0 < 2*Real.pi*k/((Real.pi+2*Real.arctan k)^2*(1+k^2))*(25*r^2*Real.pi^4/464) := by
  positivity
end M15.Semantic504Batch9.G131
#print axioms M15.Semantic504Batch9.G131.checked
-- END G131
-- BEGIN G132
namespace M15.Semantic504Batch9.G132
/-- M15 eq:sabin-intrinsic-equation: Combines radial geometric potential contributions -/
theorem checked (b s : ℝ) (hb : b ≠ 0) :
    -(b^2/(b^2+s^2)^2)/2+(s^2/(b^2+s^2)^2)/4=-(2*b^2-s^2)/(4*(b^2+s^2)^2) := by
  have hs : b^2+s^2 ≠ 0 := by positivity
  field_simp [hs] <;> ring
end M15.Semantic504Batch9.G132
#print axioms M15.Semantic504Batch9.G132.checked
-- END G132
-- BEGIN G133
namespace M15.Semantic504Batch9.G133
/-- M15 eq:sabin-intrinsic-potential: Intrinsic potential in Agnesi variable s/b -/
theorem checked (b s m : ℝ) (hb : b ≠ 0) :
    m^2/(b^2+s^2)+(2*b^2-s^2)/(4*(b^2+s^2)^2)=m^2/b^2*(1/(1+(s/b)^2))+(2-(s/b)^2)/(4*b^2)*(1/(1+(s/b)^2))^2 := by
  have h : b^2+s^2 ≠ 0 := by positivity
  have hh : 1+(s/b)^2 ≠ 0 := by positivity
  field_simp [hb,h,hh] <;> ring
end M15.Semantic504Batch9.G133
#print axioms M15.Semantic504Batch9.G133.checked
-- END G133
-- BEGIN G134
namespace M15.Semantic504Batch9.G134
/-- M15 eq:m15-ridge-reg-c4: Second-derivative matching of even quartic regularization -/
theorem checked (d fp fpp : ℝ) (hd : d ≠ 0) :
    2*(-fp/(2*d)-2*((fpp+fp/d)/(8*d^2))*d^2)+12*((fpp+fp/d)/(8*d^2))*d^2=fpp := by
  field_simp [hd] <;> ring
end M15.Semantic504Batch9.G134
#print axioms M15.Semantic504Batch9.G134.checked
-- END G134
-- BEGIN G135
namespace M15.Semantic504Batch9.G135
/-- M15 eq:m15-ridge-reg-c2: First-derivative matching with inward coordinate -/
theorem checked (d fp c4 : ℝ) (hd : d ≠ 0) :
    2*(-fp/(2*d)-2*c4*d^2)*d+4*c4*d^3=-fp := by
  field_simp [hd] <;> ring
end M15.Semantic504Batch9.G135
#print axioms M15.Semantic504Batch9.G135.checked
-- END G135
-- BEGIN G136
namespace M15.Semantic504Batch9.G136
/-- M15 eq:m15-ridge-reg-c0: Value matching at regularization boundary -/
theorem checked (f c2 c4 d : ℝ) :
    (f-c2*d^2-c4*d^4)+c2*d^2+c4*d^4=f := by
  ring
end M15.Semantic504Batch9.G136
#print axioms M15.Semantic504Batch9.G136.checked
-- END G136
-- BEGIN G137
namespace M15.Semantic504Batch9.G137
/-- M15 eq:grav-antipodal-eight-sevenths: Exact 8/7 from modular point sixth power -/
theorem checked (z : ℂ) (hz : z^2=-1/2) :
    1/(1+z^6)=8/7 := by
  rw [show z^6=(z^2)^3 by ring,hz]; norm_num
end M15.Semantic504Batch9.G137
#print axioms M15.Semantic504Batch9.G137.checked
-- END G137
-- BEGIN G138
namespace M15.Semantic504Batch9.G138
/-- M15 eq:grav-eucl-tensor-factor: Tensor factorization expanded on second-order scalar jet -/
theorem checked (a ap app f fp fpp k : ℝ) (ha : a ≠ 0) :
    -fpp+(app*a-ap^2)/a^2*f+ap/a*fp-ap/a*(fp-ap/a*f)+k^2*f = -fpp+(app/a+k^2)*f := by
  field_simp [ha] <;> ring
end M15.Semantic504Batch9.G138
#print axioms M15.Semantic504Batch9.G138.checked
-- END G138
-- BEGIN G140
namespace M15.Semantic504Batch9.G140
/-- M15 eq:grav-nonstatic-riccati1: First coefficient from Riccati matching -/
theorem checked (p v : ℝ) (h : 2*p=v) :
    p=v/2 := by
  linarith
end M15.Semantic504Batch9.G140
#print axioms M15.Semantic504Batch9.G140.checked
-- END G140
-- BEGIN G141
namespace M15.Semantic504Batch9.G141
/-- M15 eq:grav-antipodal-Hprime: Differentiated Friedmann constraint numerator -/
theorem checked (x z H : ℝ) :
    -(2*x*H-4*z*H)/2=H*(-x+2*z) := by
  ring
end M15.Semantic504Batch9.G141
#print axioms M15.Semantic504Batch9.G141.checked
-- END G141
-- BEGIN G142
namespace M15.Semantic504Batch9.G142
/-- M15 eq:ph-Q: Characteristic polynomial of off-diagonal Dirac symbol -/
theorem checked (u v lam : ℂ) :
    Matrix.det (!![-lam,u;v,-lam] : Matrix (Fin 2) (Fin 2) ℂ)=lam^2-u*v := by
  simp [Matrix.det_fin_two]; ring
end M15.Semantic504Batch9.G142
#print axioms M15.Semantic504Batch9.G142.checked
-- END G142
-- BEGIN G143
namespace M15.Semantic504Batch9.G143
/-- M15 eq:ph-right: Right eigenvector components for off-diagonal symbol -/
theorem checked (u v lam : ℂ) (h : lam^2=u*v) (hl : lam ≠ 0) :
    u*(1:ℂ)=lam*(u/lam) ∧ v*(u/lam)=lam := by
  constructor
  · field_simp [hl]
  · field_simp [hl]; linear_combination -h
end M15.Semantic504Batch9.G143
#print axioms M15.Semantic504Batch9.G143.checked
-- END G143
-- BEGIN G145
namespace M15.Semantic504Batch9.G145
/-- M15 eq:ph-EP-mono: Squared exceptional-point monodromy matrix -/
theorem checked  :
    ((!![0,Complex.I;Complex.I,0] : Matrix (Fin 2) (Fin 2) ℂ)^2) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two,Complex.I_mul_I,Matrix.one_apply]
end M15.Semantic504Batch9.G145
#print axioms M15.Semantic504Batch9.G145.checked
-- END G145
-- BEGIN G146
namespace M15.Semantic504Batch9.G146
/-- M15 eq:ph-hypmetric: Unit determinant of hyperbolic metric matrix -/
theorem checked (x y : ℝ) (hy : y ≠ 0) :
    Matrix.det (!![1/y,x/y;x/y,(x^2+y^2)/y] : Matrix (Fin 2) (Fin 2) ℝ)=1 := by
  simp [Matrix.det_fin_two]; field_simp [hy] <;> ring
end M15.Semantic504Batch9.G146
#print axioms M15.Semantic504Batch9.G146.checked
-- END G146
-- BEGIN G147
namespace M15.Semantic504Batch9.G147
/-- M15 eq:ph-golden-circle: Circle equation for trigonometric parametrization -/
theorem checked (t : ℝ) :
    (Real.sqrt 5/2*Real.cos t)^2+(3/2+Real.sqrt 5/2*Real.sin t-3/2)^2=5/4 := by
  have h := Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)
  have ht := Real.sin_sq_add_cos_sq t
  linear_combination (Real.sqrt 5)^2/4*ht+1/4*h
end M15.Semantic504Batch9.G147
#print axioms M15.Semantic504Batch9.G147.checked
-- END G147
-- BEGIN G148
namespace M15.Semantic504Batch9.G148
/-- M15 eq:ph-dyn-golden-ratio: Hyperbolic charge-speed ratio in terms of L0 -/
theorem checked (L : ℝ) (h : L=2/Real.sqrt 5) :
    12/Real.sqrt 5=6*L := by
  rw [h]; ring
end M15.Semantic504Batch9.G148
#print axioms M15.Semantic504Batch9.G148.checked
-- END G148
-- BEGIN G149
namespace M15.Semantic504Batch9.G149
/-- M15 eq:ph-dyn-hol: Holonomy phase is half hyperbolic disk area -/
theorem checked (k : ℝ) :
    (2*Real.pi*(k/Real.sqrt (k^2-1)-1))/2=Real.pi*(k/Real.sqrt (k^2-1)-1) := by
  ring
end M15.Semantic504Batch9.G149
#print axioms M15.Semantic504Batch9.G149.checked
-- END G149
-- BEGIN G150
namespace M15.Semantic504Batch9.G150
/-- M15 eq:ph-shell-area: Hyperbolic disk area at arithmetic trace shell -/
theorem checked (m r : ℝ) (h : Real.cosh r=m/2) :
    2*Real.pi*(Real.cosh r-1)=Real.pi*(m-2) := by
  rw [h]; ring
end M15.Semantic504Batch9.G150
#print axioms M15.Semantic504Batch9.G150.checked
-- END G150
-- BEGIN G151
namespace M15.Semantic504Batch9.G151
/-- M15 eq:ph-shell-four: Classifies all positive integral symmetric determinant-one trace-three matrices -/
theorem checked (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (ht : a+d=3) (hdet : a*d-b^2=1) :
    (a=1 ∧ d=2 ∨ a=2 ∧ d=1) ∧ (b=1 ∨ b=-1) := by
  have had : (a=1 ∧ d=2) ∨ (a=2 ∧ d=1) := by omega
  refine ⟨had,?_⟩
  have hb : b^2=1 := by rcases had with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
  have hp : (b-1)*(b+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with h|h <;> omega
end M15.Semantic504Batch9.G151
#print axioms M15.Semantic504Batch9.G151.checked
-- END G151
-- BEGIN G152
namespace M15.Semantic504Batch9.G152
/-- M15 eq:ph-shell-spec: Characteristic roots of trace-three determinant-one shell -/
theorem checked (p : ℝ) (hp : p^2=p+1) (hn : p ≠ 0) :
    (p^2)^2-3*p^2+1=0 ∧ (1/p^2)^2-3*(1/p^2)+1=0 := by
  have hh : p^4-3*p^2+1=0 := by linear_combination (p^2+p-1)*hp
  constructor
  · convert hh using 1 <;> ring
  · field_simp [hn]; nlinarith
end M15.Semantic504Batch9.G152
#print axioms M15.Semantic504Batch9.G152.checked
-- END G152
-- BEGIN G153
namespace M15.Semantic504Batch9.G153
/-- M15 eq:ph-edge-real-bracket1: First Pauli commutator of normalized generators -/
theorem checked  :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1/2,0;0,-1/2]; let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0,-Complex.I/2;Complex.I/2,0]; let J : Matrix (Fin 2) (Fin 2) ℂ := !![0,Complex.I/2;Complex.I/2,0]; X*Y-Y*X=-J := by
  dsimp; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring
end M15.Semantic504Batch9.G153
#print axioms M15.Semantic504Batch9.G153.checked
-- END G153
-- BEGIN G154
namespace M15.Semantic504Batch9.G154
/-- M15 eq:ph-edge-real-bracket2: Second Pauli commutator of normalized generators -/
theorem checked  :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1/2,0;0,-1/2]; let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0,-Complex.I/2;Complex.I/2,0]; let J : Matrix (Fin 2) (Fin 2) ℂ := !![0,Complex.I/2;Complex.I/2,0]; J*X-X*J=Y := by
  dsimp; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring
end M15.Semantic504Batch9.G154
#print axioms M15.Semantic504Batch9.G154.checked
-- END G154
-- BEGIN G155
namespace M15.Semantic504Batch9.G155
/-- M15 eq:ph-edge-real-bracket3: Third Pauli commutator of normalized generators -/
theorem checked  :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1/2,0;0,-1/2]; let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0,-Complex.I/2;Complex.I/2,0]; let J : Matrix (Fin 2) (Fin 2) ℂ := !![0,Complex.I/2;Complex.I/2,0]; J*Y-Y*J=-X := by
  dsimp; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,div_mul_div_comm,Complex.I_mul_I] <;> ring_nf <;> simp [Complex.I_sq]
end M15.Semantic504Batch9.G155
#print axioms M15.Semantic504Batch9.G155.checked
-- END G155
-- BEGIN G156
namespace M15.Semantic504Batch9.G156
/-- M15 eq:ph-edge-full-bracket: Noncommutative commutator from anticommutation and scalar centrality -/
theorem checked {R : Type*} [Ring R] (A S i : R) (hi : A*i=i*A) (h : A*S=-(S*A)) :
    A*(i*S*A)-(i*S*A)*A=-(i*S*(A*A))-(i*S*(A*A)) := by
  calc
    A*(i*S*A)-(i*S*A)*A = ((A*i)*S)*A-((i*S)*A)*A := by simp only [mul_assoc]
    _ = i*((A*S)*A)-i*(S*(A*A)) := by rw [hi]; simp only [mul_assoc]
    _ = _ := by rw [h]; simp only [neg_mul,mul_neg,mul_assoc]
end M15.Semantic504Batch9.G156
#print axioms M15.Semantic504Batch9.G156.checked
-- END G156
-- BEGIN G157
namespace M15.Semantic504Batch9.G157
/-- M15 eq:ph-match: Quarter-turn congruence swaps diagonal metric entries -/
theorem checked (x y : ℂ) :
    (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℂ).transpose * (!![x,0;0,y] : Matrix (Fin 2) (Fin 2) ℂ) * (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) = !![y,0;0,x] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
end M15.Semantic504Batch9.G157
#print axioms M15.Semantic504Batch9.G157.checked
-- END G157
-- BEGIN G158
namespace M15.Semantic504Batch9.G158
/-- M15 eq:ph-dyn-throat: Negative radial energy criterion equivalence -/
theorem checked (Q v q I : ℝ) :
    v^2+q^2/I-Q^2 < 0 ↔ Q^2>v^2+q^2/I := by
  constructor <;> intro h <;> linarith
end M15.Semantic504Batch9.G158
#print axioms M15.Semantic504Batch9.G158.checked
-- END G158
-- BEGIN G159
namespace M15.Semantic504Batch9.G159
/-- M15 eq:ph-axion-circuit-square-throat: Explicit integral matrix inverse product -/
theorem checked  :
    ((!![2,1;1,1] : Matrix (Fin 2) (Fin 2) ℤ)*(!![1,-1;-1,2] : Matrix (Fin 2) (Fin 2) ℤ))=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
end M15.Semantic504Batch9.G159
#print axioms M15.Semantic504Batch9.G159.checked
-- END G159
-- BEGIN G160
namespace M15.Semantic504Batch9.G160
/-- M15 eq:ph-susp-chord: Hyperbolic chord formula from cosine law -/
theorem checked (r f : ℝ) :
    Real.cosh r^2-Real.sinh r^2*Real.cos (2*Real.pi*f)-1=2*Real.sinh r^2*Real.sin (Real.pi*f)^2 := by
  rw [show 2*Real.pi*f=2*(Real.pi*f) by ring, Real.cos_two_mul]
  linear_combination Real.cosh_sq_sub_sinh_sq r-2*Real.sinh r^2*Real.sin_sq_add_cos_sq (Real.pi*f)
end M15.Semantic504Batch9.G160
#print axioms M15.Semantic504Batch9.G160.checked
-- END G160
-- BEGIN G162
namespace M15.Semantic504Batch9.G162
/-- M15 eq:m15-action-flux: Flux-square coefficient for exponent n=D-2 -/
theorem checked (D a : ℝ) (n : ℕ) (X : ℝ) :
    ((D-2)*a^n)^2*X=(D-2)^2*a^(2*n)*X := by
  rw [pow_mul]; ring
end M15.Semantic504Batch9.G162
#print axioms M15.Semantic504Batch9.G162.checked
-- END G162
-- BEGIN G164
namespace M15.Semantic504Batch9.G164
/-- M15 eq:m15-action-density: On-shell action density cancellation via scalar curvature -/
theorem checked (R v q Q a : ℝ) (n : ℕ) (ha : a ≠ 0) (h : R=(v^2+q^2/16-Q^2)/(2*a^n)) :
    -R+(v^2+q^2/16+Q^2)/(2*a^n)=Q^2/a^n := by
  rw [h]; field_simp [ha] <;> ring
end M15.Semantic504Batch9.G164
#print axioms M15.Semantic504Batch9.G164.checked
-- END G164
-- BEGIN G166
namespace M15.Semantic504Batch9.G166
/-- M15 eq:jc-lipschitz: Reverse triangle inequality for distance to fixed point -/
theorem checked {X : Type*} [MetricSpace X] (p x y : X) :
    |dist p x-dist p y| ≤ dist x y := by
  rw [abs_sub_le_iff]; constructor
  · linarith [dist_triangle p y x,dist_comm y x]
  · linarith [dist_triangle p x y]
end M15.Semantic504Batch9.G166
#print axioms M15.Semantic504Batch9.G166.checked
-- END G166
-- BEGIN G167
namespace M15.Semantic504Batch9.G167
/-- M15 eq:jc-height: Stereographic unit circle identity for height and radius -/
theorem checked (x : ℝ) :
    (2*x/(1+x^2))^2+((1-x^2)/(1+x^2))^2=1 := by
  have h : 1+x^2 ≠ 0 := by positivity
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G167
#print axioms M15.Semantic504Batch9.G167.checked
-- END G167
-- BEGIN G168
namespace M15.Semantic504Batch9.G168
/-- M15 eq:jc-radius: Radius equals twice centred Agnesi profile -/
theorem checked (x : ℝ) :
    (1-x^2)/(1+x^2)=2*(1/(1+x^2)-1/2) := by
  have h : 1+x^2 ≠ 0 := by positivity
  field_simp [h] <;> ring
end M15.Semantic504Batch9.G168
#print axioms M15.Semantic504Batch9.G168.checked
-- END G168
-- BEGIN G169
namespace M15.Semantic504Batch9.G169
/-- M15 eq:grav-transit-tail-lower: Exact rational tail threshold 2.6176 -/
theorem checked  :
    (1/(23/100)+88*(1/12-(23/100)^2/720))/(4*(1+23/200)) > (26176/10000:ℚ) := by
  norm_num
end M15.Semantic504Batch9.G169
#print axioms M15.Semantic504Batch9.G169.checked
-- END G169
-- BEGIN G170
namespace M15.Semantic504Batch9.G170
/-- M15 eq:grav-transit-enclosure-e: Rationalizes cancellation-sensitive enclosure integrand -/
theorem checked (p : ℝ) (hp : 0 ≤ p) :
    Real.sqrt (1+p^2)-p=1/(Real.sqrt (1+p^2)+p) := by
  have h : Real.sqrt (1+p^2)+p ≠ 0 := by positivity
  apply (eq_div_iff h).2
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+p^2 by positivity)]
end M15.Semantic504Batch9.G170
#print axioms M15.Semantic504Batch9.G170.checked
-- END G170
-- BEGIN G171
namespace M15.Semantic504Batch9.G171
/-- M15 eq:grav-elastic-frequency: Positive squared oscillator frequency -/
theorem checked (k mu : ℝ) (hk : 0 < k) (hm : 0 < mu) :
    0 < Real.sqrt (k/mu) ∧ (Real.sqrt (k/mu))^2=k/mu := by
  exact ⟨Real.sqrt_pos.2 (div_pos hk hm),Real.sq_sqrt (by positivity)⟩
end M15.Semantic504Batch9.G171
#print axioms M15.Semantic504Batch9.G171.checked
-- END G171
-- BEGIN G172
namespace M15.Semantic504Batch9.G172
/-- M15 eq:cross-throatZ15: Equality of throat prefactors using C6=sqrt(5/2) -/
theorem checked (b Z : ℝ) :
    Real.sqrt (2*Real.pi/5)*b*Z=Real.sqrt Real.pi/Real.sqrt (5/2)*b*Z := by
  rw [← Real.sqrt_div Real.pi_pos.le]; congr 2 <;> ring
end M15.Semantic504Batch9.G172
#print axioms M15.Semantic504Batch9.G172.checked
-- END G172
-- BEGIN G173
namespace M15.Semantic504Batch9.G173
/-- M15 eq:cross-amplitudeF: Inverse normalization of critical amplitude from overlap -/
theorem checked (A F : ℝ) (h : A=Real.sqrt (Real.pi/5)*F^2) :
    F^2=Real.sqrt (5/Real.pi)*A := by
  rw [h,← mul_assoc,← Real.sqrt_mul (by positivity : 0 ≤ 5/Real.pi)]
  rw [show 5/Real.pi*(Real.pi/5)=1 by field_simp [Real.pi_ne_zero]]; simp
end M15.Semantic504Batch9.G173
#print axioms M15.Semantic504Batch9.G173.checked
-- END G173
-- BEGIN G174
namespace M15.Semantic504Batch9.G174
/-- M15 eq:penrose-agnesi-energy: Agnesi square-root factor in reversible energy -/
theorem checked (F : ℝ) :
    1-Real.sqrt (1/(1+F^2))=1-1/Real.sqrt (1+F^2) := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
end M15.Semantic504Batch9.G174
#print axioms M15.Semantic504Batch9.G174.checked
-- END G174
-- BEGIN G175
namespace M15.Semantic504Batch9.G175
/-- M15 eq:penrose-dirichlet-family: Exponential Euler factor argument yields Agnesi root -/
theorem checked (F : ℝ) :
    Real.exp (-(Real.log (1+F^2)/(2*Real.log 2))*Real.log 2)=1/Real.sqrt (1+F^2) := by
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h : -(Real.log (1+F^2)/(2*Real.log 2))*Real.log 2 = -Real.log (1+F^2)/2 := by field_simp [hl] <;> ring
  rw [h,show -Real.log (1+F^2)/2=-(Real.log (1+F^2)/2) by ring,Real.exp_neg,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by positivity : 0 < 1+F^2)]; ring
end M15.Semantic504Batch9.G175
#print axioms M15.Semantic504Batch9.G175.checked
-- END G175
-- BEGIN G176
namespace M15.Semantic504Batch9.G176
/-- M15 eq:penrose-euler-factor: Principal Euler factor after deleting even terms -/
theorem checked (s z : ℝ) (hz : z ≠ 0) :
    ((1-1/(2:ℝ)^s)*z)/z=1-1/(2:ℝ)^s := by
  field_simp [hz] <;> ring
end M15.Semantic504Batch9.G176
#print axioms M15.Semantic504Batch9.G176.checked
-- END G176
-- BEGIN G180
namespace M15.Semantic504Batch9.G180
/-- M15 eq:m17-res-h-variance: Positive angular logarithmic elasticity derivative from positive variance -/
theorem checked (e v : ℝ) (he : 0 < e) (hv : 0 < v) :
    0 < 2*v/e := by
  positivity
end M15.Semantic504Batch9.G180
#print axioms M15.Semantic504Batch9.G180.checked
-- END G180
-- BEGIN G181
namespace M15.Semantic504Batch9.G181
/-- M15 eq:m17-res-f-convex: Strict convexity sign from elasticity and monotonicity -/
theorem checked (h y E Ep : ℝ) (hh : 0 < h) (hy : 0 < y) (hE : 0 < E) (hEp : 0 ≤ Ep) :
    0 < h/y*(E*(1+E)+y*Ep) := by
  positivity
end M15.Semantic504Batch9.G181
#print axioms M15.Semantic504Batch9.G181.checked
-- END G181
-- BEGIN G182
namespace M15.Semantic504Batch9.G182
/-- M15 eq:kv-difference: Difference of centered Agnesi values gives Kerr metric function -/
theorem checked (F u : ℝ) :
    F^2*((1+F^2)*(1-u^2)/(1+F^2*u^2)) = (1+F^2)^2*((1/(1+(F*u)^2)-1/2)-(1/(1+F^2)-1/2)) := by
  have h : 1+F^2*u^2 ≠ 0 := by positivity
  have h1 : 1+F^2 ≠ 0 := by positivity
  rw [show (F*u)^2=F^2*u^2 by ring]
  field_simp [h,h1] <;> ring
end M15.Semantic504Batch9.G182
#print axioms M15.Semantic504Batch9.G182.checked
-- END G182
-- BEGIN G183
namespace M15.Semantic504Batch9.G183
/-- M15 eq:ew-jg-tidal-global2: Refines first global derivative bound by subtracting explicit h profile -/
theorem checked (E n u b q : ℝ) (h : q-1 ≤ E*(n*u^2/2+2*b^2)) (hE : 1 ≤ E) :
    q-(1+u^2/2*E) ≤ E*((n-1)*u^2/2+2*b^2) := by
  linarith
end M15.Semantic504Batch9.G183
#print axioms M15.Semantic504Batch9.G183.checked
-- END G183
-- BEGIN G187
namespace M15.Semantic504Batch9.G187
/-- M15 eq:grav-homogeneous-spectrum: Periodic Fourier eigenvalue of negative second derivative minus 4 -/
theorem checked (P : ℝ) (n : ℤ) (hP : P ≠ 0) :
    (2*Real.pi*n/P)^2-4=4*(Real.pi^2*n^2/P^2-1) := by
  field_simp [hP] <;> ring
end M15.Semantic504Batch9.G187
#print axioms M15.Semantic504Batch9.G187.checked
-- END G187
