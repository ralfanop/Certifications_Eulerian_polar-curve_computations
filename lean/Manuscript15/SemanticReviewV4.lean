import Manuscript15.GravSectionsSixThirteen20261201
import Manuscript15.CycloidalReconstruction
import Manuscript15.CycloidSpeedCurvature
import Manuscript15.CharacteristicMeasureUniqueness
import Manuscript15.CuspQuotientLimit
import Manuscript15.GravitationalEllipticAlgebra20261201
import Manuscript15.GravConformalFriedmann20261201
import Manuscript15.GravRootsPeriodsContact20261201
import Manuscript15.UniformProbabilityLaw
import Manuscript15.EulerianCharacteristicIntegral
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Reviewed statements of M15 v4, 448 pages. 15.tex SHA-256
8be5e698ac3ab7d17e134b993047950b11daf097c2c7d60f0762ab56b07d4a05

Each M15v4 line binds kind, printed number, page, TeX label, historical
row (or -), Lean witness and review note. The typed theorem immediately
following it restates the obligation. See its proof for the exact upstream
lemmas. Equations in a proof do not certify its enclosing proposition.
The correspondence to the printed text is a mathematical review. The
kernel checks the restatement and proof, not natural language or TeX.
-/
noncomputable section
namespace Manuscript15.ReviewV4
open Real MeasureTheory Filter Topology

private theorem atPi : eulerianSinc π = 2 / π := by
  rw [show eulerianSinc π = 2 * Real.sin (π / 2) / π from
    EulerianCert.FourierModes.rE_of_ne_zero Real.pi_pos.ne', Real.sin_pi_div_two, mul_one]

-- M15v4|eq|5|11|eq:dE|-|eq5|The parametrised d_E is the cube of the real radius at pi. No intrinsic curvature claim.
theorem eq5 : eulerianSinc π ^ 3 = (2 / π : ℝ) ^ 3 ∧ (2 / π : ℝ) ^ 3 = 8 / π ^ 3 := by
  constructor
  · rw [atPi]
  · rw [div_pow]
    norm_num

-- M15v4|eq|61|23|eq:exact-cycloid|-|eq61|The pair uses X and Y of (59) and (60). Both identities hold also at the removable zero.
theorem eq61 (a : ℝ) (_ha : 0 < a) (t : ℝ) :
    (X a eulerianSinc t, Y a eulerianSinc t) = (a * (t - sin t), a * (1 - cos t)) :=
  Prod.ext (eulerian_X_eq_cycloid a t) (eulerian_Y_eq_cycloid a t)

-- M15v4|result|3.2|23|thm:reconstruction|-|thm3_2|Function equality on the entire stated real parameter domain. No assertion of a complex analytic continuation.
theorem thm3_2 (a : ℝ) (ha : 0 < a) :
    (fun t => (X a eulerianSinc t, Y a eulerianSinc t)) =
    (fun t => (a * (t - sin t), a * (1 - cos t))) := funext (eq61 a ha)

-- Use component derivatives to avoid the max norm on Lean's product type.
def cx (a t : ℝ) := a * (t - sin t)
def cy (a t : ℝ) := a * (1 - cos t)
def speed (a t : ℝ) := √((deriv (cx a) t)^2 + (deriv (cy a) t)^2)
def curvature (a t : ℝ) :=
  |deriv (cx a) t * deriv (deriv (cy a)) t - deriv (cy a) t * deriv (deriv (cx a)) t| / (speed a t)^3

private theorem dx (a : ℝ) : deriv (cx a) = fun t => a * (1 - cos t) := by
  funext t
  exact (((hasDerivAt_id' t).sub (hasDerivAt_sin t)).const_mul a).deriv

private theorem dy (a : ℝ) : deriv (cy a) = fun t => a * sin t := by
  funext t
  have h := (((hasDerivAt_cos t).const_sub (1 : ℝ)).const_mul a).deriv
  rw [neg_neg] at h
  exact h

private theorem curv_eq (a t : ℝ) : curvature a t = cycloidCurvature a t := by
  have hy : deriv (fun x => a * sin x) t = a * cos t := ((hasDerivAt_sin t).const_mul a).deriv
  have hx : deriv (fun x => a * (1 - cos x)) t = a * sin t := congrFun (dy a) t
  unfold curvature speed cycloidCurvature
  rw [dx, dy, hy, hx]

variable (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (hπ : t < 2 * π)
include ha ht hπ in
-- M15v4|eq|62|23|eq:speed-curvature|-|eq62|Euclidean speed of (3) via actual component derivatives on the open regular arc.
theorem eq62 : speed a t = 2 * a * sin (t / 2) := by
  unfold speed
  rw [dx, dy]
  exact cycloid_speed a t ha ht hπ

include ha ht hπ in
-- M15v4|eq|63|23|eq:curvature-realisation|-|eq63|Absolute determinant of velocity and acceleration divided by speed cubed. Cusps excluded.
theorem eq63 : curvature a t = 1 / (4 * a * sin (t / 2)) := by
  rw [curv_eq, cycloid_curvature_exact a t ha ht hπ]

include ha ht hπ in
-- M15v4|eq|64|23|eq:curvature-radius|-|eq64|Radius is reciprocal unsigned curvature on the same regular arc.
theorem eq64 : (curvature a t)⁻¹ = 4 * a * sin (t / 2) := by
  rw [curv_eq, cycloid_curvature_radius a t ha ht hπ]

include ha ht hπ in
-- M15v4|eq|65|23|eq:curvature-recovery|-|eq65|Both quotients recover the radius profile. Positive scale and parameter exclude zero denominators.
theorem eq65 : eulerianSinc t = speed a t / (a*t) ∧ eulerianSinc t = (curvature a t)⁻¹ / (2*a*t) := by
  rw [eq62 a t ha ht hπ, eq64 a t ha ht hπ,
    show eulerianSinc t = 2 * sin (t/2) / t from EulerianCert.FourierModes.rE_of_ne_zero ht.ne']
  constructor <;> field_simp <;> ring

include ha ht hπ in
-- M15v4|result|3.3|23|prop:curvature|-|prop3_3|All four displayed conclusions with Euclidean norm, unsigned curvature, reciprocal radius and both recoveries.
theorem prop3_3 : speed a t = 2*a*sin (t/2) ∧ curvature a t = 1/(4*a*sin (t/2)) ∧
    (curvature a t)⁻¹ = 4*a*sin (t/2) ∧ eulerianSinc t = speed a t/(a*t) ∧
    eulerianSinc t = (curvature a t)⁻¹/(2*a*t) :=
  ⟨eq62 a t ha ht hπ, eq63 a t ha ht hπ, eq64 a t ha ht hπ, eq65 a t ha ht hπ⟩

include ha ht hπ in
-- M15v4|eq|66|23|eq:curvature-proof|-|eq66|Includes the intermediate determinant quotient as well as its simplification.
theorem eq66 : curvature a t = a^2*(1-cos t)/(8*a^3*sin (t/2)^3) ∧
    a^2*(1-cos t)/(8*a^3*sin (t/2)^3) = 1/(4*a*sin (t/2)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith) (show t/2 < π by linarith)
  have h : a^2*(1-cos t)/(8*a^3*sin (t/2)^3) = 1/(4*a*sin (t/2)) := by
    rw [cycloid_one_sub_cos]
    field_simp
    ring
  exact ⟨(eq63 a t ha ht hπ).trans h.symm, h⟩

-- M15v4|eq|67|24|eq:cycloid-vertex|-|eq67|X_1 denotes the Eulerian profile at scale a. Evaluate the first coordinate at pi.
theorem eq67 (a : ℝ) : X a eulerianSinc π = π*a := by
  rw [eulerian_X_eq_cycloid, sin_pi, sub_zero, mul_comm]

-- M15v4|eq|68|24|eq:cycloid-vertex-y|-|eq68|Y_1 denotes the same profile and scale with no restriction on the real scale needed.
theorem eq68 (a : ℝ) : Y a eulerianSinc π = 2*a := eulerian_Y_pi a

-- M15v4|eq|69|24|eq:cycloid-vertex-ratio|-|eq69|Both equalities at the vertex. Positive a and pi justify cancellation.
theorem eq69 (a : ℝ) (ha : 0 < a) :
    Y a eulerianSinc π / X a eulerianSinc π = 2/π ∧ 2/π = eulerianSinc π := by
  refine ⟨?_, atPi.symm⟩
  rw [eq67, eq68]
  have hp := Real.pi_pos
  field_simp

-- M15v4|eq|70|24|eq:cycloidal-determinant-vertex|-|eq70|Use exactly the parametrised determinant of (5) and the two vertex values.
theorem eq70 (a : ℝ) (ha : 0 < a) :
    eulerianSinc π ^ 3 = (Y a eulerianSinc π / X a eulerianSinc π)^3 := by
  rw [(eq69 a ha).1, atPi]

-- M15v4|eq|95|30|eq:compatibility|-|eq95|All real functions suffice, including the even continuous normalized ones. No division by t.
theorem eq95 (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (t : ℝ) :
    Y a f t = 1/(2*a) * (a*t - 2*X a f (t/2))^2 := by
  rw [reconstruction_compatibility a t f ha.ne']
  ring

-- M15v4|eq|96|30|eq:inverse-coordinate|-|eq96|Only nonzero t. The normalization at zero is a hypothesis, not a further theorem.
theorem eq96 (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (t : ℝ) (ht : t ≠ 0) :
    f t = 1 - 2/(a*t)*X a f (t/2) := reconstruction_inverse a t f ha.ne' ht

/-- Extend X to complex characteristic functions so that the proof works
for arbitrary probability laws, without a real-valuedness assumption. -/
def lawX (a : ℝ) (μ : ProbabilityMeasure ℝ) (t : ℝ) : ℂ :=
  (a : ℂ) * t * (1 - charFun μ (2*t))

theorem law_injective (a : ℝ) (ha : 0 < a) : Function.Injective (lawX a) := by
  intro μ ν h
  apply real_probabilityMeasure_eq_of_charFun_eq
  intro t
  by_cases ht : t = 0
  · subst t
    simp
  have hv := congrFun h (t/2)
  unfold lawX at hv
  rw [show 2*(t/2) = t by ring] at hv
  have hz : (a : ℂ) * ((t/2 : ℝ) : ℂ) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast div_ne_zero ht (by norm_num : (2:ℝ) ≠ 0))
  have he := mul_left_cancel₀ hz hv
  linear_combination -he

-- M15v4|result|5.3|30|prop:compatibility|-|prop5_3|Compatibility and inversion hold for every normalized real function. Equality of first coordinates already determines any law by its complex characteristic function, hence also symmetric laws.
theorem prop5_3 (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (h0 : f 0 = 1) :
    (∀ t, Y a f t = 1/(2*a) * (a*t - 2*X a f (t/2))^2) ∧
    (∀ t, t ≠ 0 → f t = 1 - 2/(a*t)*X a f (t/2)) ∧ f 0 = 1 ∧ Function.Injective (lawX a) :=
  ⟨eq95 a ha f, eq96 a ha f, h0, law_injective a ha⟩

-- M15v4|eq|106|31|eq:cusp-exact-square|-|eq106|Continuity at zero and normalization give nonvanishing locally. No claim about the sixth moment expansion.
theorem eq106 (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (hf : ContinuousAt f 0) (h0 : f 0 = 1) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 ∧ (X a f t)^2 / (Y a f t)^3 =
      8/a * ((1-f (2*t))/(t^2 * (f t)^3))^2 := by
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := hf.eventually_ne (by rw [h0]; norm_num)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hft ht
  refine ⟨hft, ?_⟩
  change t ≠ 0 at ht
  change cuspQ a f t = _
  rw [cusp_quotient_factorization a t f ha.ne' ht hft]
  field_simp

open GravitationalEllipticAlgebra20261201

-- M15v4|eq|1284|289|eq:grav-g3|658|eq1284|Set c = 4s/27 from s = 27c/4. The definition of g3 expands to 8/27 minus 4c.
theorem eq1284 (s : ℝ) : 8/27-4*(4*s/27) = 8/27*(1-2*s) := g3_normalized s

-- M15v4|eq|1285|289|eq:grav-discriminant|659|eq1285|Substitute g2 = 4/3 and c = 4s/27. Polynomial identity valid for all real s.
theorem eq1285 (s : ℝ) : (4/3:ℝ)^3 - 27*(8/27-4*(4*s/27))^2 = 256/27*s*(1-s) :=
  discriminant_normalized s

-- M15v4|eq|1286|289|eq:grav-j|660|eq1286|Both excluded endpoints follow from the open physical interval. The invariant uses the factor 1728.
theorem eq1286 (s : ℝ) (h : 0 < s) (k : s < 1) :
    1728*(4/3:ℝ)^3/((4/3:ℝ)^3-27*(8/27-4*(4*s/27))^2) = 432/(s*(1-s)) :=
  j_normalized s h.ne' k.ne

-- M15v4|result|15.5|289|prop:grav-j|-|prop15_5|Both conclusions under exactly 0 < s < 1. The auxiliary minimum in the proof is outside the statement.
theorem prop15_5 (s : ℝ) (h : 0 < s) (k : s < 1) :
    disc g2 (g3 (4*s/27)) = 256/27*s*(1-s) ∧ jInvariant g2 (g3 (4*s/27)) = 432/(s*(1-s)) :=
  ⟨eq1285 s, eq1286 s h k⟩

-- M15v4|eq|1299|291|eq:grav-mordell-model|673|eq1299|Real affine equation under (1297) and (1298). No assertion about the full projective isomorphism or torsion.
theorem eq1299 (x y : ℝ) (h : x^3+y^3=432) :
    (9*(x-y)/(x+y))^2 = (36/(x+y))^3-27 := by
  apply mordell_affine x y h
  intro hz
  rw [show x = -y by linarith] at h
  ring_nf at h
  norm_num at h

-- M15v4|eq|1303|293|eq:grav-contact-jet|677|eq1303|Substitute u = (1+t)/2 and dilation 24 in both coordinates. Identity holds for all real t.
theorem eq1303 (t : ℝ) : (24*((1+t)/2)^2)^3+(24*((1-t)/2)^2)^3-432 =
    432*t^2*(t^4+15*t^2+15) := contact_jet t

-- M15v4|eq|1305|294|eq:grav-division3-eq|679|eq1305|Division polynomial at invariants 0 and 1. Direct polynomial proof covers complex arguments.
theorem eq1305 (w : ℂ) : 3*w^4-3*0*w^2/2-3*1*w-0^2/16 = 3*w*(w^3-1) := by ring

-- M15v4|eq|1306|294|eq:grav-division3-marked|680|eq1306|Unscaled marked coordinate with gravitational g2 and g3 for all real c. No separate torsion claim.
theorem eq1306 (c : ℝ) : psi3 (4/3) (8/27-4*c) (-1/3) = -4*c := marked_division_polynomial c


/-! Picard–Fuchs reduction, M15 v4 p. 297. -/
def pfR (x c : ℝ) := (15*x^4-20*x^3+3*x^2+6*c*x+2*x-2*c)/54

def pfRx (x c : ℝ) := (60*x^3-60*x^2+6*x+6*c+2)/54

-- M15v4|eq|1325|297|eq:grav-pf-polynomial|-|eq1325|The displayed primitive numerator together with its actual derivative for fixed c.
theorem eq1325 (x c : ℝ) :
    pfR x c = (15*x^4-20*x^3+3*x^2+6*c*x+2*x-2*c)/54 ∧
    HasDerivAt (fun u => pfR u c) (pfRx x c) x := by
  refine ⟨rfl,?_⟩
  have h := hasDerivAt_id' x
  have hd := ((((((((h.pow 4).const_mul 15).sub ((h.pow 3).const_mul 20)).add
    ((h.pow 2).const_mul 3)).add (h.const_mul (6*c))).add (h.const_mul 2)).sub_const (2*c)).div_const 54)
  convert hd using 1 <;> simp [pfR,pfRx] <;> ring

theorem pfCubicDerivative (x c : ℝ) : HasDerivAt (fun u => P u c) (3*x^2-2*x) x := by
  have h := hasDerivAt_id' x
  convert (((h.pow 3).sub (h.pow 2)).add_const c) using 1 <;> simp [P] <;> ring

-- M15v4|eq|1326|297|eq:grav-pf-exact|-|eq1326|Both partial derivatives are computed in Lean. The polynomial identity holds even at the branch points.
theorem eq1326 (x c : ℝ) :
    P x c * deriv (fun u => pfR u c) x - 3/2 * pfR x c * deriv (fun u => P u c) x =
      3*c*(4/27-c)/4 - (4/27-2*c)*P x c/2 - 5*(P x c)^2/36 := by
  rw [(eq1325 x c).2.deriv,(pfCubicDerivative x c).deriv]
  unfold P pfR pfRx
  ring

theorem pfComplementaryCubic (x c : ℝ) : P (2/3-x) (4/27-c) = -P x c := by
  unfold P
  ring

/-- Abel identity for a pair of genuine solutions. The normalization requires independent boundary data. -/
theorem pfAbelDerivative (f g : ℝ → ℝ) (s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s)
    (hf' : DifferentiableAt ℝ (deriv f) s) (hg' : DifferentiableAt ℝ (deriv g) s)
    (ef : s*(1-s)*deriv (deriv f) s+(1-2*s)*deriv f s-5/36*f s=0)
    (eg : s*(1-s)*deriv (deriv g) s+(1-2*s)*deriv g s-5/36*g s=0) :
    HasDerivAt (fun u => u*(1-u)*(g u*deriv f u-f u*deriv g u)) 0 s := by
  have h := hasDerivAt_id' s
  have hd := (h.mul (h.const_sub 1)).mul ((hg.hasDerivAt.mul hf'.hasDerivAt).sub
    (hf.hasDerivAt.mul hg'.hasDerivAt))
  convert hd using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  linear_combination f s * eg - g s * ef


#print axioms Manuscript15.ReviewV4.eq1325
#print axioms Manuscript15.ReviewV4.pfCubicDerivative
#print axioms Manuscript15.ReviewV4.eq1326
#print axioms Manuscript15.ReviewV4.pfComplementaryCubic
#print axioms Manuscript15.ReviewV4.pfAbelDerivative

-- M15v4|eq|1315|295|eq:grav-mt-identity|689|eq1315|The real polynomial identity specializes to all positive integers. The three factors of U are ordered as in (1313).
theorem eq1315 (m n : ℝ) : 4*(m^2+m*n+n^2)^3-((2*m+n)*(m-n)*(m+2*n))^2 =
    27*(m^2*n^2*(m+n)^2) := mordell_tornheim_discriminant m n

-- M15v4|eq|1316|295|eq:grav-mt-j|690|eq1316|Y squared equals four times the centred cubic, giving negative g3. Positivity proves nonzero discriminant. No sum claimed.
theorem eq1316 (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    jInvariant (4*Q m n/3) (-4*U m n/27) = 256*(Q m n)^3/D m n := by
  apply mt_j
  unfold D
  positivity

end Manuscript15.ReviewV4

#print axioms Manuscript15.ReviewV4.eq5
#print axioms Manuscript15.ReviewV4.eq61
#print axioms Manuscript15.ReviewV4.thm3_2
#print axioms Manuscript15.ReviewV4.eq62
#print axioms Manuscript15.ReviewV4.eq63
#print axioms Manuscript15.ReviewV4.eq64
#print axioms Manuscript15.ReviewV4.eq65
#print axioms Manuscript15.ReviewV4.prop3_3
#print axioms Manuscript15.ReviewV4.eq66
#print axioms Manuscript15.ReviewV4.eq67
#print axioms Manuscript15.ReviewV4.eq68
#print axioms Manuscript15.ReviewV4.eq69
#print axioms Manuscript15.ReviewV4.eq70
#print axioms Manuscript15.ReviewV4.eq95
#print axioms Manuscript15.ReviewV4.eq96
#print axioms Manuscript15.ReviewV4.law_injective
#print axioms Manuscript15.ReviewV4.prop5_3
#print axioms Manuscript15.ReviewV4.eq106
#print axioms Manuscript15.ReviewV4.eq1284
#print axioms Manuscript15.ReviewV4.eq1285
#print axioms Manuscript15.ReviewV4.eq1286
#print axioms Manuscript15.ReviewV4.prop15_5
#print axioms Manuscript15.ReviewV4.eq1299
#print axioms Manuscript15.ReviewV4.eq1303
#print axioms Manuscript15.ReviewV4.eq1305
#print axioms Manuscript15.ReviewV4.eq1306
#print axioms Manuscript15.ReviewV4.eq1315
#print axioms Manuscript15.ReviewV4.eq1316

/-! The primitive-pair sum by splitting at the two Stern–Brocot children.
The weight is absolutely summable. The root contributes exactly 1/3. -/
noncomputable section
namespace Manuscript15.ReviewV4
open GravitationalEllipticAlgebra20261201

abbrev Prim := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2}
def pm (p : Prim) : ℝ := p.val.1
def pn (p : Prim) : ℝ := p.val.2
private theorem pm_pos (p : Prim) : 0 < pm p := by unfold pm; exact_mod_cast p.property.1
private theorem pn_pos (p : Prim) : 0 < pn p := by unfold pn; exact_mod_cast p.property.2.1

def rootPair : Prim := ⟨(1,1), by decide⟩
def leftP (p : Prim) : Prim := ⟨(p.val.1 + p.val.2, p.val.2),
  Nat.add_pos_left p.property.1 _, p.property.2.1, by simpa using p.property.2.2⟩
def rightP (p : Prim) : Prim := ⟨(p.val.1, p.val.1 + p.val.2),
  p.property.1, Nat.add_pos_left p.property.1 _, by simpa using p.property.2.2⟩
private theorem injL : Function.Injective leftP := by
  intro p q h
  have e := congrArg Subtype.val h
  simp only [leftP, Prod.mk.injEq] at e
  apply Subtype.ext
  exact Prod.ext (by omega) e.2
private theorem injR : Function.Injective rightP := by
  intro p q h
  have e := congrArg Subtype.val h
  simp only [rightP, Prod.mk.injEq] at e
  apply Subtype.ext
  exact Prod.ext e.1 (by omega)

private theorem parentL (p : Prim) (h : p.val.2 < p.val.1) : p ∈ Set.range leftP := by
  have he := Nat.sub_add_cancel h.le
  have hc : Nat.Coprime (p.val.1-p.val.2+p.val.2) p.val.2 := by rw [he]; exact p.property.2.2
  refine ⟨⟨(p.val.1-p.val.2,p.val.2), Nat.sub_pos_of_lt h, p.property.2.1, by simpa using hc⟩, ?_⟩
  exact Subtype.ext (Prod.ext he rfl)
private theorem parentR (p : Prim) (h : p.val.1 < p.val.2) : p ∈ Set.range rightP := by
  have he := Nat.add_sub_of_le h.le
  have hc : Nat.Coprime p.val.1 (p.val.1+(p.val.2-p.val.1)) := by rw [he]; exact p.property.2.2
  refine ⟨⟨(p.val.1,p.val.2-p.val.1), p.property.1, Nat.sub_pos_of_lt h, by simpa using hc⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl he)

def mass (p : Prim) := (1/(pm p)^3) * (1/(pn p)^3) / 3
def termP (p : Prim) := 1/D (pm p) (pn p)
private theorem mass_sum : Summable mass := by
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^3) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h := hs.mul_of_nonneg hs (fun n => by positivity) (fun n => by positivity)
  exact (h.comp_injective (Subtype.val_injective : Function.Injective (@Subtype.val _ (fun p : ℕ × ℕ => 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2)))).div_const 3

private theorem split_mass (p : Prim) : termP p = mass p - mass (leftP p) - mass (rightP p) := by
  have hl : pm (leftP p) = pm p + pn p := by simp [pm,pn,leftP]
  have hr : pn (rightP p) = pm p + pn p := by simp [pm,pn,rightP]
  have h1 := pm_pos p
  have h2 := pn_pos p
  unfold termP mass D
  rw [hl,hr,show pn (leftP p) = pn p from rfl,show pm (rightP p) = pm p from rfl]
  field_simp
  ring

-- M15v4|eq|1310|295|eq:grav-mt-primitive|684|eq1310|Both ordered children counted once. Coprimality leaves the single root (1,1) on the diagonal. Absolute summability justifies subtraction.
theorem eq1310 : HasSum termP (1/3) := by
  classical
  let l := fun p : Prim => if p.val.2 < p.val.1 then mass p else 0
  let r := fun p : Prim => if p.val.1 < p.val.2 then mass p else 0
  have hl : HasSum l (∑' p, mass (leftP p)) := by
    apply (injL.hasSum_iff (f := l) (by
      intro p hp
      exact ite_eq_right (fun h => hp (parentL p h)))).mp
    have h : (l ∘ leftP) = mass ∘ leftP := by
      funext p
      exact ite_eq_left (show p.val.2 < p.val.1 + p.val.2 by have := p.property.1; omega)
    rw [h]
    exact (mass_sum.comp_injective injL).hasSum
  have hr : HasSum r (∑' p, mass (rightP p)) := by
    apply (injR.hasSum_iff (f := r) (by
      intro p hp
      exact ite_eq_right (fun h => hp (parentR p h)))).mp
    have h : (r ∘ rightP) = mass ∘ rightP := by
      funext p
      exact ite_eq_left (show p.val.1 < p.val.1 + p.val.2 by have := p.property.2.1; omega)
    rw [h]
    exact (mass_sum.comp_injective injR).hasSum
  have diag : HasSum (fun p => mass p - l p - r p) (1/3) := by
    have he : (fun p => mass p - l p - r p) rootPair = 1/3 := by norm_num [l,r,rootPair,mass,pm,pn]
    rw [← he]
    apply hasSum_single rootPair
    intro p hp
    rcases lt_trichotomy p.val.1 p.val.2 with h|h|h
    · simp [l,r,h,not_lt_of_ge h.le]
    · have hc := p.property.2.2
      rw [h, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hc
      exact (hp (Subtype.ext (Prod.ext (h.trans hc) hc))).elim
    · simp [l,r,h,not_lt_of_ge h.le]
  have hh := (mass_sum.hasSum.sub hl).sub hr
  have hsum := hh.unique diag
  rw [← hsum,show termP = fun p => mass p - mass (leftP p) - mass (rightP p) from funext split_mass]
  exact (mass_sum.hasSum.sub (mass_sum.comp_injective injL).hasSum).sub (mass_sum.comp_injective injR).hasSum



open GravSectionsSixThirteen20261201 (S modular_parameter_range modular_parameter_product modular_reciprocal)

def mtJ (m n : ℝ) := jInvariant (4*Q m n/3) (-4*U m n/27)
def lambdaPlus : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℝ)) / 2

-- M15v4|eq|1312|295|eq:grav-mt-norm|686|eq1312|Complex norm with the positive imaginary root of the Eisenstein quadratic. Real inputs include the positive integers.
theorem eq1312 (m n : ℝ) : Q m n = ‖(m:ℂ) + n*lambdaPlus‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [lambdaPlus, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  have h := GravSectionsSixThirteen20261201.eisenstein_norm m n
  unfold GravSectionsSixThirteen20261201.Q at h
  unfold Q
  linear_combination -h


section KramerGeometry
open MeasureTheory

private theorem kramerUnitIntegral : (∫ x in (0:ℝ)..1, (1-Real.sqrt x)^2) = 1/6 := by
  let f := fun u : ℝ => u^2
  let g := fun x : ℝ => (1-Real.sqrt x)^2
  let s := Set.Ioc (0:ℝ) 1
  have hm : MeasurableSet s := measurableSet_Ioc
  have him : f '' s = s := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      change 0<u ∧ u≤1 at hu
      change 0<u^2 ∧ u^2≤1
      constructor <;> nlinarith [hu.1,hu.2]
    · intro hx
      change 0<x ∧ x≤1 at hx
      have hr := Real.sqrt_pos.mpr hx.1
      have he := Real.sq_sqrt hx.1.le
      exact ⟨Real.sqrt x,⟨hr,by nlinarith [hx.2]⟩,he⟩
  have hi : Set.InjOn f s := by
    intro u hu v hv he
    change u^2=v^2 at he
    have he' : (u-v)*(u+v)=0 := by nlinarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (add_pos hu.1 hv.1).ne')
  have hd : ∀ u ∈ s, HasDerivWithinAt f (2*u) s u := by
    intro u hu
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_id' u).pow 2 using 1 <;> simp [f] <;> ring
  have hc : Set.EqOn (fun u : ℝ => |2*u| • g (f u)) (fun u => 2*u*(1-u)^2) s := by
    intro u hu
    have hp : 0<u := hu.1
    change |2*u| * (1-Real.sqrt (u^2))^2=2*u*(1-u)^2
    rw [Real.sqrt_sq hp.le,abs_of_pos (by positivity : 0<2*u)]
  have hj := integral_image_eq_integral_abs_deriv_smul hm hd hi g
  rw [him,setIntegral_congr_fun hm hc] at hj
  let F := fun u : ℝ => u^2-4*u^3/3+u^4/2
  have hdF : ∀ u : ℝ, HasDerivAt F (2*u*(1-u)^2) u := by
    intro u
    have h := hasDerivAt_id' u
    have h' := ((h.pow 2).sub (((h.pow 3).const_mul 4).div_const 3)).add ((h.pow 4).div_const 2)
    convert h' using 1 <;> simp [F] <;> ring
  have hft : (∫ u in (0:ℝ)..1, 2*u*(1-u)^2) = F 1-F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun u _ => hdF u
    · exact (by fun_prop : Continuous (fun u : ℝ => 2*u*(1-u)^2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] at hft ⊢
  exact hj.trans (hft.trans (by norm_num [F]))

-- M15v4|eq|1300|291|eq:grav-kramer-area|-|eq1300|Area by the explicit normalized integral in the proof. The square substitution and the polynomial antiderivative are verified.
theorem eq1300 : (24:ℝ)^2*(∫ x in (0:ℝ)..1, (1-Real.sqrt x)^2)=96 := by
  rw [kramerUnitIntegral]
  norm_num

/-- The contact jet has its only real zero at the central value. -/
theorem kramerUniqueContact (t : ℝ) :
    (24*((1+t)/2)^2)^3+(24*((1-t)/2)^2)^3=432 ↔ t=0 := by
  rw [← sub_eq_zero,eq1303]
  have hp : 0<t^4+15*t^2+15 := by positivity
  simp [hp.ne']

-- M15v4|eq|1313|295|eq:grav-mt-U|-|eq1313|Ordered factors of U and actual factorization of the centered cubic with the specified signs.
theorem eq1313 (m n x : ℝ) : U m n=(2*m+n)*(m-n)*(m+2*n) ∧
    x^3-Q m n*x/3+U m n/27 = (x+(2*m+n)/3)*(x-(m-n)/3)*(x-(m+2*n)/3) := by
  unfold Q U
  constructor <;> ring

-- M15v4|eq|1314|295|eq:grav-mt-disc|-|eq1314|The discriminant is the squared product of all differences of the three displayed roots, positive on the stated domain.
theorem eq1314 (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    let a := -(2*m+n)/3
    let b := (m-n)/3
    let c := (m+2*n)/3
    a < b ∧ b < c ∧ ((b-a)*(c-b)*(c-a))^2=D m n ∧ D m n=m^2*n^2*(m+n)^2 ∧ 0 < D m n := by
  dsimp only
  unfold D
  refine ⟨by linarith,by linarith,?_,?_,by positivity⟩ <;> ring

end KramerGeometry

#print axioms Manuscript15.ReviewV4.kramerUnitIntegral
#print axioms Manuscript15.ReviewV4.eq1300
#print axioms Manuscript15.ReviewV4.kramerUniqueContact
#print axioms Manuscript15.ReviewV4.eq1313
#print axioms Manuscript15.ReviewV4.eq1314

-- M15v4|eq|1317|295|eq:grav-mt-s|691|eq1317|The centered cubic parameter has the indicated sign and lies strictly inside the physical interval. Both formulas for j agree.
theorem eq1317 (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    S m n = 1/2*(1+U m n/(2*Real.sqrt ((Q m n)^3))) ∧
    0 < S m n ∧ S m n < 1 ∧ mtJ m n = 432/(S m n*(1-S m n)) := by
  obtain ⟨hs,ht⟩ := modular_parameter_range m n hm hn
  refine ⟨?_, hs, ht, ?_⟩
  · change 1/2 + U m n/(4*Real.sqrt ((Q m n)^3)) = _
    ring
  · have hd : 0 < D m n := by unfold D; positivity
    have he : Q m n ^ 3 * S m n * (1-S m n) = 27*D m n/16 := modular_parameter_product m n hm hn
    unfold mtJ
    rw [eq1316 m n hm hn, div_eq_div_iff hd.ne' (mul_pos hs (sub_pos.mpr ht)).ne']
    linear_combination 256*he

-- M15v4|eq|1318|295|eq:grav-mt-area-j|692|eq1318|Area expressed by the cited numerical formula (1309). This checks the modular rewrite only, with no geometric tiling claim.
theorem eq1318 (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    1/(2*m^2*n^2*(m+n)^2) = mtJ m n/(512*Q m n^3) := by
  have hq : 0 < Q m n := by unfold Q; positivity
  unfold mtJ
  rw [eq1316 m n hm hn]
  unfold D
  field_simp <;> ring

def jTerm (p : Prim) := mtJ (pm p) (pn p) / (Q (pm p) (pn p))^3
def sTerm (p : Prim) := 1/((Q (pm p) (pn p))^3*S (pm p) (pn p)*(1-S (pm p) (pn p)))

-- M15v4|eq|1319|296|eq:grav-mt-sum-j|693|eq1319|HasSum over ordered positive coprime pairs, obtained by scaling the proved primitive sum by 256.
theorem eq1319 : HasSum jTerm (256/3) := by
  have he : jTerm = fun p => 256*termP p := by
    funext p
    have hm := pm_pos p
    have hn := pn_pos p
    have hq : 0 < Q (pm p) (pn p) := by unfold Q; positivity
    have hd : 0 < D (pm p) (pn p) := by unfold D; positivity
    unfold jTerm mtJ termP
    rw [eq1316 _ _ hm hn]
    field_simp <;> ring
  rw [he,show (256/3:ℝ) = 256*(1/3) by norm_num]
  exact eq1310.mul_left 256

-- M15v4|eq|1320|296|eq:grav-mt-sum-s|694|eq1320|The reciprocal parameter identity scales the same convergent series by 16/27.
theorem eq1320 : HasSum sTerm (16/81) := by
  have he : sTerm = fun p => 16/27*termP p := by
    funext p
    unfold sTerm termP
    have h : 1/(Q (pm p) (pn p)^3*S (pm p) (pn p)*(1-S (pm p) (pn p))) =
        16/(27*D (pm p) (pn p)) := modular_reciprocal _ _ (pm_pos p) (pn_pos p)
    rw [h]
    ring
  rw [he, show (16/81:ℝ) = 16/27*(1/3) by norm_num]
  exact eq1310.mul_left (16/27)

-- M15v4|result|15.7|295|prop:grav-mt-modular|-|prop15_7|The area uses the explicit value from (1309). Both infinite sums are unconditional. All pointwise identities hold more generally for positive reals.
theorem prop15_7 (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    Q m n = ‖(m:ℂ) + n*lambdaPlus‖^2 ∧ 4*Q m n^3-U m n^2 = 27*D m n ∧
    mtJ m n = 256*Q m n^3/D m n ∧ 0 < S m n ∧ S m n < 1 ∧
    mtJ m n = 432/(S m n*(1-S m n)) ∧
    1/(2*m^2*n^2*(m+n)^2) = mtJ m n/(512*Q m n^3) ∧
    HasSum jTerm (256/3) ∧ HasSum sTerm (16/81) := by
  obtain ⟨_,hs,ht,hj⟩ := eq1317 m n hm hn
  exact ⟨eq1312 m n, eq1315 m n, eq1316 m n hm hn, hs, ht, hj, eq1318 m n hm hn, eq1319, eq1320⟩


/-! Cardioid reconstruction on the entire real line, including t = 0. -/
def unitPhase (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
def mand (x : ℝ) := unitPhase x / 2 - unitPhase x ^ 2 / 4
def pointZero := Complex.I / (Real.sqrt 2 : ℝ)
def pointOne := Complex.I * (Real.sqrt 2 : ℝ)
def family (z : ℂ) (x : ℝ) := 1/4 + z^2/2*(unitPhase x - 1)^2

private theorem phase_parts (x : ℝ) : unitPhase x = (Real.cos x : ℂ) + (Real.sin x : ℂ)*Complex.I := by
  rw [unitPhase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem phase_square (x : ℝ) : (unitPhase x-1)^2 = -2*(1-(Real.cos x:ℂ))*unitPhase x := by
  have h : (Real.sin x:ℂ)^2 + (Real.cos x:ℂ)^2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq x
  rw [phase_parts]
  linear_combination -h + (Real.sin x : ℂ)^2 * Complex.I_sq

private theorem real_radius (x : ℝ) : x^2 * eulerianSinc x^2 = 2*(1-Real.cos x) := by
  have h := eulerian_Y_eq_cycloid 1 x
  unfold Y at h
  linarith

-- M15v4|eq|361|80|eq:cardioid-eulerian|-|eq361|Both equalities follow from the real cycloid ordinate. No cancellation at the origin.
theorem eq361 (x : ℝ) : mand x - 1/4 = -(unitPhase x-1)^2/4 ∧
    mand x - 1/4 = (x:ℂ)^2/4*(eulerianSinc x : ℂ)^2*unitPhase x := by
  have h : (x:ℂ)^2 * (eulerianSinc x:ℂ)^2 = 2*(1-(Real.cos x:ℂ)) := by exact_mod_cast real_radius x
  have e : mand x - 1/4 = -(unitPhase x-1)^2/4 := by unfold mand; ring
  refine ⟨e, ?_⟩
  rw [e, phase_square]
  linear_combination -(unitPhase x/4)*h

-- M15v4|eq|362|80|eq:cardioid-cycloid-radius|-|eq362|Unit modulus and strictly positive diameter. Includes all real parameters.
theorem eq362 (a x : ℝ) (ha : 0 < a) : ‖mand x - 1/4‖ = (1-Real.cos x)/2 ∧
    (1-Real.cos x)/2 = Y a eulerianSinc x / (2*a) := by
  constructor
  · have he : mand x-1/4 = (((1-Real.cos x)/2 : ℝ):ℂ)*unitPhase x := by
      rw [(eq361 x).1, phase_square]
      push_cast
      ring
    have hu : ‖unitPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
    rw [he, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one x)) (by norm_num))]
  · rw [eulerian_Y_eq_cycloid]
    field_simp

private theorem root_two_sq : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
private theorem z0_sq : pointZero^2 = -(1/2:ℂ) := by
  rw [pointZero, div_pow, Complex.I_sq, root_two_sq]; ring
private theorem z1_sq : pointOne^2 = -(2:ℂ) := by
  rw [pointOne, mul_pow, Complex.I_sq, root_two_sq]; ring

-- M15v4|eq|367|81|eq:cardioid-special-point|-|eq367|The distinguished point is I divided by the positive real square root of two.
theorem eq367 (x : ℝ) : mand x-1/4 = pointZero^2/2*(unitPhase x-1)^2 := by
  rw [(eq361 x).1, z0_sq]; ring

theorem unique_point (x : ℝ) (z : ℂ) (hx : unitPhase x ≠ 1)
    (hz : mand x-1/4 = z^2/2*(unitPhase x-1)^2) : z = pointZero ∨ z = -pointZero := by
  have he := mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hx)) (hz.symm.trans (eq367 x))
  have hh : z^2 = pointZero^2 := by linear_combination 2*he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hh

-- M15v4|eq|385|86|eq:mm-eulerian-cardioid|-|eq385|Stronger identity for any complex parameter z including both modular points.
theorem eq385 (z : ℂ) (x : ℝ) : family z x - 1/4 = -z^2/2*unitPhase x*(x:ℂ)^2*(eulerianSinc x:ℂ)^2 := by
  have h := (eq361 x).1.symm.trans (eq361 x).2
  unfold family
  linear_combination -2*z^2*h

-- M15v4|eq|386|86|eq:mm-homothety|-|eq386|Displacements are measured about the common cusp 1/4 for every real angle.
theorem eq386 (x : ℝ) : family pointOne x - 1/4 = 4*(family pointZero x - 1/4) := by
  unfold family
  rw [z0_sq,z1_sq]; ring

-- M15v4|eq|387|87|eq:mm-second-cardioid|-|eq387|Second parameter squared equals negative two.
theorem eq387 (x : ℝ) : family pointOne x = 1/4-(unitPhase x-1)^2 := by
  unfold family
  rw [z1_sq]; ring

-- M15v4|result|7.28|85|prop:mm-homothety|-|prop7_28|First curve equality as functions, ratio four and Eulerian representation simultaneously for all complex choices of the family point.
theorem prop7_28 : family pointZero = mand ∧
    (∀ x, family pointOne x - 1/4 = 4*(family pointZero x - 1/4)) ∧
    ∀ (z : ℂ) (x : ℝ), family z x - 1/4 = -z^2/2*unitPhase x*(x:ℂ)^2*(eulerianSinc x:ℂ)^2 := by
  refine ⟨?_, eq386, eq385⟩
  funext x
  unfold family
  rw [← eq367]; ring


-- M15v4|eq|380|85|eq:mm-inversion|-|eq380|Both equalities for the ordered imaginary pair with positive real square root.
theorem eq380 : pointOne = 2*pointZero ∧ pointOne = -1/pointZero := by
  have hr : ((Real.sqrt 2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have h : pointOne = 2*pointZero := by
    unfold pointOne pointZero
    field_simp
    <;> rw [root_two_sq] <;> ring
  refine ⟨h, ?_⟩
  have hz : pointZero ≠ 0 := div_ne_zero Complex.I_ne_zero hr
  apply (eq_div_iff hz).2
  rw [h, mul_assoc, ← sq, z0_sq]; norm_num

-- M15v4|eq|381|85|eq:mm-product|-|eq381|The product sign comes from I squared.
theorem eq381 : pointZero * pointOne = -1 := by
  rw [eq380.1, mul_left_comm, ← sq, z0_sq]; norm_num

-- M15v4|eq|388|87|eq:mm-radial-0|-|eq388|Radius from the common cusp, first parameter.
theorem eq388 (x : ℝ) : ‖family pointZero x - 1/4‖ = Real.sin (x/2)^2 := by
  rw [prop7_28.1, (eq362 1 x (by norm_num)).1, cycloid_one_sub_cos]; ring

-- M15v4|eq|389|87|eq:mm-radial-1|-|eq389|The second displacement has four times the first norm.
theorem eq389 (x : ℝ) : ‖family pointOne x - 1/4‖ = 4*Real.sin (x/2)^2 := by
  rw [eq386,norm_mul,eq388]; norm_num

-- M15v4|eq|392|87|eq:modular-pythagorean-squares|-|eq392|Sum of squares, without complex conjugation.
theorem eq392 : pointZero^2 + pointOne^2 = -(5:ℂ)/2 := by rw [z0_sq,z1_sq]; norm_num

-- M15v4|eq|393|87|eq:modular-pythagorean-triple|-|eq393|The ordered complex coordinates equal the positive integral triple. Check the integer identity and gcd separately.
theorem eq393 : (2*(pointZero^2-pointOne^2),-4*pointZero*pointOne,-2*(pointZero^2+pointOne^2)) =
    ((3:ℂ),(4:ℂ),(5:ℂ)) ∧ (3:ℕ)^2+4^2=5^2 ∧ Nat.gcd (Nat.gcd 3 4) 5=1 := by
  refine ⟨?_,by decide⟩
  rw [mul_assoc (-4:ℂ),eq381,z0_sq,z1_sq]; norm_num

def apex := 2 * Real.arctan (1/2)
private theorem apex_trig : Real.cos apex = 3/5 ∧ Real.sin apex = 4/5 := by
  have h : Real.sqrt (1+(1/2:ℝ)^2)^2 = 1+(1/2:ℝ)^2 := Real.sq_sqrt (by positivity)
  unfold apex
  rw [Real.cos_two_mul,Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  constructor <;> field_simp <;> nlinarith

-- M15v4|eq|394|88|eq:modular-pythagorean-angle|-|eq394|Omega is twice arctan. The first-quadrant bound fixes both inverse-function branches.
theorem eq394 : apex = Real.arctan (4/3) ∧ apex = Real.arccos (3/5) := by
  have h0 : 0 < Real.arctan (1/2) := Real.arctan_pos.mpr (by norm_num)
  have h1 : Real.arctan (1/2) < Real.pi/4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  have ha : 0 < apex := by unfold apex; linarith
  have hb : apex < Real.pi/2 := by unfold apex; linarith
  have ht : Real.tan apex = 4/3 := by rw [Real.tan_eq_sin_div_cos,apex_trig.1,apex_trig.2]; norm_num
  constructor
  · rw [← ht,Real.arctan_tan (by linarith) hb]
  · rw [← apex_trig.1,Real.arccos_cos ha.le (by linarith)]

-- M15v4|eq|395|88|eq:modular-pythagorean-phase|-|eq395|Both the exponential and the quotient give the same complex unit with positive imaginary part.
theorem eq395 : unitPhase apex = (pointOne+Complex.I*pointZero)^2/(pointOne^2+pointZero^2) ∧
    (pointOne+Complex.I*pointZero)^2/(pointOne^2+pointZero^2) = (3+4*Complex.I)/5 := by
  have h : (pointOne+Complex.I*pointZero)^2 = pointOne^2 + 2*Complex.I*(pointZero*pointOne) + Complex.I^2*pointZero^2 := by ring
  have e : (pointOne+Complex.I*pointZero)^2/(pointOne^2+pointZero^2) = (3+4*Complex.I)/5 := by
    rw [h,eq381,Complex.I_sq,z0_sq,z1_sq]; ring
  refine ⟨?_,e⟩
  rw [e,phase_parts,apex_trig.1,apex_trig.2]; push_cast; ring

-- M15v4|result|7.29|87|prop:modular-pythagorean|-|prop7_29|Full ordered triple, primitivity, acute angle and phase in the manuscript convention.
theorem prop7_29 : pointZero^2 + pointOne^2 = -(5:ℂ)/2 ∧
    (2*(pointZero^2-pointOne^2),-4*pointZero*pointOne,-2*(pointZero^2+pointOne^2)) = ((3:ℂ),(4:ℂ),(5:ℂ)) ∧
    (3:ℕ)^2+4^2=5^2 ∧ Nat.gcd (Nat.gcd 3 4) 5=1 ∧ apex = Real.arctan (4/3) ∧
    apex = Real.arccos (3/5) ∧ unitPhase apex = (pointOne+Complex.I*pointZero)^2/(pointOne^2+pointZero^2) ∧
    (pointOne+Complex.I*pointZero)^2/(pointOne^2+pointZero^2) = (3+4*Complex.I)/5 :=
  ⟨eq392,eq393.1,eq393.2.1,eq393.2.2,eq394.1,eq394.2,eq395⟩


private theorem displacement (x : ℝ) : mand x - 1/4 = ((Real.sin (x/2)^2:ℝ):ℂ)*unitPhase x := by
  rw [(eq361 x).1, phase_square]
  have h : 1-(Real.cos x:ℂ) = 2*((Real.sin (x/2)^2:ℝ):ℂ) := by exact_mod_cast cycloid_one_sub_cos x
  rw [h]; ring

-- M15v4|eq|372|83|eq:cardioid-real-part|-|eq372|Real component of the displacement for every real angle.
theorem eq372 (x : ℝ) : (mand x - 1/4).re = Real.sin (x/2)^2 * Real.cos x := by
  rw [displacement,phase_parts]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]

-- M15v4|eq|373|83|eq:cardioid-imaginary-part|-|eq373|Imaginary component with the positive Fourier convention.
theorem eq373 (x : ℝ) : (mand x - 1/4).im = Real.sin (x/2)^2 * Real.sin x := by
  rw [displacement,phase_parts]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]

open Filter Topology
-- M15v4|eq|374|84|eq:cardioid-cusp-quotient|-|eq374|Two-sided punctured limit. A local sine nonvanishing proof justifies cancellation.
theorem eq374 : Tendsto (fun x : ℝ => (mand x-1/4).im^2/(mand x-1/4).re^3) (𝓝[≠] (0:ℝ)) (𝓝 4) := by
  have hc : Tendsto (fun x : ℝ => 2*(1+Real.cos x)/Real.cos x^3) (𝓝[≠] (0:ℝ)) (𝓝 4) := by
    have h : ContinuousAt (fun x : ℝ => 2*(1+Real.cos x)/Real.cos x^3) 0 := by fun_prop (disch := norm_num)
    have hh := h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    norm_num at hh
    exact hh
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with x hx hi
  change x ≠ 0 at hx
  obtain ⟨hl,hr⟩ := hi
  have hs : Real.sin (x/2) ≠ 0 := by
    rcases lt_or_gt_of_ne hx with h | h
    · have he := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(x/2) by linarith) (by linarith)
      rw [Real.sin_neg] at he; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have he : Real.sin x ^ 2 = 2*Real.sin (x/2)^2*(1+Real.cos x) := by
    rw [← cycloid_one_sub_cos]; nlinarith [Real.sin_sq_add_cos_sq x]
  rw [eq372,eq373,mul_pow,he, mul_pow (Real.sin (x/2)^2) (Real.cos x)]
  by_cases hz : Real.cos x = 0
  · simp [hz]
  · field_simp <;> ring

-- M15v4|eq|375|84|eq:period-two-factorisation|-|eq375|All complex parameters and points, including the double root.
theorem eq375 (w c : ℂ) : (w^2+c)^2+c-w = (w^2-w+c)*(w^2+w+c+1) := by ring

-- M15v4|eq|378|84|eq:cardioid-bifurcation-distance|-|eq378|All three expressions for the displacement are one and the distance is maximal.
theorem eq378 : ‖mand Real.pi-1/4‖ = 1 ∧ ‖mand Real.pi+pointZero^2/2‖ = 1 ∧
    (Real.pi/2*eulerianSinc Real.pi)^2 = 1 ∧ ∀ x, ‖mand x-1/4‖ ≤ 1 := by
  have h : ‖mand Real.pi-1/4‖ = 1 := by rw [(eq362 1 _ (by norm_num)).1,Real.cos_pi]; norm_num
  refine ⟨h,?_,?_,?_⟩
  · rw [z0_sq,show -(1/2:ℂ)/2 = -(1/4:ℂ) by ring,← sub_eq_add_neg,h]
  · rw [atPi]; field_simp [Real.pi_ne_zero] <;> ring
  · intro x
    rw [(eq362 1 _ (by norm_num)).1]
    linarith [Real.neg_one_le_cos x]

#print axioms Manuscript15.ReviewV4.eq1310
#print axioms Manuscript15.ReviewV4.eq1312
#print axioms Manuscript15.ReviewV4.eq1317
#print axioms Manuscript15.ReviewV4.eq1318
#print axioms Manuscript15.ReviewV4.eq1319
#print axioms Manuscript15.ReviewV4.eq1320
#print axioms Manuscript15.ReviewV4.prop15_7
#print axioms Manuscript15.ReviewV4.eq361
#print axioms Manuscript15.ReviewV4.eq362
#print axioms Manuscript15.ReviewV4.eq367
#print axioms Manuscript15.ReviewV4.unique_point
#print axioms Manuscript15.ReviewV4.eq385
#print axioms Manuscript15.ReviewV4.eq386
#print axioms Manuscript15.ReviewV4.eq387
#print axioms Manuscript15.ReviewV4.prop7_28
#print axioms Manuscript15.ReviewV4.eq380
#print axioms Manuscript15.ReviewV4.eq381
#print axioms Manuscript15.ReviewV4.eq388
#print axioms Manuscript15.ReviewV4.eq389
#print axioms Manuscript15.ReviewV4.eq392
#print axioms Manuscript15.ReviewV4.eq393
#print axioms Manuscript15.ReviewV4.eq394
#print axioms Manuscript15.ReviewV4.eq395
#print axioms Manuscript15.ReviewV4.prop7_29
#print axioms Manuscript15.ReviewV4.eq372
#print axioms Manuscript15.ReviewV4.eq373
#print axioms Manuscript15.ReviewV4.eq374
#print axioms Manuscript15.ReviewV4.eq375
#print axioms Manuscript15.ReviewV4.eq378

private theorem phaseDeriv (x : ℝ) : HasDerivAt unitPhase (Complex.I*unitPhase x) x := by
  have hc : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
    first
    | exact Complex.ofRealCLM.hasDerivAt
    | simpa [Complex.ofRealCLM] using (Complex.ofRealCLM.hasDerivAt (x := x))
    | convert (Complex.ofRealCLM.hasDerivAt : HasDerivAt (fun y : ℝ => Complex.ofRealCLM y) (Complex.ofRealCLM 1) x) using 1 <;> first | rfl | simp [Complex.ofRealCLM] | norm_num
  have he := (hc.mul_const Complex.I).cexp
  rw [one_mul] at he
  rw [mul_comm Complex.I]
  exact he

-- M15v4|eq|371|83|eq:cardioid-derivative|-|eq371|Real derivative into the complex plane. The exponential is nonzero at every real angle.
theorem eq371 (x : ℝ) : HasDerivAt mand (Complex.I/2*unitPhase x*(1-unitPhase x)) x ∧
    Complex.I/2*unitPhase x*(1-unitPhase x) = Complex.I*pointZero^2*unitPhase x*(unitPhase x-1) ∧
    (deriv mand x = 0 ↔ unitPhase x = 1) := by
  have h := phaseDeriv x
  have hd : HasDerivAt mand (Complex.I/2*unitPhase x*(1-unitPhase x)) x := by
    have hh := (h.div_const 2).sub ((h.pow 2).div_const 4)
    norm_num at hh
    convert hh using 1 <;> first | rfl | ring
  refine ⟨hd,?_,?_⟩
  · rw [z0_sq]; ring
  · have hne : unitPhase x ≠ 0 := Complex.exp_ne_zero _
    have hi : Complex.I / 2 ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
    rw [hd.deriv]
    constructor
    · intro hz
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hi hne))).symm
    · intro hz
      rw [hz, sub_self, mul_zero]

def quadratic (c w : ℂ) := w^2+c
private theorem quadratic_deriv (c w : ℂ) : HasDerivAt (quadratic c) (2*w) w := by
  change HasDerivAt (fun x : ℂ => x^2+c) (2*w) w
  convert ((hasDerivAt_id' w).pow 2).add_const c using 1 <;> ring

-- M15v4|eq|376|84|eq:period-two-multiplier|-|eq376|For every root outside the collision parameter, exhibit its distinct companion and the derivative of the second iterate.
theorem eq376 (c w : ℂ) (hc : c ≠ -3/4) (hw : w^2+w+c+1 = 0) :
    ∃ v : ℂ, v ≠ w ∧ v^2+v+c+1 = 0 ∧ quadratic c w = v ∧ quadratic c v = w ∧
      HasDerivAt (quadratic c ∘ quadratic c) (4*w*v) w ∧ 4*w*v = 4*(c+1) := by
  let v := -1-w
  have he : quadratic c w = v := by unfold quadratic v; linear_combination hw
  refine ⟨v,?_,?_,he,?_,?_,?_⟩
  · intro h
    have hh : w = -1/2 := by unfold v at h; linear_combination -h/2
    apply hc
    rw [hh] at hw
    linear_combination hw
  · unfold v; linear_combination hw
  · unfold quadratic v; linear_combination hw
  · have hh := (quadratic_deriv c (quadratic c w)).comp w (quadratic_deriv c w)
    rw [he] at hh
    convert hh using 1 <;> ring
  · unfold v; linear_combination -4*hw

theorem cycle_roots (c : ℂ) (hc : c ≠ -3/4) :
    ∃ u v : ℂ, u ≠ v ∧ ∀ w : ℂ, w^2+w+c+1 = 0 ↔ w=u ∨ w=v := by
  let r := (-3-4*c)^((2:ℂ)⁻¹)
  have hr : r^2 = -3-4*c := by
    unfold r
    rw [← Complex.cpow_mul_nat]
    norm_num
  refine ⟨(-1+r)/2, (-1-r)/2, ?_, ?_⟩
  · intro h
    have hz : r = 0 := by linear_combination h
    apply hc
    rw [hz] at hr
    linear_combination hr/4
  · intro w
    have he : w^2+w+c+1 = (w-(-1+r)/2)*(w-(-1-r)/2) := by linear_combination hr/4
    rw [he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

-- M15v4|eq|377|84|eq:period-two-circle|-|eq377|Attracting and neutral multiplier loci, with the boundary as a metric frontier in the complex plane.
theorem eq377 : (∀ c : ℂ, ‖4*(c+1)‖ < 1 ↔ ‖c+1‖ < 1/4) ∧
    frontier {c : ℂ | ‖4*(c+1)‖ < 1} = {c : ℂ | ‖c+1‖ = 1/4} := by
  have hh : ∀ c : ℂ, ‖4*(c+1)‖ < 1 ↔ ‖c+1‖ < 1/4 := by
    intro c; rw [norm_mul]; norm_num <;> constructor <;> intro h <;> linarith
  refine ⟨hh,?_⟩
  have hb : {c : ℂ | ‖4*(c+1)‖ < 1} = Metric.ball (-1) (1/4) := by
    ext c; simp only [Set.mem_ofPred_eq, hh, Metric.mem_ball,dist_eq_norm,sub_neg_eq_add]
  rw [hb, frontier_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
  ext c; simp [Metric.mem_sphere,dist_eq_norm]


private theorem unitPhase_zero : unitPhase 0 = 1 := by simp [unitPhase]
private theorem unitPhase_pi : unitPhase Real.pi = -1 := by simp [phase_parts]
def circleParam (x : ℝ) := -1 + unitPhase x / 4

theorem cardioid_endpoints : mand 0 = 1/4 ∧ mand Real.pi = -3/4 ∧
    quadratic (mand 0) (1/2) = 1/2 ∧ deriv (quadratic (mand 0)) (1/2) = 1 ∧
    quadratic (mand Real.pi) (-1/2) = -1/2 ∧ deriv (quadratic (mand Real.pi)) (-1/2) = -1 ∧
    ∀ w : ℂ, w^2+w+mand Real.pi+1 = (w+1/2)^2 := by
  rw [(quadratic_deriv _ _).deriv,(quadratic_deriv _ _).deriv]
  norm_num [mand,unitPhase_zero,unitPhase_pi,quadratic] <;> intros <;> ring

theorem cardioid_tangent : (∀ x, ‖circleParam x+1‖ = 1/4) ∧
    circleParam 0 = mand Real.pi ∧ HasDerivAt circleParam (Complex.I/4) 0 ∧
    HasDerivAt mand (-Complex.I) Real.pi := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    have hu : ‖unitPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
    unfold circleParam
    rw [show (-1:ℂ)+unitPhase x/4+1=unitPhase x/4 by ring,norm_div,hu]; norm_num
  · rw [cardioid_endpoints.2.1]; norm_num [circleParam,unitPhase_zero]
  · have h := phaseDeriv 0
    rw [unitPhase_zero,mul_one] at h
    exact (h.div_const 4).const_add (-1)
  · have h := (eq371 Real.pi).1
    rw [unitPhase_pi] at h
    convert h using 1 <;> ring


-- M15v4|result|7.26|83|prop:cardioid-special-values|-|prop7_26|All angle identities and the punctured cusp limit, fixed points, two-cycle roots and multipliers, disc boundary, tangency and maximum.
theorem prop7_26 :
    (∀ (x : ℝ), HasDerivAt mand (Complex.I/2*unitPhase x*(1-unitPhase x)) x ∧
    Complex.I/2*unitPhase x*(1-unitPhase x) = Complex.I*pointZero^2*unitPhase x*(unitPhase x-1) ∧
    (deriv mand x = 0 ↔ unitPhase x = 1)) ∧
    (∀ (x : ℝ), (mand x - 1/4).re = Real.sin (x/2)^2 * Real.cos x) ∧
    (∀ (x : ℝ), (mand x - 1/4).im = Real.sin (x/2)^2 * Real.sin x) ∧
    (Tendsto (fun x : ℝ => (mand x-1/4).im^2/(mand x-1/4).re^3) (𝓝[≠] (0:ℝ)) (𝓝 4)) ∧
    (∀ (w c : ℂ), (w^2+c)^2+c-w = (w^2-w+c)*(w^2+w+c+1)) ∧
    (∀ (c : ℂ) (hc : c ≠ -3/4), ∃ u v : ℂ, u ≠ v ∧ ∀ w : ℂ, w^2+w+c+1 = 0 ↔ w=u ∨ w=v) ∧
    (∀ (c w : ℂ) (hc : c ≠ -3/4) (hw : w^2+w+c+1 = 0), ∃ v : ℂ, v ≠ w ∧ v^2+v+c+1 = 0 ∧ quadratic c w = v ∧ quadratic c v = w ∧
      HasDerivAt (quadratic c ∘ quadratic c) (4*w*v) w ∧ 4*w*v = 4*(c+1)) ∧
    ((∀ c : ℂ, ‖4*(c+1)‖ < 1 ↔ ‖c+1‖ < 1/4) ∧
    frontier {c : ℂ | ‖4*(c+1)‖ < 1} = {c : ℂ | ‖c+1‖ = 1/4}) ∧
    (‖mand Real.pi-1/4‖ = 1 ∧ ‖mand Real.pi+pointZero^2/2‖ = 1 ∧
    (Real.pi/2*eulerianSinc Real.pi)^2 = 1 ∧ ∀ x, ‖mand x-1/4‖ ≤ 1) ∧
    (mand 0 = 1/4 ∧ mand Real.pi = -3/4 ∧
    quadratic (mand 0) (1/2) = 1/2 ∧ deriv (quadratic (mand 0)) (1/2) = 1 ∧
    quadratic (mand Real.pi) (-1/2) = -1/2 ∧ deriv (quadratic (mand Real.pi)) (-1/2) = -1 ∧
    ∀ w : ℂ, w^2+w+mand Real.pi+1 = (w+1/2)^2) ∧
    ((∀ x, ‖circleParam x+1‖ = 1/4) ∧
    circleParam 0 = mand Real.pi ∧ HasDerivAt circleParam (Complex.I/4) 0 ∧
    HasDerivAt mand (-Complex.I) Real.pi) :=
  ⟨eq371, eq372, eq373, eq374, eq375, cycle_roots, eq376, eq377, eq378, cardioid_endpoints, cardioid_tangent⟩


/-! Two partial results. Neither is added to the count of complete propositions.
For 5.6 we separate the moment arithmetic from the analytic remainder.
For 15.6 we work on the affine chart, not the projective completion. -/
def jetA (v w : ℝ) := 3*v/2-w/(3*v)
def jetB (v w z : ℝ) := 3*v^2/2-5*w/8+2*z/(45*v)
def jetC (v w z : ℝ) := 21*v^2/4-9*w/4+w^2/(9*v^2)+4*z/(45*v)

theorem sixth_coefficients (v w z : ℝ) (hv : 0 < v) :
    2*v*(jetA v w-3*v/2) = -2*w/3 ∧
    2*v*(jetB v w z-3*v/2*jetA v w+3*v^2/4+w/8) = 4*z/45 ∧
    (jetA v w)^2+2*jetB v w z = jetC v w z := by
  unfold jetA jetB jetC
  constructor
  · field_simp <;> ring
  constructor <;> field_simp <;> ring

def cuspData (a v w z : ℝ) :=
  (32*v^2/a,32*v^2/a*(2*jetA v w),32*v^2/a*jetC v w z)

theorem recover_sixth (a v w z V W Z : ℝ) (ha : 0 < a) (hv : 0 < v) (hV : 0 < V)
    (h : cuspData a v w z = cuspData a V W Z) : v = V ∧ w = W ∧ z = Z := by
  simp only [cuspData,Prod.mk.injEq] at h
  obtain ⟨hc,hq,hh⟩ := h
  have hvv : v = V := by
    field_simp at hc
    nlinarith
  subst V
  have hn : 32*v^2/a ≠ 0 := by positivity
  have he := mul_left_cancel₀ hn hq
  have he' := mul_left_cancel₀ hn hh
  unfold jetA at he
  have hw : w = W := by field_simp at he; linarith
  subst W
  unfold jetC at he'
  have hz : z = Z := by
    field_simp at he'
    have hp : v * (z-Z) = 0 := by linear_combination he' / 144
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hv.ne')
  exact ⟨rfl,rfl,hz⟩

theorem mordell_inverse (u v : ℝ) (h : v^2 = u^3-27) :
    u ≠ 0 ∧ (2*(9+v)/u)^3 + (2*(9-v)/u)^3 = 432 ∧
    36/(2*(9+v)/u+2*(9-v)/u) = u ∧
    9*(2*(9+v)/u-2*(9-v)/u)/(2*(9+v)/u+2*(9-v)/u) = v := by
  have hu : u ≠ 0 := by intro he; rw [he] at h; nlinarith [sq_nonneg v]
  have hs : 2*(9+v)/u+2*(9-v)/u = 36/u := by ring
  refine ⟨hu,?_,?_,?_⟩
  · have he : (2*(9+v))^3+(2*(9-v))^3 = 432*u^3 := by linear_combination 432*h
    rw [div_pow,div_pow,← add_div,he,mul_div_cancel_right₀ _ (pow_ne_zero 3 hu)]
  · rw [hs]; field_simp
  · rw [hs]; field_simp <;> ring

theorem mordell_forward_inverse (x y : ℝ) (h : x^3+y^3=432) :
    2*(9+9*(x-y)/(x+y))/(36/(x+y)) = x ∧ 2*(9-9*(x-y)/(x+y))/(36/(x+y)) = y := by
  have hs : x+y ≠ 0 := by
    intro hz
    rw [show x = -y by linarith] at h
    ring_nf at h
    norm_num at h
  constructor <;> field_simp <;> ring


/-! M15 v4 §15.4–15.5: improper elliptic period integrals. Endpoints have
zero Lebesgue measure. Integrability is proved, not assumed. -/
open Real MeasureTheory
private def periodDomain : Set ℝ := Set.Ioo 0 (π/2)
private def sqSin (t : ℝ) : ℝ := Real.sin t ^ 2
private def periodK (k : ℝ) : ℝ := ∫ t in periodDomain, (Real.sqrt (1-k^2*sqSin t))⁻¹
private def periodWeight (d b t : ℝ) : ℝ := 2 / Real.sqrt (d-b*sqSin t)

private theorem period_bounds {t : ℝ} (ht : t ∈ periodDomain) :
    0 < Real.sin t ∧ 0 < Real.cos t ∧ 0 < sqSin t ∧ sqSin t < 1 := by
  have hpi := Real.pi_pos
  have ht0 : 0<t := ht.1
  have ht1 : t<π/2 := ht.2
  have hs := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,ht1⟩)
  refine ⟨hs,hc,?_,?_⟩
  · unfold sqSin; positivity
  · unfold sqSin
    have hc2 : 0 < Real.cos t ^ 2 := by positivity
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem sqSin_inj : Set.InjOn sqSin periodDomain := by
  intro t ht u hu he
  have h1 := (period_bounds ht).1
  have h2 := (period_bounds hu).1
  unfold sqSin at he
  have hp : (Real.sin t-Real.sin u)*(Real.sin t+Real.sin u)=0 := by nlinarith only [he]
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (by positivity))
  exact Real.strictMonoOn_sin.injOn ⟨by linarith [ht.1,Real.pi_pos],ht.2.le⟩
    ⟨by linarith [hu.1,Real.pi_pos],hu.2.le⟩ heq

private theorem sqSin_surj {v : ℝ} (hv : 0<v) (hv' : v<1) :
    ∃ t ∈ periodDomain, sqSin t=v := by
  have hr := Real.sqrt_pos.2 hv
  have hr' : Real.sqrt v < 1 := by nlinarith [Real.sq_sqrt hv.le]
  refine ⟨Real.arcsin (Real.sqrt v),⟨Real.arcsin_pos.mpr hr,Real.arcsin_lt_pi_div_two.mpr hr'⟩,?_⟩
  unfold sqSin
  rw [Real.sin_arcsin (by linarith) hr'.le,Real.sq_sqrt hv.le]

private theorem periodWeight_integrable (d b : ℝ) (hb : 0<b) (hbd : b<d) :
    IntegrableOn (periodWeight d b) periodDomain := by
  have hcont : ContinuousOn (periodWeight d b) (Set.Icc 0 (π/2)) := by
    unfold periodWeight sqSin
    apply continuousOn_const.div
    · fun_prop
    · intro t ht
      apply (Real.sqrt_pos.2 _).ne'
      have hs : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hs)]
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private theorem periodWeight_K (d b : ℝ) (hb : 0<b) (hbd : b<d) :
    (∫ t in periodDomain, periodWeight d b t) = 2/Real.sqrt d * periodK (Real.sqrt (b/d)) := by
  have hd : 0<d := by linarith
  unfold periodK
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hm : 0<1-b/d*sqSin t := by
    have hs := (period_bounds ht).2.2.2
    have hb' : b/d<1 := (div_lt_iff₀ hd).2 (by simpa using hbd)
    have hv : 0<sqSin t := (period_bounds ht).2.2.1
    have hq : 0<b/d := div_pos hb hd
    nlinarith [mul_pos hq (sub_pos.mpr hs)]
  unfold periodWeight
  rw [Real.sq_sqrt (div_nonneg hb.le hd.le)]
  rw [show d-b*sqSin t=d*(1-b/d*sqSin t) by field_simp [hd.ne'] <;> ring, Real.sqrt_mul hd.le]
  field_simp [(Real.sqrt_pos.2 hd).ne', (Real.sqrt_pos.2 hm).ne'] <;> ring

private theorem periodChange (d b : ℝ) (hb : 0<b) (hbd : b<d)
    (f f' g : ℝ → ℝ) (s : Set ℝ)
    (himage : f '' periodDomain = s) (hinj : Set.InjOn f periodDomain)
    (hder : ∀ t ∈ periodDomain, HasDerivAt f (f' t) t)
    (hw : ∀ t ∈ periodDomain, |f' t| * g (f t) = periodWeight d b t) :
    IntegrableOn g s ∧ (∫ x in s, g x) = 2/Real.sqrt d * periodK (Real.sqrt (b/d)) := by
  have hder' : ∀ t ∈ periodDomain, HasDerivWithinAt f (f' t) periodDomain t :=
    fun t ht => (hder t ht).hasDerivWithinAt
  have hm : MeasurableSet periodDomain := measurableSet_Ioo
  have hEq : Set.EqOn (fun t => |f' t| • g (f t)) (periodWeight d b) periodDomain := by
    intro t ht; simpa only [smul_eq_mul] using hw t ht
  constructor
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul hm hder' hinj g]
    exact (integrableOn_congr_fun hEq hm).2 (periodWeight_integrable d b hb hbd)
  · rw [← himage,integral_image_eq_integral_abs_deriv_smul hm hder' hinj g,
      setIntegral_congr_fun hm hEq,periodWeight_K d b hb hbd]

private def lorentzSub (x0 xp t : ℝ) := x0+(xp-x0)/sqSin t
private def lorentzJac (x0 xp t : ℝ) := -2*(xp-x0)*Real.cos t/(Real.sin t)^3
private def euclidSub (xm xp t : ℝ) := xp-(xp-xm)*sqSin t
private def euclidJac (xm xp t : ℝ) := -2*(xp-xm)*Real.sin t*Real.cos t

private theorem lorentzSub_image (x0 xp : ℝ) (h : x0<xp) :
    lorentzSub x0 xp '' periodDomain = Set.Ioi xp := by
  ext x; constructor
  · rintro ⟨t,ht,rfl⟩
    have ⟨_,_,hs,hs'⟩ := period_bounds ht
    change xp < x0+(xp-x0)/sqSin t
    have hh : xp-x0<(xp-x0)/sqSin t := (lt_div_iff₀ hs).2 (by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hs')])
    linarith
  · intro hx
    have hx' : 0<x-x0 := by linarith [show xp<x from hx]
    have hv : 0<(xp-x0)/(x-x0) := div_pos (sub_pos.mpr h) hx'
    have hv' : (xp-x0)/(x-x0)<1 := (div_lt_iff₀ hx').2 (by linarith [show xp<x from hx])
    obtain ⟨t,ht,he⟩ := sqSin_surj hv hv'
    refine ⟨t,ht,?_⟩
    unfold lorentzSub
    rw [he]
    field_simp [ne_of_gt hx',sub_ne_zero.mpr h.ne'] <;> ring

private theorem lorentzSub_inj (x0 xp : ℝ) (h : x0<xp) :
    Set.InjOn (lorentzSub x0 xp) periodDomain := by
  intro t ht u hu he
  have hs := (period_bounds ht).2.2.1
  have hs' := (period_bounds hu).2.2.1
  have hh : (xp-x0)/sqSin t=(xp-x0)/sqSin u := by unfold lorentzSub at he; linarith only [he]
  apply sqSin_inj ht hu
  field_simp [hs.ne',hs'.ne'] at hh
  have hp : (xp-x0)*(sqSin t-sqSin u)=0 := by linear_combination -hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h.ne'))

private theorem euclidSub_image (xm xp : ℝ) (h : xm<xp) :
    euclidSub xm xp '' periodDomain = Set.Ioo xm xp := by
  ext x; constructor
  · rintro ⟨t,ht,rfl⟩
    have ⟨_,_,hs,hs'⟩ := period_bounds ht
    change xm < xp-(xp-xm)*sqSin t ∧ xp-(xp-xm)*sqSin t < xp
    constructor <;> nlinarith [mul_pos (sub_pos.mpr h) hs,mul_pos (sub_pos.mpr h) (sub_pos.mpr hs')]
  · intro hx
    have hv : 0<(xp-x)/(xp-xm) := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr h)
    have hv' : (xp-x)/(xp-xm)<1 := (div_lt_iff₀ (sub_pos.mpr h)).2 (by linarith [hx.1])
    obtain ⟨t,ht,he⟩ := sqSin_surj hv hv'
    refine ⟨t,ht,?_⟩
    unfold euclidSub
    rw [he]
    field_simp [sub_ne_zero.mpr h.ne'] <;> ring

private theorem euclidSub_inj (xm xp : ℝ) (h : xm<xp) :
    Set.InjOn (euclidSub xm xp) periodDomain := by
  intro t ht u hu he
  apply sqSin_inj ht hu
  unfold euclidSub at he
  have hp : (xp-xm)*(sqSin t-sqSin u)=0 := by linear_combination -he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h.ne'))

private theorem lorentzSub_der (x0 xp t : ℝ) (ht : t ∈ periodDomain) :
    HasDerivAt (lorentzSub x0 xp) (lorentzJac x0 xp t) t := by
  have hs := (period_bounds ht).1
  have H := ((hasDerivAt_const t (xp-x0)).div ((Real.hasDerivAt_sin t).pow 2) (by positivity : Real.sin t ^ 2 ≠ 0)).const_add x0
  change HasDerivAt (lorentzSub x0 xp) _ t at H
  simp only [Pi.pow_apply] at H
  convert H using 1 <;> unfold lorentzJac <;> field_simp [hs.ne'] <;> ring

private theorem euclidSub_der (xm xp t : ℝ) : HasDerivAt (euclidSub xm xp) (euclidJac xm xp t) t := by
  have H := (((Real.hasDerivAt_sin t).pow 2).const_mul (xp-xm)).const_sub xp
  change HasDerivAt (euclidSub xm xp) _ t at H
  convert H using 1 <;> unfold euclidJac <;> ring

private theorem jacRatio (A H : ℝ) (hA : 0<A) (hH : 0<H) :
    |-2*A| * (Real.sqrt (A^2*H))⁻¹ = 2/Real.sqrt H := by
  rw [abs_of_neg (by linarith),Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq hA.le]
  field_simp [hA.ne', (Real.sqrt_pos.2 hH).ne'] <;> ring

-- M15v4|eq|1289|290|eq:grav-KL|-|eq1289|Actual integrable exterior period via injective sin-squared substitution, with complete elliptic integral in the modulus convention.
theorem eq1289 (c x0 xm xp : ℝ) (hm : x0<xm) (hp : xm<xp)
    (hfac : ∀ x : ℝ, GravitationalEllipticAlgebra20261201.P x c=(x-x0)*(x-xm)*(x-xp)) :
    IntegrableOn (fun x => (Real.sqrt (GravitationalEllipticAlgebra20261201.P x c))⁻¹) (Set.Ioi xp) ∧
    (∫ x in Set.Ioi xp, (Real.sqrt (GravitationalEllipticAlgebra20261201.P x c))⁻¹) =
      2/Real.sqrt (xp-x0) * periodK (Real.sqrt ((xm-x0)/(xp-x0))) := by
  have hd : 0<xp-x0 := by linarith
  apply periodChange (xp-x0) (xm-x0) (sub_pos.mpr hm) (by linarith)
    (lorentzSub x0 xp) (lorentzJac x0 xp) _ _ (lorentzSub_image x0 xp (by linarith))
    (lorentzSub_inj x0 xp (by linarith)) (fun t ht => lorentzSub_der x0 xp t ht)
  intro t ht
  have ⟨hs,hcos,hsq,hsq'⟩ := period_bounds ht
  let A := (xp-x0)*Real.cos t/(Real.sin t)^3
  let H := xp-x0-(xm-x0)*sqSin t
  have hA : 0<A := by dsimp [A]; positivity
  have hH : 0<H := by dsimp [H]; nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hsq')]
  have he : GravitationalEllipticAlgebra20261201.P (lorentzSub x0 xp t) c=A^2*H := by
    have h0 : lorentzSub x0 xp t-x0=(xp-x0)/Real.sin t^2 := by unfold lorentzSub sqSin; ring
    have h1 : lorentzSub x0 xp t-xm=H/Real.sin t^2 := by
      unfold lorentzSub H sqSin; field_simp [hs.ne'] <;> ring
    have h2 : lorentzSub x0 xp t-xp=(xp-x0)*Real.cos t^2/Real.sin t^2 := by
      rw [show Real.cos t^2=1-Real.sin t^2 by nlinarith [Real.sin_sq_add_cos_sq t]]
      unfold lorentzSub sqSin; field_simp [hs.ne'] <;> ring
    rw [hfac,h0,h1,h2]
    unfold A
    field_simp [hs.ne'] <;> ring
  rw [he]
  change |-2*(xp-x0)*Real.cos t/(Real.sin t)^3| * (Real.sqrt (A^2*H))⁻¹=2/Real.sqrt H
  rw [show -2*(xp-x0)*Real.cos t/(Real.sin t)^3= -2*A by unfold A; ring]
  exact jacRatio A H hA hH

-- M15v4|eq|1290|290|eq:grav-KE|-|eq1290|Actual integrable bounded period via the complementary sin-squared substitution; complementary modulus is sqrt((xp-xm)/(xp-x0)).
theorem eq1290 (c x0 xm xp : ℝ) (hm : x0<xm) (hp : xm<xp)
    (hfac : ∀ x : ℝ, GravitationalEllipticAlgebra20261201.P x c=(x-x0)*(x-xm)*(x-xp)) :
    IntegrableOn (fun x => (Real.sqrt (-GravitationalEllipticAlgebra20261201.P x c))⁻¹) (Set.Ioo xm xp) ∧
    (∫ x in Set.Ioo xm xp, (Real.sqrt (-GravitationalEllipticAlgebra20261201.P x c))⁻¹) =
      2/Real.sqrt (xp-x0) * periodK (Real.sqrt (1-(xm-x0)/(xp-x0))) := by
  have hd : 0<xp-x0 := by linarith
  rw [show 1-(xm-x0)/(xp-x0)=(xp-xm)/(xp-x0) by field_simp [hd.ne'] <;> ring]
  apply periodChange (xp-x0) (xp-xm) (sub_pos.mpr hp) (by linarith)
    (euclidSub xm xp) (euclidJac xm xp) _ _ (euclidSub_image xm xp hp)
    (euclidSub_inj xm xp hp) (fun t _ => euclidSub_der xm xp t)
  intro t ht
  have ⟨hs,hcos,hsq,hsq'⟩ := period_bounds ht
  let A := (xp-xm)*Real.sin t*Real.cos t
  let H := xp-x0-(xp-xm)*sqSin t
  have hA : 0<A := by dsimp [A]; positivity
  have hH : 0<H := by dsimp [H]; nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hsq')]
  have he : -GravitationalEllipticAlgebra20261201.P (euclidSub xm xp t) c=A^2*H := by
    have h0 : euclidSub xm xp t-x0=H := by unfold euclidSub H; ring
    have h1 : euclidSub xm xp t-xm=(xp-xm)*Real.cos t^2 := by
      rw [show Real.cos t^2=1-Real.sin t^2 by nlinarith [Real.sin_sq_add_cos_sq t]]
      unfold euclidSub sqSin; ring
    have h2 : euclidSub xm xp t-xp= -(xp-xm)*Real.sin t^2 := by unfold euclidSub sqSin; ring
    rw [hfac,h0,h1,h2]
    unfold A
    ring
  rw [he]
  change |-2*(xp-xm)*Real.sin t*Real.cos t| * (Real.sqrt (A^2*H))⁻¹=2/Real.sqrt H
  rw [show -2*(xp-xm)*Real.sin t*Real.cos t= -2*A by unfold A; ring]
  exact jacRatio A H hA hH

-- M15v4|eq|1293|290|eq:grav-eq-scaled|-|eq1293|Actual rescaling of differentiated Weierstrass solution with positive real sixth root of G, on r>0.
theorem eq1293 (r ζ : ℝ) (w : ℝ → ℝ) (hr : 0<r)
    (G : ℝ) (hG : G=8*(1+2*r)/27) (b : ℝ) (hb : b=G^(1/6:ℝ))
    (hd : DifferentiableAt ℝ w (ζ/b))
    (hw : (deriv w (ζ/b))^2 = 4*w (ζ/b)^3-(4/3)*w (ζ/b)-G) :
    (deriv (fun q : ℝ => w (q/b)/b^2) ζ)^2 =
      4*(w (ζ/b)/b^2)^3-4*(w (ζ/b)/b^2)/(3*G^(2/3:ℝ))-1 := by
  have hg : 0<G := by rw [hG]; positivity
  have hbp : 0<b := by rw [hb]; positivity
  have hb6 : b^6=G := by
    rw [hb,←Real.rpow_mul_natCast hg.le]
    norm_num
  have hb4 : b^4=G^(2/3:ℝ) := by
    rw [hb,←Real.rpow_mul_natCast hg.le]
    norm_num
  have ht : HasDerivAt (fun q : ℝ => q/b) (1/b) ζ := by simpa using (hasDerivAt_id ζ).div_const b
  have H := (hd.hasDerivAt.comp ζ ht).div_const (b^2)
  have he : deriv (fun q : ℝ => w (q/b)/b^2) ζ=deriv w (ζ/b)/b^3 := by
    rw [show deriv (fun q : ℝ => w (q/b)/b^2) ζ=(deriv w (ζ/b)*(1/b))/(b^2) from H.deriv]
    field_simp [hbp.ne'] <;> ring
  rw [he,div_pow,hw,←hb4,←hb6]
  field_simp [hbp.ne'] <;> ring

end Manuscript15.ReviewV4
end

#print axioms Manuscript15.ReviewV4.eq371
#print axioms Manuscript15.ReviewV4.eq376
#print axioms Manuscript15.ReviewV4.cycle_roots
#print axioms Manuscript15.ReviewV4.eq377
#print axioms Manuscript15.ReviewV4.cardioid_endpoints
#print axioms Manuscript15.ReviewV4.cardioid_tangent
#print axioms Manuscript15.ReviewV4.prop7_26
#print axioms Manuscript15.ReviewV4.sixth_coefficients
#print axioms Manuscript15.ReviewV4.recover_sixth
#print axioms Manuscript15.ReviewV4.mordell_inverse
#print axioms Manuscript15.ReviewV4.mordell_forward_inverse

noncomputable section
namespace Manuscript15.ReviewV4
open Real Filter Topology Matrix

/-! Newtonian two-source reconstruction, M15 v4 pp. 278–287.
The two equal fixed sources are at (-a,0) and (a,0).
The source strength K represents G_N m; no dynamical equilibrium is assumed.
-/
def cmN : ℝ := Real.sqrt (5/2)
def kapN : ℝ := 4/(5*Real.sqrt 5)
def fieldN (K a : ℝ) : ℝ × ℝ :=
  (-(K*(2*a)/(Real.sqrt ((2*a)^2+a^2))^3),
   -(K*a/(Real.sqrt ((2*a)^2+a^2))^3 + K*a/(Real.sqrt (a^2))^3))

private theorem sq5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
private theorem sqCM : cmN^2 = 5/2 := Real.sq_sqrt (by norm_num)
private theorem cmPos : 0 < cmN := Real.sqrt_pos.2 (by norm_num)
private theorem rt5Pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
private theorem cmTwo : Real.sqrt 2 * cmN = Real.sqrt 5 := by
  unfold cmN
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1 <;> norm_num
private theorem cmCube : Real.sqrt 8*cmN^3 = 5*Real.sqrt 5 := by
  have h8 : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ) = 4*2 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  rw [h8]
  calc
    2*Real.sqrt 2*cmN^3 = 2*(Real.sqrt 2*cmN)*cmN^2 := by ring
    _ = 5*Real.sqrt 5 := by rw [cmTwo,sqCM]; ring
private theorem apexHalf : Real.cos (apex/2) = 2/Real.sqrt 5 ∧
    Real.sin (apex/2) = 1/Real.sqrt 5 := by
  have hv : apex/2 = Real.arctan (1/2) := by unfold apex; ring
  have h : Real.sqrt (1+(1/2:ℝ)^2) = Real.sqrt 5/2 := by
    rw [show 1+(1/2:ℝ)^2 = 5/4 by norm_num, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  rw [hv, Real.cos_arctan, Real.sin_arctan, h]
  constructor <;> field_simp <;> ring

-- The two real components are the real and imaginary parts of a mode.
-- M15v4|eq|1363|303|eq:grav-scalar-Lenergy-d|-|eq1363|Differentiate the scalar energy at a positive scale factor using 1357 for both components.
theorem eq1363 (a x y u v : ℝ → ℝ) (t H k L : ℝ) (ha : 0 < a t)
    (h : HasDerivAt a (H*a t) t) (hx : HasDerivAt x (u t) t) (hy : HasDerivAt y (v t) t)
    (hu : HasDerivAt u (-7*H*u t-((k-8)/a t^2+6/L^2)*x t) t)
    (hv : HasDerivAt v (-7*H*v t-((k-8)/a t^2+6/L^2)*y t) t) :
    HasDerivAt (fun s => (u s^2+v s^2)+((k-8)/a s^2+6/L^2)*(x s^2+y s^2))
      (-14*H*(u t^2+v t^2)-2*H*(k-8)/a t^2*(x t^2+y t^2)) t := by
  have hw : HasDerivAt (fun s => (k-8)/a s^2+6/L^2) (-2*H*(k-8)/a t^2) t := by
    convert (((hasDerivAt_const t (k-8)).div (h.pow 2) (pow_ne_zero 2 ha.ne')).add_const (6/L^2)) using 1 <;> simp only [Pi.pow_apply, Pi.add_apply] <;> field_simp <;> ring
  convert ((hu.pow 2).add (hv.pow 2)).add (hw.mul ((hx.pow 2).add (hy.pow 2))) using 1 <;> simp only [Pi.pow_apply, Pi.add_apply] <;> ring

-- M15v4|eq|1364|303|eq:grav-tensor-Lenergy-d|-|eq1364|Differentiate the tensor energy along both components of 1358 including the derivative of the kinetic weight.
theorem eq1364 (a x y u v : ℝ → ℝ) (t H k : ℝ) (ha : 0 < a t)
    (h : HasDerivAt a (H*a t) t) (hx : HasDerivAt x (u t) t) (hy : HasDerivAt y (v t) t)
    (hu : HasDerivAt u (-3*H*u t-k/a t^2*x t) t)
    (hv : HasDerivAt v (-3*H*v t-k/a t^2*y t) t) :
    HasDerivAt (fun s => a s^2*(u s^2+v s^2)+k*(x s^2+y s^2))
      (-4*H*a t^2*(u t^2+v t^2)) t := by
  convert ((h.pow 2).mul ((hu.pow 2).add (hv.pow 2))).add
    (((hx.pow 2).add (hy.pow 2)).const_mul k) using 1 <;> simp only [Pi.pow_apply, Pi.add_apply] <;> field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1363
#print axioms Manuscript15.ReviewV4.eq1364

structure BounceModeV4 where
  a : ℝ → ℝ
  H : ℝ → ℝ
  k : ℝ
  L : ℝ
  ha : ∀ t, 0 < a t
  hk : 8 ≤ k
  hL : 0 < L
  da : ∀ t, HasDerivAt a (H t*a t) t
  past : ∀ t, t ≤ 0 → H t ≤ 0
  future : ∀ t, 0 ≤ t → 0 ≤ H t

structure ModePairV4 (B : BounceModeV4) (γ : ℝ) (q : ℝ → ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  dx : ∀ t, HasDerivAt x (u t) t
  dy : ∀ t, HasDerivAt y (v t) t
  du : ∀ t, HasDerivAt u (-γ*B.H t*u t-q t*x t) t
  dv : ∀ t, HasDerivAt v (-γ*B.H t*v t-q t*y t) t

def modePeakV4 (E : ℝ → ℝ) := MonotoneOn E (Set.Iic 0) ∧ AntitoneOn E (Set.Ici 0)

theorem modePeakV4_bound {E : ℝ → ℝ} (h : modePeakV4 E) (t : ℝ) : E t ≤ E 0 := by
  rcases le_total t 0 with ht | ht
  · exact h.1 (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
  · exact h.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

theorem modePeakV4_of_loss (B : BounceModeV4) (E D : ℝ → ℝ) (hd : ∀ t, 0 ≤ D t)
    (he : ∀ t, HasDerivAt E (-(B.H t)*D t) t) : modePeakV4 E := by
  have h : Differentiable ℝ E := fun t => (he t).differentiableAt
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Iic _) h.continuous.continuousOn h.differentiableOn
    intro t ht
    rw [(he t).deriv]
    exact mul_nonneg (neg_nonneg.mpr (B.past t (Set.mem_Iic.mp (interior_subset ht)))) (hd t)
  · apply antitoneOn_of_deriv_nonpos (convex_Ici _) h.continuous.continuousOn h.differentiableOn
    intro t ht
    rw [(he t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (B.future t (Set.mem_Ici.mp (interior_subset ht)))) (hd t)

abbrev ScalarBounceV4 (B : BounceModeV4) := ModePairV4 B 7 (fun t => (B.k-8)/B.a t^2+6/B.L^2)
abbrev TensorBounceV4 (B : BounceModeV4) := ModePairV4 B 3 (fun t => B.k/B.a t^2)

def scalarEV4 (B : BounceModeV4) (f : ScalarBounceV4 B) (t : ℝ) :=
  (f.u t^2+f.v t^2)+((B.k-8)/B.a t^2+6/B.L^2)*(f.x t^2+f.y t^2)
def tensorEV4 (B : BounceModeV4) (f : TensorBounceV4 B) (t : ℝ) :=
  B.a t^2*(f.u t^2+f.v t^2)+B.k*(f.x t^2+f.y t^2)

-- M15v4|eq|1359|302|eq:grav-scalar-Lenergy|-|eq1359|Nonnegative scalar energy monotone on each time branch from the mode equation.
theorem eq1359 (B : BounceModeV4) (f : ScalarBounceV4 B) :
    (∀ t, 0 ≤ scalarEV4 B f t) ∧ modePeakV4 (scalarEV4 B f) := by
  have hk := sub_nonneg.mpr B.hk
  constructor
  · intro t; unfold scalarEV4; positivity
  apply modePeakV4_of_loss B _ (fun t => 14*(f.u t^2+f.v t^2)+2*(B.k-8)/B.a t^2*(f.x t^2+f.y t^2))
  · intro t; positivity
  intro t
  convert eq1363 B.a f.x f.y f.u f.v t (B.H t) B.k B.L (B.ha t) (B.da t) (f.dx t) (f.dy t) (f.du t) (f.dv t) using 1 <;> first | rfl | ring

-- M15v4|eq|1360|302|eq:grav-tensor-Lenergy|-|eq1360|Nonnegative tensor energy monotone on each time branch from the mode equation.
theorem eq1360 (B : BounceModeV4) (f : TensorBounceV4 B) :
    (∀ t, 0 ≤ tensorEV4 B f t) ∧ modePeakV4 (tensorEV4 B f) := by
  have hk : 0 < B.k := lt_of_lt_of_le (by norm_num) B.hk
  constructor
  · intro t; unfold tensorEV4; positivity
  apply modePeakV4_of_loss B _ (fun t => 4*B.a t^2*(f.u t^2+f.v t^2))
  · intro t; positivity
  intro t
  convert eq1364 B.a f.x f.y f.u f.v t (B.H t) B.k (B.ha t) (B.da t) (f.dx t) (f.dy t) (f.du t) (f.dv t) using 1 <;> first | rfl | ring

-- M15v4|eq|1361|302|eq:grav-scalar-bound|-|eq1361|Control the complex scalar amplitude by the bounce energy for every real time.
theorem eq1361 (B : BounceModeV4) (f : ScalarBounceV4 B) (t : ℝ) :
    f.x t^2+f.y t^2 ≤ B.L^2/6*scalarEV4 B f 0 := by
  have hk := sub_nonneg.mpr B.hk
  have hL := B.hL
  have h := modePeakV4_bound (eq1359 B f).2 t
  have hs : 6/B.L^2*(f.x t^2+f.y t^2) ≤ scalarEV4 B f t := by
    unfold scalarEV4
    linarith only [sq_nonneg (f.u t),sq_nonneg (f.v t),show 0 ≤ (B.k-8)/B.a t^2*(f.x t^2+f.y t^2) by positivity]
  calc
    _ = B.L^2/6*(6/B.L^2*(f.x t^2+f.y t^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans h) (by positivity)

-- M15v4|eq|1362|303|eq:grav-tensor-bound|-|eq1362|Control the complex tensor amplitude by the bounce energy for every real time.
theorem eq1362 (B : BounceModeV4) (f : TensorBounceV4 B) (t : ℝ) :
    f.x t^2+f.y t^2 ≤ tensorEV4 B f 0/B.k := by
  have hk : 0 < B.k := lt_of_lt_of_le (by norm_num) B.hk
  apply (le_div_iff₀ hk).2
  apply le_trans _ (modePeakV4_bound (eq1360 B f).2 t)
  unfold tensorEV4
  rw [mul_comm _ B.k]
  exact le_add_of_nonneg_left (by positivity)

-- M15v4|result|15.10|302|prop:grav-linear-mode-bounds|-|prop15_10|Two-sided monotonicity, positivity and both global amplitude bounds for every k squared at least eight under the bounce and linear mode hypotheses.
theorem prop15_10 (B : BounceModeV4) (f : ScalarBounceV4 B) (g : TensorBounceV4 B) :
    ((∀ t, 0 ≤ scalarEV4 B f t) ∧ modePeakV4 (scalarEV4 B f)) ∧
    ((∀ t, 0 ≤ tensorEV4 B g t) ∧ modePeakV4 (tensorEV4 B g)) ∧
    ∀ t, f.x t^2+f.y t^2 ≤ B.L^2/6*scalarEV4 B f 0 ∧ g.x t^2+g.y t^2 ≤ tensorEV4 B g 0/B.k :=
  ⟨eq1359 B f,eq1360 B g,fun t => ⟨eq1361 B f t,eq1362 B g t⟩⟩

#print axioms Manuscript15.ReviewV4.modePeakV4_bound
#print axioms Manuscript15.ReviewV4.modePeakV4_of_loss
#print axioms Manuscript15.ReviewV4.eq1359
#print axioms Manuscript15.ReviewV4.eq1360
#print axioms Manuscript15.ReviewV4.eq1361
#print axioms Manuscript15.ReviewV4.eq1362
#print axioms Manuscript15.ReviewV4.prop15_10

-- M15v4|eq|1249|279|eq:agnesi-newton-superposition|-|eq1249|Newtonian force vectors evaluated using the two actual displacement lengths.
theorem eq1249 (K a : ℝ) (ha : 0<a) : fieldN K a =
    (-K/a^2*(2/(5*Real.sqrt 5)), -K/a^2*(1+1/(5*Real.sqrt 5))) := by
  have hr : Real.sqrt ((2*a)^2+a^2) = Real.sqrt 5*a := by
    rw [show (2*a)^2+a^2 = 5*a^2 by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_sq_eq_abs, abs_of_pos ha]
  have hc : (Real.sqrt 5)^3 = 5*Real.sqrt 5 := by
    calc
      (Real.sqrt 5)^3 = (Real.sqrt 5)^2*Real.sqrt 5 := by ring
      _ = 5*Real.sqrt 5 := by rw [sq5]
  unfold fieldN
  rw [hr, Real.sqrt_sq_eq_abs, abs_of_pos ha, mul_pow, hc]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

-- M15v4|eq|1246|279|eq:agnesi-newton-CM|-|eq1246|Explicit field from both centres in the C_M normalisation.
theorem eq1246 (K a : ℝ) (ha : 0<a) : fieldN K a =
    (-K/a^2*(1/(Real.sqrt 5*cmN^2)), -K/a^2*(1+1/(Real.sqrt 8*cmN^3))) := by
  rw [eq1249 K a ha,sqCM,cmCube]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

-- M15v4|eq|1247|279|eq:agnesi-newton-kappa|-|eq1247|The curvature parameter has the explicit value of equation 408.
theorem eq1247 (K a : ℝ) (ha : 0<a) : fieldN K a =
    (-K/a^2*(kapN/2), -K/a^2*(1+kapN/4)) := by
  rw [eq1249 K a ha]
  unfold kapN
  apply Prod.ext <;> dsimp <;> ring

-- M15v4|eq|1248|279|eq:agnesi-newton-angle|-|eq1248|The same field expressed in the actual half-angle of the modular triple.
theorem eq1248 (K a : ℝ) (ha : 0<a) : fieldN K a =
    (-K/a^2*(1/5*Real.cos (apex/2)), -K/a^2*(1+1/5*Real.sin (apex/2))) := by
  rw [eq1249 K a ha,apexHalf.1,apexHalf.2]
  apply Prod.ext <;> dsimp <;> ring

-- M15v4|result|15.1|278|prop:agnesi-newton-curvature|-|prop15_1|All three vector representations for equal fixed sources, with C_M, curvature value and half-angle identified explicitly.
theorem prop15_1 (K a : ℝ) (ha : 0<a) (_hK : 0<K) :
    fieldN K a = (-K/a^2*(1/(Real.sqrt 5*cmN^2)), -K/a^2*(1+1/(Real.sqrt 8*cmN^3))) ∧
    fieldN K a = (-K/a^2*(kapN/2), -K/a^2*(1+kapN/4)) ∧
    fieldN K a = (-K/a^2*(1/5*Real.cos (apex/2)), -K/a^2*(1+1/5*Real.sin (apex/2))) :=
  ⟨eq1246 K a ha,eq1247 K a ha,eq1248 K a ha⟩

-- M15v4|eq|1250|279|eq:agnesi-newton-resultant-angle|-|eq1250|For positive source strength the ratio of horizontal to vertical acceleration is the tangent of the actual angle from downward vertical.
theorem eq1250 (K a : ℝ) (ha : 0<a) (hK : 0<K) :
    (fieldN K a).1/(fieldN K a).2 = 2/(1+5*Real.sqrt 5) ∧ 2/(1+5*Real.sqrt 5) < 1 := by
  have h5 : 1 < Real.sqrt 5 := by nlinarith [sq5,rt5Pos]
  constructor
  · rw [eq1249 K a ha]
    dsimp
    have hden : 1+1/(5*Real.sqrt 5) ≠ 0 := by positivity
    have hden' : 1+5*Real.sqrt 5 ≠ 0 := by positivity
    field_simp <;> ring
  · apply (div_lt_iff₀ (by positivity : 0<1+5*Real.sqrt 5)).2
    linarith

-- M15v4|eq|1252|280|eq:agnesi-newton-lagrange-CM|-|eq1252|The first two Lagrange values are sqrt 5 and sqrt 8 as specified in the text; the theorem checks their normalisation.
theorem eq1252 : cmN = 2*(Real.sqrt 5/Real.sqrt 8) := by
  have h8 : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  rw [h8, ← cmTwo]
  field_simp <;> ring

def chartAV4 (a m d z : ℝ) := -(m*a^2*(d+9*z))/(2*d)
def chartBV4 (H m d z : ℝ) := 3*z*m/(d*H)
def chartCV4 (a H m d x : ℝ) := m/(2*a^2*d)-3*(1-x)/(2*a^2*d*H^2)
def chartQV4 (a H d z : ℝ) := (-3*z)/(2*a^2*H*(d+9*z))

-- M15v4|eq|1372|304|eq:grav-antipodal-K|-|eq1372|Invert the first-order kinetic coefficient and prove positivity of the regular weight.
theorem eq1372 (a m d z : ℝ) (ha : 0 < a) (hm : 8 ≤ m) (hd : d=m-3) (hz : 0 ≤ z) :
    -1/(4*chartAV4 a m d z)=d/(2*m*a^2*(d+9*z)) ∧ 0 < d/(2*m*a^2*(d+9*z)) := by
  have hp : 0 < m := by linarith
  have h : 0 < d := by linarith
  unfold chartAV4
  constructor
  · field_simp <;> ring
  · positivity

theorem chartRatioV4 (a H m d z : ℝ) (ha : 0 < a) (hh : H ≠ 0) (hm : 0 < m)
    (hd : 0 < d) (hz : 0 ≤ z) : chartBV4 H m d z/(4*chartAV4 a m d z)=chartQV4 a H d z := by
  unfold chartBV4 chartAV4 chartQV4
  field_simp <;> ring

def chartSlopeV4 (a H d z x : ℝ) :=
  ((-3*(-4*H*z))*(2*a^2*H*(d+9*z))-(-3*z)*
    ((2*(2*a*(H*a))*H+2*a^2*(-x+2*z))*(d+9*z)+2*a^2*H*(9*(-4*H*z)))) /
    (2*a^2*H*(d+9*z))^2

theorem chartDerivativeV4 (a H z : ℝ → ℝ) (t d x : ℝ) (ha : 0 < a t) (hh : H t ≠ 0)
    (hd : 0 < d) (hz : 0 ≤ z t) (da : HasDerivAt a (H t*a t) t)
    (dh : HasDerivAt H (-x+2*z t) t) (dz : HasDerivAt z (-4*H t*z t) t) :
    HasDerivAt (fun s => chartQV4 (a s) (H s) d (z s)) (chartSlopeV4 (a t) (H t) d (z t) x) t := by
  have hn : 2*a t^2*H t*(d+9*z t) ≠ 0 := by positivity
  convert (dz.const_mul (-3)).div ((((da.pow 2).const_mul 2).mul dh).mul
    ((hasDerivAt_const t d).add (dz.const_mul 9))) hn using 1
  all_goals try rfl
  all_goals simp only [chartSlopeV4,chartQV4,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,Pi.div_apply] <;> ring

set_option maxHeartbeats 1200000 in
-- M15v4|eq|1374|304|eq:grav-antipodal-cancellation|-|eq1374|Compute the entire off-constraint residual before imposing the Euclidean Friedmann relation.
theorem eq1374 (a H m d z x : ℝ) (ha : 0 < a) (hh : H ≠ 0) (hm : 8 ≤ m)
    (hd : d=m-3) (hz : 0 ≤ z) :
    chartCV4 a H m d x - chartBV4 H m d z^2/(4*chartAV4 a m d z) - chartSlopeV4 a H d z x -
    d*(d-3*z)/(2*a^2*(d+9*z)^2) = 3*(d*z+d+9*z)*(H^2+x+z-1)/(2*a^2*d*H^2*(d+9*z)) := by
  have hp : 0 < m := by linarith
  have h : 0 < d := by linarith
  unfold chartCV4 chartBV4 chartAV4 chartSlopeV4
  field_simp <;> rw [show m=d+3 by linarith] <;> ring

-- M15v4|eq|1373|304|eq:grav-antipodal-V|-|eq1373|Evaluate the potential along a background solution away from a turning point.
theorem eq1373 (a H z : ℝ → ℝ) (t m d x : ℝ) (ha : 0 < a t) (hh : H t ≠ 0)
    (hm : 8 ≤ m) (hd : d=m-3) (hz : 0 ≤ z t) (hb : H t^2=1-x-z t)
    (da : HasDerivAt a (H t*a t) t) (dh : HasDerivAt H (-x+2*z t) t) (dz : HasDerivAt z (-4*H t*z t) t) :
    chartCV4 (a t) (H t) m d x-chartBV4 (H t) m d (z t)^2/(4*chartAV4 (a t) m d (z t))-
    deriv (fun s => chartQV4 (a s) (H s) d (z s)) t=d*(d-3*z t)/(2*a t^2*(d+9*z t)^2) := by
  rw [(chartDerivativeV4 a H z t d x ha hh (by linarith) hz da dh dz).deriv]
  apply sub_eq_zero.mp
  rw [eq1374 _ _ _ _ _ _ ha hh hm hd hz,show H t^2+x+z t-1=0 by linarith,mul_zero,zero_div]

#print axioms Manuscript15.ReviewV4.eq1372
#print axioms Manuscript15.ReviewV4.chartRatioV4
#print axioms Manuscript15.ReviewV4.chartDerivativeV4
#print axioms Manuscript15.ReviewV4.eq1374
#print axioms Manuscript15.ReviewV4.eq1373

-- M15v4|eq|1253|280|eq:agnesi-newton-lagrange-field|-|eq1253|Lagrange-spectrum representation with the first two specified values.
theorem eq1253 (K a : ℝ) (ha : 0<a) : fieldN K a =
    (-K/a^2*(1/(Real.sqrt 5*cmN^2)), -K/a^2*(1+1/(Real.sqrt 8*cmN^3))) := eq1246 K a ha

/-! The modular projector is represented as an actual 2 by 2 matrix. -/
def tkZ (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![k^2+1,k;k,1]
def tkR (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![k^2+1,k;k,1]
def ellN (k : ℝ) := Real.sqrt (k^2+4)
def projN (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1/2:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1/(2*ellN k):ℝ) • !![k,2;2,-k]
def lambdaN (k : ℝ) := (k^2+2+k*ellN k)/2
def lambdaSmallN (k : ℝ) := (k^2+2-k*ellN k)/2

-- M15v4|eq|1254|280|eq:agnesi-newton-modular-matrices|-|eq1254|Integral determinant one and square of the continued-fraction matrix, for all integers.
theorem eq1254 (k : ℤ) : (tkZ k).det = 1 ∧ tkZ k = (!![k,1;1,0] : Matrix (Fin 2) (Fin 2) ℤ)^2 := by
  constructor
  · rw [Matrix.det_fin_two]
    simp [tkZ] <;> ring
  · rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tkZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem ellNPos (k : ℝ) : 0 < ellN k := by unfold ellN; positivity
private theorem ellNSq (k : ℝ) : ellN k^2 = k^2+4 := by unfold ellN; rw [Real.sq_sqrt (by positivity)]

-- M15v4|eq|1255|280|eq:agnesi-newton-projector|-|eq1255|Symmetric idempotent with trace one, eigenvalue greater than one on its range and the smaller eigenvalue on its complementary range.
theorem eq1255 (k : ℝ) (hk : 0<k) :
    projN k * projN k = projN k ∧ (projN k).transpose = projN k ∧
    (projN k) 0 0 + (projN k) 1 1 = 1 ∧
    tkR k * projN k = lambdaN k • projN k ∧
    tkR k * (1-projN k) = lambdaSmallN k • (1-projN k) ∧
    1 < lambdaN k ∧ lambdaSmallN k < 1 := by
  have hs := ellNSq k
  have hp := ellNPos k
  have ht : k < ellN k := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hk.le hp.le)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp [hp.ne'] <;> nlinarith only [hs, congrArg (fun x : ℝ => k*x) hs]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projN, Matrix.one_apply]
  · simp [projN, Matrix.one_apply] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tkR, projN, lambdaN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp [hp.ne'] <;> ring_nf <;> rw [hs] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tkR, projN, lambdaSmallN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp [hp.ne'] <;> ring_nf <;> rw [hs] <;> ring
  · unfold lambdaN
    nlinarith [mul_pos hk hp]
  · unfold lambdaSmallN
    nlinarith [mul_pos hk (sub_pos.mpr ht)]

private theorem projOff (k : ℝ) : projN k 0 1 = 1/ellN k := by
  simp [projN,Matrix.one_apply] <;> ring

def euclideanChargeV4 (h : ℝ) := 4*(1-h^2)^2/(3+h^2)^3

-- M15v4|eq|1347|300|eq:grav-E-distance-c|-|eq1347|Recover the charge and the shape parameter range from the two distinct positive roots of the cubic.
theorem eq1347 (u v c : ℝ) (hu : 0 < u) (hv : u < v) (hc : 0 ≤ c)
    (h₁ : u^3-u+Real.sqrt c=0) (h₂ : v^3-v+Real.sqrt c=0) :
    (v-u)/(v+u) ∈ Set.Ioo (0:ℝ) 1 ∧ c=euclideanChargeV4 ((v-u)/(v+u)) := by
  have hs : 0 < v+u := by linarith
  have hq : v^2+v*u+u^2=1 := by
    apply mul_left_cancel₀ (sub_pos.mpr hv).ne'
    linear_combination h₂ - h₁
  have hr : Real.sqrt c=u*v*(v+u) := by linear_combination h₁ - u*hq
  have hA : 1-((v-u)/(v+u))^2=4*u*v/(v+u)^2 := by field_simp <;> ring
  have hB : 3+((v-u)/(v+u))^2=4/(v+u)^2 := by
    field_simp <;> nlinarith only [hq]
  refine ⟨⟨div_pos (sub_pos.mpr hv) hs,(div_lt_one hs).2 (by linarith)⟩,?_⟩
  unfold euclideanChargeV4
  rw [hA,hB,← Real.sq_sqrt hc,hr]
  field_simp <;> ring

theorem euclideanChargeV4_strict : StrictAntiOn euclideanChargeV4 (Set.Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  have h : x^2 < y^2 := by nlinarith [hx.1,mul_pos (sub_pos.mpr hxy) (show 0 < y+x by linarith [hx.1])]
  have hy' : 0 < 1-y^2 := by nlinarith [hy.1,hy.2,mul_pos (sub_pos.mpr hy.2) (show 0 < 1+y by linarith [hy.1])]
  have hn : 4*(1-y^2)^2 < 4*(1-x^2)^2 := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1-x^2+(1-y^2) by linarith)]
  have hd : (3+x^2)^3 < (3+y^2)^3 := by
    have hx0 := hx.1
    gcongr <;> linarith
  unfold euclideanChargeV4
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).2
    (lt_trans (mul_lt_mul_of_pos_right hn (by positivity))
      (mul_lt_mul_of_pos_left hd (by linarith [show 0 ≤ 4*(1-y^2)^2 by positivity])))

#print axioms Manuscript15.ReviewV4.eq1347
#print axioms Manuscript15.ReviewV4.euclideanChargeV4_strict

-- M15v4|eq|1256|280|eq:agnesi-newton-projector-field|-|eq1256|Evaluate the off-diagonal entries at the first two constant continued-fraction digits.
theorem eq1256 (K a : ℝ) (ha : 0<a) : fieldN K a =
    (-K/a^2*(projN 1 0 1/cmN^2), -K/a^2*(1+projN 2 0 1/cmN^3)) := by
  rw [eq1246 K a ha,projOff,projOff]
  have h1 : ellN 1 = Real.sqrt 5 := by unfold ellN; norm_num
  have h2 : ellN 2 = Real.sqrt 8 := by unfold ellN; norm_num
  rw [h1,h2]
  apply Prod.ext <;> dsimp <;> ring

-- M15v4|eq|1257|280|eq:agnesi-newton-projector-direction|-|eq1257|Off-diagonal and diagonal differences of the first projector give the signed displacement direction.
theorem eq1257 : (2*projN 1 0 1,projN 1 0 0-projN 1 1 1) =
    (2/Real.sqrt 5,1/Real.sqrt 5) := by
  have h1 : ellN 1 = Real.sqrt 5 := by unfold ellN; norm_num
  apply Prod.ext <;> simp [projN,Matrix.one_apply,h1] <;> ring


-- M15v4|result|15.2|280|prop:agnesi-newton-projectors|-|prop15_2|The displayed projector is symmetric and idempotent with trace one, projects onto the larger eigenvalue and has the specified field and direction entries at k=1,2.
theorem prop15_2 (K a : ℝ) (ha : 0<a) :
    (∀ k : ℝ, (k=1 ∨ k=2) →
      projN k * projN k = projN k ∧ (projN k).transpose = projN k ∧
      (projN k) 0 0 + (projN k) 1 1 = 1 ∧
      tkR k * projN k = lambdaN k • projN k ∧
      tkR k * (1-projN k) = lambdaSmallN k • (1-projN k) ∧
      1 < lambdaN k ∧ lambdaSmallN k < 1) ∧
    fieldN K a = (-K/a^2*(projN 1 0 1/cmN^2), -K/a^2*(1+projN 2 0 1/cmN^3)) ∧
    (2*projN 1 0 1,projN 1 0 0-projN 1 1 1) = (2/Real.sqrt 5,1/Real.sqrt 5) := by
  refine ⟨?_,eq1256 K a ha,eq1257⟩
  intro k hk
  rcases hk with rfl|rfl <;> exact eq1255 _ (by norm_num)

/-! Exact pointwise Newtonian cardioid formulas. These do not yet certify
homeomorphism on the compactification or the convolution expectation. -/
def thetaN (a h : ℝ) := 2*Real.arctan (h/(2*a))
def intensityN (K r : ℝ) := K/r^2
def ratioN (K a h : ℝ) := intensityN K (Real.sqrt (4*a^2+h^2))/intensityN K |h|
def obsN (K a h : ℝ) : ℂ := 1/4+(ratioN K a h:ℂ)*unitPhase (thetaN a h)

-- M15v4|eq|1356|302|eq:grav-bardeen-eta|-|eq1356|Eliminate the common source in 1354 and 1355 with both background identities, including H = 0.
theorem eq1356 (p v w H Hp k a L C S : ℝ)
    (he : -(k-3)*p-3*H*(v+H*p)=S)
    (hp : w+3*H*v+(2*Hp+H^2-1)*p=S)
    (hb : H^2 = -1+a^2/L^2+C/a^4) (hd : Hp=a^2/L^2-2*C/a^4) :
    w+6*H*v+(k-8+6*a^2/L^2)*p=0 := by
  linear_combination hp - he - 4*p*hb - 2*p*hd

-- M15v4|eq|1357|302|eq:grav-bardeen-time|-|eq1357|The proper time equation is equivalent to 1356 after substituting the conformal first and second jets.
theorem eq1357 (p v w H k a L : ℝ) (ha : 0 < a) :
    (a^2*(w+H*v)+6*(a*H)*(a*v)+(k-8+6*a^2/L^2)*p=0) ↔
    w+7*H*v+((k-8)/a^2+6/L^2)*p=0 := by
  have h : a^2*(w+H*v)+6*(a*H)*(a*v)+(k-8+6*a^2/L^2)*p =
      a^2*(w+7*H*v+((k-8)/a^2+6/L^2)*p) := by
    rw [show (k-8)/a^2=(k-8)*(a^2)⁻¹ by rw [div_eq_mul_inv]]
    simp only [div_eq_mul_inv]
    linear_combination -p*(k-8)*(mul_inv_cancel₀ (pow_ne_zero 2 ha.ne'))
  rw [h,mul_eq_zero,or_iff_right (pow_ne_zero 2 ha.ne')]

-- M15v4|eq|1365|303|eq:grav-static-scalar-freq|-|eq1365|Static scalar coefficient from the conformal equation at a squared over L squared equal to two thirds.
theorem eq1365 (l a L : ℝ) (hl : 2 ≤ l) (hr : a^2/L^2=2/3) :
    l*(l+2)-8+6*a^2/L^2=l*(l+2)-4 ∧ 0 < l*(l+2)-4 := by
  constructor
  · linear_combination 6*hr
  · nlinarith [sq_nonneg (l-2)]

-- M15v4|eq|1366|303|eq:grav-static-tensor-freq|-|eq1366|Convert the proper time tensor coefficient to conformal units at constant positive radius.
theorem eq1366 (l a : ℝ) (hl : 2 ≤ l) (ha : 0 < a) :
    a^2*(l*(l+2)/a^2)=l*(l+2) ∧ 0 < l*(l+2) := by
  constructor
  · field_simp
  · have : 0 < l := by linarith
    positivity

#print axioms Manuscript15.ReviewV4.eq1356
#print axioms Manuscript15.ReviewV4.eq1357
#print axioms Manuscript15.ReviewV4.eq1365
#print axioms Manuscript15.ReviewV4.eq1366

-- M15v4|eq|1263|283|eq:newton-cardioid-distance-ratio|-|eq1263|The ratio uses the two exact source distances and a common positive inverse-square source strength.
theorem eq1263 (K a h : ℝ) (hK : 0<K) (ha : 0<a) (hh : h≠0) :
    ratioN K a h = h^2/(4*a^2+h^2) := by
  have hp : 0<4*a^2+h^2 := by positivity
  unfold ratioN intensityN
  rw [Real.sq_sqrt hp.le, sq_abs]
  field_simp <;> ring

private theorem thetaHalf (a h : ℝ) : thetaN a h/2 = Real.arctan (h/(2*a)) := by unfold thetaN; ring
private theorem ratioSin (a h : ℝ) (ha : 0<a) : Real.sin (thetaN a h/2)^2 = h^2/(4*a^2+h^2) := by
  rw [thetaHalf,Real.sin_arctan,div_pow,Real.sq_sqrt (by positivity)]
  field_simp <;> ring

-- M15v4|eq|1259|282|eq:newton-cardioid-ratio|-|eq1259|Both equalities hold for nonzero h and all positive a and K, using the actual Eulerian kernel.
theorem eq1259 (K a h : ℝ) (hK : 0<K) (ha : 0<a) (hh : h≠0) :
    ratioN K a h = Real.sin (thetaN a h/2)^2 ∧
    Real.sin (thetaN a h/2)^2 = thetaN a h^2/4*eulerianSinc (thetaN a h)^2 := by
  refine ⟨(eq1263 K a h hK ha hh).trans (ratioSin a h ha).symm,?_⟩
  have he := real_radius (thetaN a h)
  rw [cycloid_one_sub_cos] at he
  nlinarith only [he]

private theorem thetaParts (a h : ℝ) (ha : 0<a) :
    Real.cos (thetaN a h) = (4*a^2-h^2)/(4*a^2+h^2) ∧
    Real.sin (thetaN a h) = 4*a*h/(4*a^2+h^2) := by
  have hp : 0<4*a^2+h^2 := by positivity
  have ht : 0<1+(h/(2*a))^2 := by positivity
  constructor
  · have hc := cycloid_one_sub_cos (thetaN a h)
    rw [ratioSin a h ha] at hc
    have he : Real.cos (thetaN a h) = 1-2*(h^2/(4*a^2+h^2)) := by linarith only [hc]
    rw [he]
    field_simp <;> ring
  · unfold thetaN
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    calc
      2*(h/(2*a)/Real.sqrt (1+(h/(2*a))^2))*(1/Real.sqrt (1+(h/(2*a))^2)) =
          2*(h/(2*a))/(Real.sqrt (1+(h/(2*a))^2))^2 := by ring
      _ = 4*a*h/(4*a^2+h^2) := by rw [Real.sq_sqrt ht.le]; field_simp <;> ring

-- M15v4|eq|1261|282|eq:newton-cardioid-rational|-|eq1261|The pointwise observable agrees with both the rational square and the Mandelbrot parameter curve.
theorem eq1261 (K a h : ℝ) (hK : 0<K) (ha : 0<a) (hh : h≠0) :
    obsN K a h = 1/4+((h:ℂ)/(2*(a:ℂ)-Complex.I*(h:ℂ)))^2 ∧
    obsN K a h = mand (thetaN a h) := by
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hden : 2*(a:ℂ)-Complex.I*(h:ℂ) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [Complex.mul_re] at h
    linarith
  have hp : (4*a^2+h^2:ℝ) ≠ 0 := by positivity
  have hpC : ((4*a^2+h^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hp
  have he : unitPhase (thetaN a h) = ((4*a^2-h^2:ℝ):ℂ)/((4*a^2+h^2:ℝ):ℂ) +
      ((4*a*h:ℝ):ℂ)/((4*a^2+h^2:ℝ):ℂ)*Complex.I := by
    rw [phase_parts,(thetaParts a h ha).1,(thetaParts a h ha).2]
    push_cast <;> rfl
  have hpC' : 4*(a:ℂ)^2+(h:ℂ)^2 ≠ 0 := by push_cast at hpC; exact hpC
  have hprod : (2*(a:ℂ)-Complex.I*(h:ℂ))*(2*(a:ℂ)+Complex.I*(h:ℂ)) = 4*(a:ℂ)^2+(h:ℂ)^2 := by
    calc
      _ = 4*(a:ℂ)^2-Complex.I^2*(h:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hsq : (2*(a:ℂ)+Complex.I*(h:ℂ))^2 = 4*(a:ℂ)^2-(h:ℂ)^2+4*(a:ℂ)*(h:ℂ)*Complex.I := by
    calc
      _ = 4*(a:ℂ)^2+Complex.I^2*(h:ℂ)^2+4*(a:ℂ)*(h:ℂ)*Complex.I := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hphase : unitPhase (thetaN a h) = (2*(a:ℂ)+Complex.I*(h:ℂ))^2/(4*(a:ℂ)^2+(h:ℂ)^2) := by
    rw [he,hsq]
    push_cast
    ring
  have hquot : (h:ℂ)*(2*(a:ℂ)+Complex.I*(h:ℂ))/(4*(a:ℂ)^2+(h:ℂ)^2) =
      (h:ℂ)/(2*(a:ℂ)-Complex.I*(h:ℂ)) := by
    apply (div_eq_div_iff hpC' hden).2
    calc
      _ = (h:ℂ)*((2*(a:ℂ)-Complex.I*(h:ℂ))*(2*(a:ℂ)+Complex.I*(h:ℂ))) := by ring
      _ = _ := by rw [hprod]
  constructor
  · unfold obsN
    rw [eq1263 K a h hK ha hh,hphase,← hquot]
    push_cast
    ring
  · unfold obsN
    rw [(eq1259 K a h hK ha hh).1, ← displacement]
    ring

-- M15v4|eq|1265|283|eq:newton-cardioid-modular-phase|-|eq1265|The normalised squared complex displacement at h=a is the distinguished modular unit phase.
theorem eq1265 : ((2+Complex.I)/(Real.sqrt 5:ℝ))^2 = (3+4*Complex.I)/5 ∧
    (3+4*Complex.I)/5 = unitPhase apex := by
  have hs : ((Real.sqrt 5:ℝ):ℂ)^2=5 := by exact_mod_cast sq5
  constructor
  · rw [div_pow, hs]
    have ht : (2+Complex.I)^2 = 3+4*Complex.I := by ring_nf; simp [Complex.I_sq]; ring
    rw [ht]
  · exact ((eq395.1.trans eq395.2)).symm

-- M15v4|eq|1266|283|eq:newton-cardioid-modular-value|-|eq1266|The actual Newtonian ratio and phase at h=a select the specified complex displacement.
theorem eq1266 (K a : ℝ) (hK : 0<K) (ha : 0<a) :
    obsN K a a - 1/4 = (3+4*Complex.I)/25 := by
  have ht : thetaN a a = apex := by
    unfold thetaN apex
    have he : a/(2*a)=(1/2:ℝ) := by field_simp <;> ring
    rw [he]
  have hr : ratioN K a a = 1/5 := by rw [eq1263 K a a hK ha ha.ne']; field_simp <;> ring
  unfold obsN
  rw [ht,hr,← eq1265.2]
  push_cast
  ring

/-! Exact functional-law part of Corollary 15.4. -/
def functionalN (F : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ h : ℝ, h≠0 → (4*a^2+h^2)*F (Real.sqrt (4*a^2+h^2)) = h^2*F |h|

section ParityDomainV4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def parityCutV4 (s : ℝ) (f : ℕ → E) (n : ℕ) : E :=
  if (-1:ℝ)^n = s then f n else 0

-- M15v4|eq|1383|306|eq:grav-antipodal-J|-|eq1383|The spectral multiplier of the antipodal action for D eigenvalue n+1.
theorem eq1383 (n : ℕ) : Real.cos (Real.pi*((n:ℝ)+1-1))=(-1:ℝ)^n := by
  rw [add_sub_cancel_right,mul_comm,Real.cos_nat_mul_pi]

-- M15v4|eq|1384|306|eq:grav-antipodal-projectors|-|eq1384|The two block selectors equal the half sum and half difference with antipodal pullback.
theorem eq1384 (f : ℕ → E) (n : ℕ) :
    parityCutV4 1 f n = ((1+(-1:ℝ)^n)/2) • f n ∧
    parityCutV4 (-1) f n = ((1-(-1:ℝ)^n)/2) • f n := by
  have hp : (-1:ℝ)^n = 1 ∨ (-1:ℝ)^n = -1 := by
    clear f
    induction n with
    | zero => simp
    | succ n ih => rcases ih with h | h <;> simp [pow_succ,h]
  rcases hp with h | h <;> norm_num [parityCutV4,h]

-- M15v4|eq|1385|306|eq:grav-antipodal-euler-projectors|-|eq1385|On the coefficient space theta acts by n, giving the two cosine multipliers.
theorem eq1385 (f : ℕ → E) (n : ℕ) :
    parityCutV4 1 f n = ((1+Real.cos (Real.pi*n))/2) • f n ∧
    parityCutV4 (-1) f n = ((1-Real.cos (Real.pi*n))/2) • f n := by
  rw [mul_comm Real.pi,Real.cos_nat_mul_pi]
  exact eq1384 f n

theorem paritySummableV4 (s : ℝ) (f : ℕ → E) (hf : Summable (fun n => ‖f n‖^2)) :
    Summable (fun n => ‖parityCutV4 s f n‖^2) := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hf
  intro n
  unfold parityCutV4
  split <;> simp [sq_nonneg]

-- M15v4|eq|1409|310|eq:grav-antipodal-commute|-|eq1409|Any block operator preserving zero on its domain commutes with each parity cut on the square summable graph domain.
theorem eq1409 (s : ℝ) (D : ℕ → Set E) (S : ℕ → E → E) (f : ℕ → E)
    (hz : ∀ n, (0:E) ∈ D n) (hS : ∀ n, S n 0=0) (hd : ∀ n, f n ∈ D n)
    (hf : Summable (fun n => ‖f n‖^2)) (hg : Summable (fun n => ‖S n (f n)‖^2)) :
    (∀ n, parityCutV4 s f n ∈ D n) ∧ Summable (fun n => ‖parityCutV4 s f n‖^2) ∧
    Summable (fun n => ‖S n (parityCutV4 s f n)‖^2) ∧
    (fun n => S n (parityCutV4 s f n)) = parityCutV4 s (fun n => S n (f n)) := by
  have h : ∀ n, S n (parityCutV4 s f n) = parityCutV4 s (fun i => S i (f i)) n := by
    intro n
    unfold parityCutV4
    split <;> simp [hS]
  refine ⟨?_,paritySummableV4 s f hf,?_,funext h⟩
  · intro n
    unfold parityCutV4
    split
    · exact hd n
    · exact hz n
  · simp_rw [h]
    exact paritySummableV4 s (fun n => S n (f n)) hg

end ParityDomainV4

#print axioms Manuscript15.ReviewV4.eq1383
#print axioms Manuscript15.ReviewV4.eq1384
#print axioms Manuscript15.ReviewV4.eq1385
#print axioms Manuscript15.ReviewV4.paritySummableV4
#print axioms Manuscript15.ReviewV4.eq1409

-- M15v4|eq|1268|284|eq:newton-cardioid-functional-law|-|eq1268|Equivalence with the required inverse-square radial factor for positive F and nonzero h.
theorem eq1268 (F : ℝ → ℝ) (hF : ∀ r>0, 0<F r) (a h : ℝ) (ha : 0<a) (hh : h≠0) :
    F (Real.sqrt (4*a^2+h^2))/F |h| = h^2/(4*a^2+h^2) ↔
    (4*a^2+h^2)*F (Real.sqrt (4*a^2+h^2)) = h^2*F |h| := by
  have hp : 0<4*a^2+h^2 := by positivity
  rw [div_eq_div_iff (hF |h| (abs_pos.mpr hh)).ne' hp.ne']
  rw [mul_comm (F (Real.sqrt (4*a^2+h^2)))]

private theorem stepN (H : ℝ → ℝ) (d : ℝ) (hd : 0<d)
    (hper : ∀ x>0,H (x+d)=H x) (x : ℝ) (hx : 0<x) (n : ℕ) : H (x+(n:ℝ)*d)=H x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show x+((n:ℝ)+1)*d=(x+(n:ℝ)*d)+d by ring,hper _ (by positivity),ih]

private theorem periodicN_const (H : ℝ → ℝ) (d : ℝ) (hd : 0<d)
    (hper : ∀ x>0,H (x+d)=H x)
    (hmono : ∀ x y,0<x → x≤y → H y/y≤H x/x) :
    ∀ x y,0<x → 0<y → H x=H y := by
  have anti : ∀ x y,0<x → x≤y → H y≤H x := by
    intro x y hx hxy
    have hy : 0<y := lt_of_lt_of_le hx hxy
    by_contra! hlt
    have hdif : 0<(H y-H x)*d := by positivity
    obtain ⟨n,hn⟩ := exists_nat_gt ((H x*y-H y*x)/((H y-H x)*d))
    have hn' := (div_lt_iff₀ hdif).mp hn
    have hv := hmono (x+(n:ℝ)*d) (y+(n:ℝ)*d) (by positivity) (by linarith)
    rw [stepN H d hd hper x hx n,stepN H d hd hper y hy n] at hv
    have hv' := (div_le_div_iff₀ (by positivity : 0<y+(n:ℝ)*d) (by positivity : 0<x+(n:ℝ)*d)).mp hv
    nlinarith only [hn',hv']
  have hordered : ∀ x y,0<x → x≤y → H x=H y := by
    intro x y hx hxy
    have hy : 0<y := lt_of_lt_of_le hx hxy
    obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/d)
    have hn' := (div_lt_iff₀ hd).mp hn
    have hle : y≤x+(n:ℝ)*d := by linarith
    have hb := anti y (x+(n:ℝ)*d) hy hle
    rw [stepN H d hd hper x hx n] at hb
    exact le_antisymm hb (anti x y hx hxy)
  intro x y hx hy
  rcases le_total x y with h|h
  · exact hordered x y hx h
  · exact (hordered y x hy h).symm

-- M15v4|eq|1269|285|eq:newton-cardioid-monotone|-|eq1269|Both exact inequalities for the positive-domain periodic H with H(x)/x nonincreasing, for each nonnegative integer shift.
theorem eq1269 (H : ℝ → ℝ) (d x y : ℝ) (hd : 0<d) (hx : 0<x) (hxy : x≤y) (hyx : y≤x+d)
    (hper : ∀ t>0,H (t+d)=H t) (hmono : ∀ u v,0<u → u≤v → H v/v≤H u/u) (n : ℕ) :
    H y/(y+(n:ℝ)*d)≤H x/(x+(n:ℝ)*d) ∧
    H x/(x+((n:ℝ)+1)*d)≤H y/(y+(n:ℝ)*d) := by
  have hy : 0<y := lt_of_lt_of_le hx hxy
  constructor
  · have hv := hmono (x+(n:ℝ)*d) (y+(n:ℝ)*d) (by positivity) (by linarith)
    rwa [stepN H d hd hper x hx n,stepN H d hd hper y hy n] at hv
  · have hle : y+(n:ℝ)*d≤x+((n:ℝ)+1)*d := by linarith
    have hv := hmono (y+(n:ℝ)*d) (x+((n:ℝ)+1)*d) (by positivity) hle
    rw [stepN H d hd hper y hy n, ← Nat.cast_succ,stepN H d hd hper x hx (n+1)] at hv
    simpa only [Nat.cast_succ] using hv

/-- The fixed-separation rigidity, with precisely the positive-domain monotonicity assumption. -/
theorem fixed_inverse_square (F : ℝ → ℝ) (hF : ∀ r>0,0<F r) (a : ℝ) (ha : 0<a)
    (hanti : ∀ x y,0<x → x≤y → F y≤F x) (h : functionalN F a) :
    ∃ K>0,∀ r>0,F r=K/r^2 := by
  let H : ℝ → ℝ := fun x => x*F (Real.sqrt x)
  let d : ℝ := 4*a^2
  have hd : 0<d := by dsimp [d]; positivity
  have hper : ∀ x>0,H (x+d)=H x := by
    intro x hx
    have hx' : 0<Real.sqrt x := Real.sqrt_pos.2 hx
    have he := h (Real.sqrt x) hx'.ne'
    rw [Real.sq_sqrt hx.le,abs_of_pos hx'] at he
    dsimp [H,d]
    rwa [add_comm x (4*a^2)]
  have hmono : ∀ x y,0<x → x≤y → H y/y≤H x/x := by
    intro x y hx hxy
    have hy : 0<y := lt_of_lt_of_le hx hxy
    have he := hanti (Real.sqrt x) (Real.sqrt y) (Real.sqrt_pos.2 hx) (Real.sqrt_le_sqrt hxy)
    dsimp [H]
    rw [mul_div_cancel_left₀ _ hy.ne',mul_div_cancel_left₀ _ hx.ne']
    exact he
  have hc := periodicN_const H d hd hper hmono
  refine ⟨F 1,hF 1 (by norm_num),?_⟩
  intro r hr
  have hh := hc (r^2) 1 (by positivity) (by norm_num)
  dsimp [H] at hh
  rw [Real.sqrt_sq_eq_abs,abs_of_pos hr,Real.sqrt_one,one_mul] at hh
  apply (eq_div_iff (pow_ne_zero 2 hr.ne')).2
  nlinarith only [hh]

/-- For all positive separations monotonicity is not necessary. -/
theorem all_inverse_square (F : ℝ → ℝ) (hF : ∀ r>0,0<F r) (hlaw : ∀ a>0,functionalN F a) :
    ∃ K>0,∀ r>0,F r=K/r^2 := by
  have hpair : ∀ r R,0<r → r<R → R^2*F R = r^2*F r := by
    intro r R hr hlt
    have hR : 0<R := lt_trans hr hlt
    have hp : 0<R^2-r^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hR hr)]
    let a := Real.sqrt (R^2-r^2)/2
    have ha : 0<a := by dsimp [a]; positivity
    have he : 4*a^2+r^2=R^2 := by
      dsimp [a]
      have hs := Real.sq_sqrt hp.le
      nlinarith only [hs]
    have hh := hlaw a ha r hr.ne'
    rwa [he,Real.sqrt_sq_eq_abs,abs_of_pos hR,abs_of_pos hr] at hh
  refine ⟨F 1,hF 1 (by norm_num),?_⟩
  intro r hr
  have he : r^2*F r=F 1 := by
    rcases lt_trichotomy r 1 with h|h|h
    · have hh := hpair r 1 hr h
      norm_num at hh
      exact hh.symm
    · rw [h]; ring
    · have hh := hpair 1 r (by norm_num) h
      norm_num at hh
      exact hh
  apply (eq_div_iff (pow_ne_zero 2 hr.ne')).2
  nlinarith only [he]

theorem inverse_square_functional (F : ℝ → ℝ) (K : ℝ) (hF : ∀ r>0,F r=K/r^2) (a : ℝ) (ha : 0<a) : functionalN F a := by
  intro h hh
  have hp : 0<4*a^2+h^2 := by positivity
  rw [hF _ (Real.sqrt_pos.2 hp),hF _ (abs_pos.mpr hh),Real.sq_sqrt hp.le,sq_abs]
  field_simp <;> ring

/-! Further review of pp. 282–287. The user-supplied page-415 v3(2) source
has SHA-256 ca4748c86d82851fc2b032d4da920acffc68d3c133584c277bd497e30ba1305d.
Compared with the v4 source above, only citation/bibliography text differs;
the mathematical statements and labels in this section are identical.
The topological and probability assertions of Theorem 15.3 are not marked
complete merely from the algebraic reconstruction. -/

private theorem phaseN_den (a h : ℝ) (ha : 0<a) :
    2*(a:ℂ)-Complex.I*(h:ℂ) ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  norm_num [Complex.mul_re] at hr
  linarith

private theorem phaseN_frac (a h : ℝ) (ha : 0<a) :
    unitPhase (thetaN a h) = (2*(a:ℂ)+Complex.I*(h:ℂ))/(2*(a:ℂ)-Complex.I*(h:ℂ)) := by
  have hp : (4*a^2+h^2:ℝ) ≠ 0 := by positivity
  have hpC : ((4*a^2+h^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hp
  have he : unitPhase (thetaN a h) = ((4*a^2-h^2:ℝ):ℂ)/((4*a^2+h^2:ℝ):ℂ) +
      ((4*a*h:ℝ):ℂ)/((4*a^2+h^2:ℝ):ℂ)*Complex.I := by
    rw [phase_parts,(thetaParts a h ha).1,(thetaParts a h ha).2]
    push_cast <;> rfl
  have hpC' : 4*(a:ℂ)^2+(h:ℂ)^2 ≠ 0 := by push_cast at hpC; exact hpC
  have hprod : (2*(a:ℂ)-Complex.I*(h:ℂ))*(2*(a:ℂ)+Complex.I*(h:ℂ)) = 4*(a:ℂ)^2+(h:ℂ)^2 := by
    calc
      _ = 4*(a:ℂ)^2-Complex.I^2*(h:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hsq : (2*(a:ℂ)+Complex.I*(h:ℂ))^2 = 4*(a:ℂ)^2-(h:ℂ)^2+4*(a:ℂ)*(h:ℂ)*Complex.I := by
    calc
      _ = 4*(a:ℂ)^2+Complex.I^2*(h:ℂ)^2+4*(a:ℂ)*(h:ℂ)*Complex.I := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hphase : unitPhase (thetaN a h) = (2*(a:ℂ)+Complex.I*(h:ℂ))^2/(4*(a:ℂ)^2+(h:ℂ)^2) := by
    rw [he,hsq]
    push_cast
    ring
  rw [hphase]
  apply (div_eq_div_iff hpC' (phaseN_den a h ha)).2
  rw [←hprod]
  ring

-- M15v4|eq|1264|283|eq:newton-cardioid-circle|-|eq1264|The exact complex quotient lies on the circle of radius one half centred at i/2.
theorem eq1264 (a h : ℝ) (ha : 0<a) :
    ‖(h:ℂ)/(2*(a:ℂ)-Complex.I*(h:ℂ))-Complex.I/2‖ = 1/2 := by
  have he : (h:ℂ)/(2*(a:ℂ)-Complex.I*(h:ℂ))-Complex.I/2 =
      (-Complex.I/2)*unitPhase (thetaN a h) := by
    rw [phaseN_frac a h ha,←mul_div_assoc]
    apply (eq_div_iff (phaseN_den a h ha)).2
    rw [sub_mul,div_mul_cancel₀ _ (phaseN_den a h ha)]
    ring_nf
    simp [Complex.I_sq] <;> ring
  rw [he,norm_mul,show ‖unitPhase (thetaN a h)‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one,norm_div,norm_neg,Complex.norm_I]
  norm_num

-- The positive radial law and its observable are defined on noncollision points.
def radObsN (F : ℝ → ℝ) (a h : ℝ) : ℂ :=
    1/4 + ((F (Real.sqrt (4*a^2+h^2))/F |h| : ℝ):ℂ)*unitPhase (thetaN a h)

def powLawN (K nu r : ℝ) : ℝ := K/r^nu

private theorem absSinN (a h : ℝ) (ha : 0<a) :
    |Real.sin (thetaN a h/2)| = |h|/Real.sqrt (4*a^2+h^2) := by
  have hp : 0<4*a^2+h^2 := by positivity
  have hs : Real.sqrt (4*a^2+h^2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have he : |Real.sin (thetaN a h/2)|^2 = (|h|/Real.sqrt (4*a^2+h^2))^2 := by
    rw [sq_abs,div_pow,sq_abs,Real.sq_sqrt hp.le,ratioSin a h ha]
  have h1 : 0≤|Real.sin (thetaN a h/2)| := abs_nonneg _
  have h2 : 0≤|h|/Real.sqrt (4*a^2+h^2) := by positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  · linarith

-- M15v4|eq|1267|284|eq:newton-cardioid-power|-|eq1267|The complete real-power identity for positive strength and exponent and all noncollision points.
theorem eq1267 (K nu a h : ℝ) (hK : 0<K) (_hnu : 0<nu) (ha : 0<a) (hh : h≠0) :
    powLawN K nu (Real.sqrt (4*a^2+h^2))/powLawN K nu |h| = |Real.sin (thetaN a h/2)|^nu := by
  have hp : 0<4*a^2+h^2 := by positivity
  have hs := Real.sqrt_pos.2 hp
  have hf := Real.rpow_pos_of_pos hs nu
  have hg := Real.rpow_pos_of_pos (abs_pos.mpr hh) nu
  rw [absSinN a h ha, Real.div_rpow (abs_nonneg h) hs.le]
  unfold powLawN
  field_simp [hK.ne',hf.ne',hg.ne'] <;> ring

private theorem phase_normN (x : ℝ) : ‖unitPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- A positive ray has at most one cardioid radius. Compare norms first,
then cancel that radius to identify the unit multiplier. -/
theorem cardioid_ray_unique (x y r : ℝ) (hr : 0<r)
    (h : mand y=1/4+(r:ℂ)*unitPhase x) : r=Real.sin (x/2)^2 := by
  have he : ((Real.sin (y/2)^2:ℝ):ℂ)*unitPhase y=(r:ℂ)*unitPhase x := by
    rw [←displacement y,h]; ring
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_mul,phase_normN,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.sin (y/2))),abs_of_pos hr] at hn
  have hc : ((r:ℂ)) ≠ 0 := by exact_mod_cast hr.ne'
  have hphase : unitPhase y=unitPhase x := by
    rw [hn] at he
    exact mul_left_cancel₀ hc he
  have hre := congrArg Complex.re hphase
  have hcos : Real.cos y = Real.cos x := by
    rw [phase_parts y,phase_parts x] at hre
    simpa only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add] using hre
  nlinarith only [hn,cycloid_one_sub_cos x,cycloid_one_sub_cos y,hcos]

/-- Every point of the reference boundary is either an endpoint or a finite
noncollision point. The inverse chart is h=2a sin(x)/(1+cos(x)). -/
theorem cardioid_chart_cover (a x : ℝ) (ha : 0<a) :
    mand x=1/4 ∨ mand x= -3/4 ∨ ∃ h : ℝ, h≠0 ∧ mand x=mand (thetaN a h) := by
  by_cases hs : Real.sin x=0
  · have hc : Real.cos x^2=(1:ℝ)^2 := by nlinarith [Real.sin_sq_add_cos_sq x]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with hc|hc
    · left; norm_num [mand,phase_parts,hs,hc]
    · right; left; norm_num [mand,phase_parts,hs,hc]
  · have hc : 0<1+Real.cos x := by
      have hle := Real.neg_one_le_cos x
      by_contra! hv
      have hm : Real.cos x = -1 := by linarith
      have hz : Real.sin x^2=0 := by nlinarith [Real.sin_sq_add_cos_sq x]
      exact (pow_ne_zero 2 hs) hz
    let h : ℝ := 2*a*Real.sin x/(1+Real.cos x)
    have hh : h≠0 := by
      dsimp [h]
      exact div_ne_zero (mul_ne_zero (by positivity) hs) hc.ne'
    have htrig : Real.sin x^2=(1-Real.cos x)*(1+Real.cos x) := by
      nlinarith [Real.sin_sq_add_cos_sq x]
    have hh2 : h^2=4*a^2*(1-Real.cos x)/(1+Real.cos x) := by
      calc
        h^2=4*a^2*Real.sin x^2/(1+Real.cos x)^2 := by dsimp [h]; rw [div_pow]; congr 1 <;> ring
        _=4*a^2*(1-Real.cos x)/(1+Real.cos x) := by rw [htrig]; field_simp <;> ring
    have hD : 4*a^2+h^2=8*a^2/(1+Real.cos x) := by rw [hh2]; field_simp <;> ring
    have hcos : Real.cos (thetaN a h)=Real.cos x := by
      rw [(thetaParts a h ha).1,hD,hh2]
      field_simp [hc.ne',ha.ne'] <;> ring
    have hsin : Real.sin (thetaN a h)=Real.sin x := by
      rw [(thetaParts a h ha).2,hD]
      dsimp [h]
      field_simp [hc.ne',ha.ne'] <;> ring
    have hphase : unitPhase (thetaN a h)=unitPhase x := by rw [phase_parts,phase_parts x,hcos,hsin]
    right; right; refine ⟨h,hh,?_⟩
    unfold mand
    rw [hphase]

/-- The positive-radius observable lies on the reference boundary precisely
when its radial factor agrees with the Newtonian one. -/
theorem radObsN_on_iff (F : ℝ → ℝ) (hF : ∀ r>0,0<F r) (a h : ℝ) (ha : 0<a) (hh : h≠0) :
    radObsN F a h ∈ Set.range mand ↔ radObsN F a h=mand (thetaN a h) := by
  constructor
  · rintro ⟨y,hy⟩
    have hr : 0<F (Real.sqrt (4*a^2+h^2))/F |h| := div_pos (hF _ (by positivity)) (hF _ (abs_pos.mpr hh))
    have he := cardioid_ray_unique (thetaN a h) y _ hr hy
    unfold radObsN
    rw [he,←displacement]; ring
  · intro he; exact ⟨thetaN a h,he.symm⟩

theorem radObsN_match (F : ℝ → ℝ) (hF : ∀ r>0,0<F r) (a h : ℝ) (ha : 0<a) (hh : h≠0) :
    radObsN F a h=mand (thetaN a h) ↔
      (4*a^2+h^2)*F (Real.sqrt (4*a^2+h^2))=h^2*F |h| := by
  constructor
  · intro he
    have hr : 0<F (Real.sqrt (4*a^2+h^2))/F |h| := div_pos (hF _ (by positivity)) (hF _ (abs_pos.mpr hh))
    have hv := cardioid_ray_unique (thetaN a h) (thetaN a h) _ hr he.symm
    rw [ratioSin a h ha] at hv
    exact (eq1268 F hF a h ha hh).mp hv
  · intro he
    have hv := (eq1268 F hF a h ha hh).mpr he
    rw [←ratioSin a h ha] at hv
    unfold radObsN
    rw [hv,←displacement]; ring

/-- The curve includes the stipulated cusp and infinity endpoint, not a finite
acceleration at a collision. -/
def completedTraceN (F : ℝ → ℝ) (a : ℝ) : Set ℂ :=
    {z | z=1/4 ∨ z= -3/4 ∨ ∃ h : ℝ, h≠0 ∧ z=radObsN F a h}

theorem completedTraceN_iff (F : ℝ → ℝ) (hF : ∀ r>0,0<F r) (a : ℝ) (ha : 0<a) :
    completedTraceN F a=Set.range mand ↔ functionalN F a := by
  constructor
  · intro he h hh
    have hm : radObsN F a h∈completedTraceN F a := Or.inr (Or.inr ⟨h,hh,rfl⟩)
    rw [he] at hm
    exact (radObsN_match F hF a h ha hh).mp ((radObsN_on_iff F hF a h ha hh).mp hm)
  · intro he
    ext z
    constructor
    · intro hz
      change z=1/4 ∨ z= -3/4 ∨ ∃ h : ℝ, h≠0 ∧ z=radObsN F a h at hz
      rcases hz with hz|hz|⟨h,hh,rfl⟩
      · exact ⟨0,cardioid_endpoints.1.trans hz.symm⟩
      · exact ⟨Real.pi,cardioid_endpoints.2.1.trans hz.symm⟩
      · exact ⟨thetaN a h,((radObsN_match F hF a h ha hh).mpr (he h hh)).symm⟩
    · rintro ⟨x,rfl⟩
      rcases cardioid_chart_cover a x ha with hx|hx|⟨h,hh,hx⟩
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr ⟨h,hh,hx.trans ((radObsN_match F hF a h ha hh).mpr (he h hh)).symm⟩)

private theorem powLawN_pos (K nu : ℝ) (hK : 0<K) : ∀ r>0,0<powLawN K nu r := by
  intro r hr
  exact div_pos hK (Real.rpow_pos_of_pos hr _)

/-- Uniqueness of the exponent follows from h=a and real-log injectivity on
powers of a positive base strictly below one. -/
theorem inverse_square_power (K nu a : ℝ) (hK : 0<K) (hnu : 0<nu) (ha : 0<a) :
    completedTraceN (powLawN K nu) a=Set.range mand ↔ nu=2 := by
  constructor
  · intro he
    have hl := (completedTraceN_iff _ (powLawN_pos K nu hK) a ha).mp he
    have hr := (eq1268 _ (powLawN_pos K nu hK) a a ha ha.ne').mpr (hl a ha.ne')
    rw [eq1267 K nu a a hK hnu ha ha.ne'] at hr
    have hb2 : |Real.sin (thetaN a a/2)|^2=(1/5:ℝ) := by
      rw [sq_abs,ratioSin a a ha]; field_simp <;> ring
    let b := |Real.sin (thetaN a a/2)|
    have hb : b^2=(1/5:ℝ) := hb2
    have hnonneg : 0≤b := abs_nonneg _
    have hpos : 0<b := by
      by_contra! hz
      have hb0 : b=0 := le_antisymm hz hnonneg
      rw [hb0] at hb
      norm_num at hb
    have hlt : b<1 := by nlinarith [sq_nonneg (b-1)]
    have hv : a^2/(4*a^2+a^2)=(1/5:ℝ) := by field_simp <;> ring
    rw [hv] at hr
    have hpow : b^nu=b^(2:ℝ) := by rw [Real.rpow_two,hb]; exact hr
    have hlog := congrArg Real.log hpow
    rw [Real.log_rpow hpos,Real.log_rpow hpos] at hlog
    have hzero : (nu-2)*Real.log b=0 := by linarith
    rcases mul_eq_zero.mp hzero with h|h
    · linarith
    · exact False.elim ((Real.log_neg hpos hlt).ne h)
  · rintro rfl
    apply (completedTraceN_iff _ (powLawN_pos K 2 hK) a ha).mpr
    exact inverse_square_functional _ K (by intro r hr; simp [powLawN,Real.rpow_two]) a ha

-- M15v4|result|15.4|284|cor:newton-cardioid-exponent|-|cor15_4|Power-law equality of the completed traces iff nu=2; exact pointwise equality at all positive separations and at a fixed separation for positive nonincreasing laws.
theorem cor15_4 (F : ℝ → ℝ) (hF : ∀ r>0,0<F r) (K nu a : ℝ)
    (hK : 0<K) (hnu : 0<nu) (ha : 0<a) :
    (completedTraceN (powLawN K nu) a=Set.range mand ↔ nu=2) ∧
    ((∀ b>0,∀ h : ℝ,h≠0 → radObsN F b h=mand (thetaN b h)) ↔ ∃ C>0,∀ r>0,F r=C/r^2) ∧
    ((∀ x y,0<x → x≤y → F y≤F x) →
      ((∀ h : ℝ,h≠0 → radObsN F a h=mand (thetaN a h)) ↔ ∃ C>0,∀ r>0,F r=C/r^2)) := by
  refine ⟨inverse_square_power K nu a hK hnu ha,?_,?_⟩
  · constructor
    · intro h
      exact all_inverse_square F hF (fun b hb t ht => (radObsN_match F hF b t hb ht).mp (h b hb t ht))
    · rintro ⟨C,hC,h⟩ b hb t ht
      exact (radObsN_match F hF b t hb ht).mpr (inverse_square_functional F C h b hb t ht)
  · intro anti
    constructor
    · intro h
      exact fixed_inverse_square F hF a ha anti (fun t ht => (radObsN_match F hF a t ha ht).mp (h t ht))
    · rintro ⟨C,hC,h⟩ t ht
      exact (radObsN_match F hF a t ha ht).mpr (inverse_square_functional F C h a ha t ht)

-- M15v4|eq|1270|286|eq:newton-cardioid-transverse|-|eq1270|The actual horizontal contribution of the distant source is strictly negative; the near source contributes zero horizontally.
theorem eq1270 (K a h : ℝ) (hK : 0<K) (ha : 0<a) (hh : h≠0) :
    -K*(2*a)/(Real.sqrt (4*a^2+h^2))^3 + (-K*0)/|h|^3 = -2*a*K/(4*a^2+h^2)^(3/2:ℝ) ∧
    -2*a*K/(4*a^2+h^2)^(3/2:ℝ) < 0 := by
  have hp : 0<4*a^2+h^2 := by positivity
  have hr : 0<(4*a^2+h^2)^(3/2:ℝ) := Real.rpow_pos_of_pos hp _
  constructor
  · have he : (4*a^2+h^2)^(3/2:ℝ)=(Real.sqrt (4*a^2+h^2))^3 := by
      rw [show (3/2:ℝ)=(1/2:ℝ)*3 by norm_num,Real.rpow_mul hp.le,←Real.sqrt_eq_rpow]
      norm_num [Real.rpow_natCast]
    rw [he]
    ring
  · exact div_neg_of_neg_of_pos (by nlinarith [mul_pos ha hK]) hr

-- M15v4|eq|1271|287|eq:newton-cardioid-doubling|-|eq1271|Exact multiplier-doubling identity on the finite chart away from its poles. The topological extension is not claimed by this equation.
theorem eq1271 (a h : ℝ) (ha : 0<a) (hh : 4*a^2-h^2≠0) :
    unitPhase (thetaN a (8*a^2*h/(4*a^2-h^2)))=unitPhase (thetaN a h)^2 := by
  rw [phaseN_frac a _ ha,phaseN_frac a h ha]
  have hD : ((4*a^2-h^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hh
  push_cast at hD ⊢
  have hn : 2*(a:ℂ)-Complex.I*(8*(a:ℂ)^2*(h:ℂ)/(4*(a:ℂ)^2-(h:ℂ)^2))≠0 := by
    have hv := phaseN_den a (8*a^2*h/(4*a^2-h^2)) ha
    push_cast at hv
    exact hv
  have haC : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  rw [div_pow]
  apply (div_eq_div_iff hn (pow_ne_zero 2 (phaseN_den a h ha))).2
  have hsqP : (2*(a:ℂ)+Complex.I*(h:ℂ))^2=4*(a:ℂ)^2-(h:ℂ)^2+4*(a:ℂ)*(h:ℂ)*Complex.I := by
    calc
      _ = 4*(a:ℂ)^2+Complex.I^2*(h:ℂ)^2+4*(a:ℂ)*(h:ℂ)*Complex.I := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hsqM : (2*(a:ℂ)-Complex.I*(h:ℂ))^2=4*(a:ℂ)^2-(h:ℂ)^2-4*(a:ℂ)*(h:ℂ)*Complex.I := by
    calc
      _ = 4*(a:ℂ)^2+Complex.I^2*(h:ℂ)^2-4*(a:ℂ)*(h:ℂ)*Complex.I := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hsqP,hsqM]
  let D : ℂ := 4*(a:ℂ)^2-(h:ℂ)^2
  let T : ℂ := 8*(a:ℂ)^2*(h:ℂ)/D
  have ht : T*D=8*(a:ℂ)^2*(h:ℂ) := div_mul_cancel₀ _ hD
  change (2*(a:ℂ)+Complex.I*T)*(D-4*(a:ℂ)*(h:ℂ)*Complex.I) =
      (D+4*(a:ℂ)*(h:ℂ)*Complex.I)*(2*(a:ℂ)-Complex.I*T)
  linear_combination 2*Complex.I*ht

/-! Theorem 15.3: topology and the actual uniform product expectation. -/
open MeasureTheory
private theorem phase_eq_of_mand_eq (x y : ℝ) (h : mand x = mand y) :
    unitPhase x = unitPhase y := by
  have hn := congrArg (fun z : ℂ => ‖z-1/4‖) h
  rw [(eq362 1 x (by norm_num)).1,(eq362 1 y (by norm_num)).1] at hn
  have hc : Real.cos x = Real.cos y := by linarith
  have hr : Real.sin (x/2)^2 = Real.sin (y/2)^2 := by
    nlinarith only [cycloid_one_sub_cos x,cycloid_one_sub_cos y,hc]
  by_cases hz : Real.sin (x/2)^2 = 0
  · have hx : Real.cos x = 1 := by nlinarith only [cycloid_one_sub_cos x,hz]
    have hy : Real.cos y = 1 := hc.symm.trans hx
    have hsx : Real.sin x = 0 := by
      have hv := Real.sin_sq_add_cos_sq x
      rw [hx] at hv
      by_contra hn
      exact (pow_ne_zero 2 hn) (by linarith : Real.sin x^2=0)
    have hsy : Real.sin y = 0 := by
      have hv := Real.sin_sq_add_cos_sq y
      rw [hy] at hv
      by_contra hn
      exact (pow_ne_zero 2 hn) (by linarith : Real.sin y^2=0)
    rw [phase_parts x,phase_parts y,hx,hy,hsx,hsy]
  · have he := congrArg (fun z : ℂ => z-1/4) h
    rw [displacement x,displacement y,←hr] at he
    exact mul_left_cancel₀ (by exact_mod_cast hz) he

private theorem chart_recover (a h : ℝ) (ha : 0<a) :
    2*a*Real.sin (thetaN a h)/(1+Real.cos (thetaN a h)) = h := by
  have hp : 0<4*a^2+h^2 := by positivity
  rw [(thetaParts a h ha).1,(thetaParts a h ha).2]
  have hd : 1+(4*a^2-h^2)/(4*a^2+h^2)=8*a^2/(4*a^2+h^2) := by
    field_simp <;> ring
  rw [hd]
  field_simp [ha.ne',hp.ne'] <;> ring

private theorem chart_injective (a : ℝ) (ha : 0<a) : Function.Injective (fun h => mand (thetaN a h)) := by
  intro h k he
  have hp := phase_eq_of_mand_eq _ _ he
  rw [phase_parts (thetaN a h),phase_parts (thetaN a k)] at hp
  have hc := congrArg Complex.re hp
  have hs := congrArg Complex.im hp
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add] at hc hs
  rw [←chart_recover a h ha,←chart_recover a k ha,hc,hs]

private theorem chart_avoids_infty (a h : ℝ) (ha : 0<a) : mand (thetaN a h) ≠ -3/4 := by
  intro he
  have hp := phase_eq_of_mand_eq (thetaN a h) Real.pi (he.trans cardioid_endpoints.2.1.symm)
  rw [unitPhase_pi,phaseN_frac a h ha] at hp
  have hzero := (div_eq_iff (phaseN_den a h ha)).mp hp
  have hreal := congrArg Complex.re hzero
  norm_num [Complex.mul_re] at hreal
  linarith

private theorem mand_continuous : Continuous mand := by
  unfold mand unitPhase
  fun_prop

private theorem thetaN_continuous (a : ℝ) : Continuous (thetaN a) := by
  unfold thetaN
  fun_prop

private theorem mand_neg_pi : mand (-Real.pi) = -3/4 := by
  norm_num [mand,phase_parts,Real.cos_neg,Real.sin_neg]

private theorem chart_atTop (a : ℝ) (ha : 0<a) :
    Tendsto (fun h : ℝ => mand (thetaN a h)) atTop (𝓝 (-3/4 : ℂ)) := by
  have hd : 0<2*a := by positivity
  have ht : Tendsto (fun h : ℝ => h/(2*a)) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b*(2*a))] with h hh
    exact (le_div_iff₀ hd).2 hh
  have hf : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) := by
    exact Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hθ : Tendsto (thetaN a) atTop (𝓝 Real.pi) := by
    have hl : Tendsto (fun h : ℝ => 2*Real.arctan (h/(2*a))) atTop (𝓝 (2*(Real.pi/2))) :=
      tendsto_const_nhds.mul (hf.comp ht)
    change Tendsto (fun h : ℝ => 2*Real.arctan (h/(2*a))) atTop (𝓝 Real.pi)
    simpa only [show 2*(Real.pi/2)=Real.pi by ring] using hl
  rw [←cardioid_endpoints.2.1]
  exact (mand_continuous.tendsto _).comp hθ

private theorem chart_atBot (a : ℝ) (ha : 0<a) :
    Tendsto (fun h : ℝ => mand (thetaN a h)) atBot (𝓝 (-3/4 : ℂ)) := by
  have hd : 0<2*a := by positivity
  have ht : Tendsto (fun h : ℝ => h/(2*a)) atBot atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    filter_upwards [eventually_le_atBot (b*(2*a))] with h hh
    exact (div_le_iff₀ hd).2 hh
  have hf : Tendsto Real.arctan atBot (𝓝 (-(Real.pi/2))) := by
    exact Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have hθ : Tendsto (thetaN a) atBot (𝓝 (-Real.pi)) := by
    have hl : Tendsto (fun h : ℝ => 2*Real.arctan (h/(2*a))) atBot (𝓝 (2*(-(Real.pi/2)))) :=
      tendsto_const_nhds.mul (hf.comp ht)
    change Tendsto (fun h : ℝ => 2*Real.arctan (h/(2*a))) atBot (𝓝 (-Real.pi))
    simpa only [show 2*(-(Real.pi/2))= -Real.pi by ring] using hl
  rw [←mand_neg_pi]
  exact (mand_continuous.tendsto _).comp hθ

/-- Actual extension to the Alexandroff compactification, with no collision acceleration assigned. -/
def compactChartN (a : ℝ) (p : OnePoint ℝ) : ℂ :=
  p.elim (-3/4) (fun h => mand (thetaN a h))

theorem compactChartN_continuous (a : ℝ) (ha : 0<a) : Continuous (compactChartN a) := by
  rw [OnePoint.continuous_iff]
  constructor
  · change Tendsto (fun h : ℝ => mand (thetaN a h)) (Filter.coclosedCompact ℝ) (𝓝 (-3/4 : ℂ))
    rw [coclosedCompact_eq_cocompact,cocompact_eq_atBot_atTop]
    exact tendsto_sup.2 ⟨chart_atBot a ha,chart_atTop a ha⟩
  · exact mand_continuous.comp (thetaN_continuous a)

theorem compactChartN_injective (a : ℝ) (ha : 0<a) : Function.Injective (compactChartN a) := by
  intro p q hp
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe h => exact (chart_avoids_infty a h ha hp.symm).elim
  | coe h =>
    induction q using OnePoint.rec with
    | infty => exact (chart_avoids_infty a h ha hp).elim
    | coe k => exact congrArg (fun x : ℝ => (x : OnePoint ℝ)) (chart_injective a ha hp)

theorem compactChartN_range (a : ℝ) (ha : 0<a) : Set.range (compactChartN a) = Set.range mand := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    induction p using OnePoint.rec with
    | infty => exact ⟨Real.pi,cardioid_endpoints.2.1⟩
    | coe h => exact ⟨thetaN a h,rfl⟩
  · rintro ⟨x,rfl⟩
    rcases cardioid_chart_cover a x ha with h|h|⟨t,ht,h⟩
    · refine ⟨((0:ℝ):OnePoint ℝ),?_⟩
      change mand (thetaN a 0) = mand x
      rw [h,show thetaN a 0=0 by simp [thetaN],cardioid_endpoints.1]
    · exact ⟨OnePoint.infty,h.symm⟩
    · exact ⟨(t:OnePoint ℝ),h.symm⟩

/-- Homeomorphism onto the actual parametrised cardioid boundary. -/
def compactCardioidHomeo (a : ℝ) (ha : 0<a) : OnePoint ℝ ≃ₜ Set.range mand := by
  let f : OnePoint ℝ → Set.range mand := fun p => ⟨compactChartN a p, by
    rw [←compactChartN_range a ha]; exact ⟨p,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      exact compactChartN_injective a ha (congrArg Subtype.val h)
    · intro z
      have hz : (z:ℂ) ∈ Set.range (compactChartN a) := by
        rw [compactChartN_range a ha]
        exact z.property
      obtain ⟨p,hp⟩ := hz
      exact ⟨p,Subtype.ext hp⟩
  have hc : Continuous f := (compactChartN_continuous a ha).subtype_mk _
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hc

theorem compactCardioidHomeo_spec (K a : ℝ) (hK : 0<K) (ha : 0<a) :
    (∀ h : ℝ, h≠0 → ((compactCardioidHomeo a ha (h:OnePoint ℝ) : Set.range mand):ℂ)=obsN K a h) ∧
    ((compactCardioidHomeo a ha ((0:ℝ):OnePoint ℝ) : Set.range mand):ℂ)=1/4 ∧
    ((compactCardioidHomeo a ha OnePoint.infty : Set.range mand):ℂ)= -3/4 := by
  constructor
  · intro h hh
    change mand (thetaN a h)=obsN K a h
    exact (eq1261 K a h hK ha hh).2.symm
  constructor
  · change mand (thetaN a 0)=1/4
    rw [show thetaN a 0=0 by simp [thetaN],cardioid_endpoints.1]
  · rfl

private theorem uniform_integralN (t : ℝ) :
    (∫ x : ℝ, unitPhase (t*x) ∂centredUniformLaw) = (eulerianSinc t : ℂ) := by
  have hμ : centredUniformLaw = (volume : Measure ℝ).restrict unitCentredInterval := by
    simp [centredUniformLaw,ProbabilityTheory.cond,unitCentredInterval_volume]
  rw [hμ]
  change (∫ x in Set.Icc (-(1/2:ℝ)) (1/2), Complex.exp (((t*x:ℝ):ℂ)*Complex.I)) = _
  rw [integral_Icc_eq_integral_Ioc]
  rw [←intervalIntegral.integral_of_le (by norm_num : (-(1/2:ℝ))≤1/2)]
  rw [show -(1/2:ℝ)=(-1:ℝ)/2 by ring]
  exact eulerian_sinc_eq_symmetric_interval_fourierIntegral t

/-- Independent centred uniforms: the expectation is the integral over their product law. -/
theorem uniform_productN (t : ℝ) :
    (∫ p : ℝ × ℝ, unitPhase (t*(1+p.1+p.2)) ∂(centredUniformLaw.prod centredUniformLaw)) =
      unitPhase t * (eulerianSinc t:ℂ)^2 := by
  letI : IsProbabilityMeasure centredUniformLaw := centredUniformLaw_isProbability
  have he : ∀ p : ℝ × ℝ, unitPhase (t*(1+p.1+p.2)) = unitPhase t * (unitPhase (t*p.1)*unitPhase (t*p.2)) := by
    intro p
    unfold unitPhase
    rw [←Complex.exp_add,←Complex.exp_add]
    push_cast
    congr 1 <;> ring
  simp only [he,integral_const_mul,pow_two]
  have hp := MeasureTheory.integral_prod_mul (μ := centredUniformLaw) (ν := centredUniformLaw)
    (fun x : ℝ => unitPhase (t*x)) (fun y : ℝ => unitPhase (t*y))
  rw [hp,uniform_integralN]

-- M15v4|eq|1262|283|eq:newton-cardioid-convolution|-|eq1262|Actual expectation over the product of the two normalized uniform laws, with the specified independent coordinates.
theorem eq1262 (K a h : ℝ) (hK : 0<K) (ha : 0<a) (hh : h≠0) :
    obsN K a h-1/4 = (thetaN a h:ℂ)^2/4 *
      (∫ p : ℝ × ℝ, unitPhase (thetaN a h*(1+p.1+p.2)) ∂(centredUniformLaw.prod centredUniformLaw)) := by
  rw [(eq1261 K a h hK ha hh).2,uniform_productN,(eq361 (thetaN a h)).2]
  ring

-- M15v4|result|15.3|282|thm:newton-cardioid|-|thm15_3|For positive common strength and separation: ratio, rational observable, actual compactified homeomorphism with its values, and independent uniform convolution expectation.
theorem thm15_3 (K a : ℝ) (hK : 0<K) (ha : 0<a) :
    (∀ h : ℝ, h≠0 →
      (ratioN K a h = Real.sin (thetaN a h/2)^2 ∧
       Real.sin (thetaN a h/2)^2 = thetaN a h^2/4*eulerianSinc (thetaN a h)^2) ∧
      (obsN K a h = 1/4+((h:ℂ)/(2*(a:ℂ)-Complex.I*(h:ℂ)))^2 ∧
       obsN K a h = mand (thetaN a h)) ∧
      obsN K a h-1/4 = (thetaN a h:ℂ)^2/4 *
        (∫ p : ℝ × ℝ, unitPhase (thetaN a h*(1+p.1+p.2)) ∂(centredUniformLaw.prod centredUniformLaw))) ∧
    ∃ e : OnePoint ℝ ≃ₜ Set.range mand,
      (∀ h : ℝ, h≠0 → (e (h:OnePoint ℝ):ℂ)=obsN K a h) ∧
      (e ((0:ℝ):OnePoint ℝ):ℂ)=1/4 ∧ (e OnePoint.infty:ℂ)= -3/4 := by
  refine ⟨?_,compactCardioidHomeo a ha,compactCardioidHomeo_spec K a hK ha⟩
  intro h hh
  exact ⟨eq1259 K a h hK ha hh,eq1261 K a h hK ha hh,eq1262 K a h hK ha hh⟩

/-! M15 v4 §§15.2–15.4: actual derivatives, local conformal metric, scalar flux,
Friedmann reductions and elliptic differential equations. No claim of an
independent four-dimensional variation of the Einstein action. -/
open GravConformalFriedmann20261201

private theorem radial_chart_angle (R t r : ℝ) (hR : 0<R) :
    (nullCoord R (t+r)-nullCoord R (t-r))/(2*R) =
      Real.arctan ((t+r)/(2*R))-Real.arctan ((t-r)/(2*R)) := by
  unfold nullCoord
  field_simp [hR.ne'] <;> ring

-- M15v4|eq|1272|287|eq:grav-chronometric-factor|-|eq1272|Positive square-root factor derived from the two actual null derivatives; includes radial and angular tangent quadratic forms and the origin limit.
theorem eq1272 (R t r : ℝ) (hR : 0<R) :
    0 < omega R t r ∧
    omega R t r = 1/Real.sqrt ((1+(t-r)^2/(4*R^2))*(1+(t+r)^2/(4*R^2))) ∧
    omega R t r^2 = deriv (nullCoord R) (t-r)*deriv (nullCoord R) (t+r) ∧
    omega R t 0 = 1/(1+t^2/(4*R^2)) ∧
    ∀ dt dr s : ℝ,
      let dU := deriv (nullCoord R) (t-r)*(dt-dr);
      let dV := deriv (nullCoord R) (t+r)*(dt+dr);
      -((dU+dV)/2)^2+R^2*((dV-dU)/(2*R))^2+
        R^2*Real.sin ((nullCoord R (t+r)-nullCoord R (t-r))/(2*R))^2*s =
          omega R t r^2*(-dt^2+dr^2+r^2*s) := by
  have h1 := (nullCoord_derivative R (t-r) hR.ne').deriv
  have h2 := (nullCoord_derivative R (t+r) hR.ne').deriv
  refine ⟨?_,rfl,?_,omega_origin R t hR.ne',?_⟩
  · unfold omega
    positivity
  · rw [h1,h2]
    exact omega_square R t r hR.ne'
  · intro dt dr s
    dsimp only
    rw [h1,h2,radial_chart_angle R t r hR]
    let u := nullFactor R (t-r)*(dt-dr)
    let v := nullFactor R (t+r)*(dt+dr)
    have hrad : -((u+v)/2)^2+R^2*((v-u)/(2*R))^2 = -u*v := by
      field_simp [hR.ne'] <;> ring
    change -((u+v)/2)^2+R^2*((v-u)/(2*R))^2+
      R^2*Real.sin (Real.arctan ((t+r)/(2*R))-Real.arctan ((t-r)/(2*R)))^2*s = _
    rw [hrad,angular_metric R t r hR.ne']
    dsimp [u,v]
    rw [radial_null_metric R t r dt dr hR.ne']
    ring

def reducedRatioV4 (m z : ℝ) := m*(m-3-3*z)/(m-3+9*z)

-- M15v4|eq|1377|305|eq:grav-antipodal-R|-|eq1377|Divide the regular potential by the kinetic weight and bound the ratio uniformly up to z = 1.
theorem eq1377 (a m z : ℝ) (ha : 0 < a) (hm : 8 ≤ m) (hz : 0 ≤ z) (hu : z ≤ 1) :
    ((m-3)*(m-3-3*z)/(2*a^2*(m-3+9*z)^2)) / ((m-3)/(2*m*a^2*(m-3+9*z))) =
      reducedRatioV4 m z ∧ 8/7 ≤ reducedRatioV4 m z := by
  have hd : 0 < m-3 := by linarith
  have ht : 0 < m-3+9*z := by linarith
  have hp : 0 < m := by linarith
  unfold reducedRatioV4
  constructor
  · field_simp [hd.ne',ht.ne'] <;> ring
  · apply (le_div_iff₀ ht).2
    linarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 7*m+6 by linarith),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 21*m+72 by linarith)]

-- M15v4|eq|1378|305|eq:grav-antipodal-Rz|-|eq1378|Differentiate at fixed m with d equal to m minus three.
theorem eq1378 (m z : ℝ) (hm : 8 ≤ m) (hz : 0 ≤ z) :
    HasDerivAt (fun x => reducedRatioV4 m x) (-12*m*(m-3)/(m-3+9*z)^2) z := by
  have ht : m-3+9*z ≠ 0 := by linarith
  have h := hasDerivAt_id' z
  convert (((hasDerivAt_const z (m-3)).sub (h.const_mul 3)).const_mul m).div
    ((hasDerivAt_const z (m-3)).add (h.const_mul 9)) ht using 1
  all_goals try rfl
  all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, reducedRatioV4] <;> ring

-- M15v4|eq|1379|306|eq:grav-antipodal-Rm|-|eq1379|Differentiate in the continuous mode parameter including the dependence of d, and prove strict positivity.
theorem eq1379 (m z : ℝ) (hm : 8 ≤ m) (hz : 0 ≤ z) (hu : z ≤ 1) :
    HasDerivAt (fun x => reducedRatioV4 x z)
      ((m-3-3*z)/(m-3+9*z)+12*m*z/(m-3+9*z)^2) m ∧
    0 < (m-3-3*z)/(m-3+9*z)+12*m*z/(m-3+9*z)^2 := by
  have ht : 0 < m-3+9*z := by linarith
  have hn : 0 < m-3-3*z := by linarith
  have hp : 0 < m := by linarith
  constructor
  · have h := hasDerivAt_id' m
    convert (h.mul ((h.sub_const 3).sub_const (3*z))).div
      ((h.sub_const 3).add_const (9*z)) ht.ne' using 1
    all_goals try rfl
    all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, reducedRatioV4, sub_zero, add_zero] <;> field_simp [ht.ne'] <;> ring
  · exact add_pos_of_pos_of_nonneg (div_pos hn ht) (by positivity)

#print axioms Manuscript15.ReviewV4.eq1377
#print axioms Manuscript15.ReviewV4.eq1378
#print axioms Manuscript15.ReviewV4.eq1379

-- M15v4|eq|1406|309|eq:grav-antipodal-Kop|-|eq1406|The kinetic spectral multiplier on every physical block with D eigenvalue l+1 equals the regular weight.
theorem eq1406 (l a z : ℝ) (hl : 2 ≤ l) (ha : 0 < a) (hz : 0 ≤ z) :
    ((l+1)^2-4)/(2*a^2*((l+1)^2-1)*((l+1)^2-4+9*z)) =
    (l*(l+2)-3)/(2*(l*(l+2))*a^2*(l*(l+2)-3+9*z)) ∧
    0 < (l*(l+2)-3)/(2*(l*(l+2))*a^2*(l*(l+2)-3+9*z)) := by
  have h : 0 < l*(l+2)-3 := by nlinarith [sq_nonneg (l-2)]
  have hp : 0 < l := by linarith
  constructor
  · ring
  · positivity

-- M15v4|eq|1407|309|eq:grav-antipodal-Rop|-|eq1407|The potential multiplier agrees with the scalar reduced ratio on each physical block.
theorem eq1407 (l z : ℝ) :
    ((l+1)^2-1)*((l+1)^2-4-3*z)/((l+1)^2-4+9*z)=reducedRatioV4 (l*(l+2)) z := by
  unfold reducedRatioV4
  ring

theorem ratioOrderV4 (m n z w : ℝ) (hn : 8 ≤ n) (hm : n ≤ m) (hz : 0 ≤ z) (hw : z ≤ w) (hu : w ≤ 1) :
    reducedRatioV4 n w ≤ reducedRatioV4 m z := by
  have hd : 0 < n-3+9*w := by linarith
  have he : 0 < m-3+9*z := by linarith
  unfold reducedRatioV4
  rw [mul_div_assoc,mul_div_assoc]
  apply mul_le_mul hm _ (div_nonneg (by linarith) hd.le) (by linarith)
  apply (div_le_div_iff₀ hd he).2
  linarith only [mul_nonneg (sub_nonneg.mpr hm) hz,
    mul_nonneg (show 0 ≤ m-3 by linarith) (sub_nonneg.mpr hw)]

-- Pointwise inputs for (1410) and (1411). No spectral infimum assumed.
theorem evenRatioV4 (m z x : ℝ) (hm : 8 ≤ m) (hz : 0 ≤ z) (hx : 0 < x) (hu : z ≤ 1-x) :
    8/7 < 8*(2+3*x)/(14-9*x) ∧ 8*(2+3*x)/(14-9*x) ≤ reducedRatioV4 m z := by
  constructor
  · apply (lt_div_iff₀ (by linarith : 0 < 14-9*x)).2; linarith
  · rw [show 8*(2+3*x)/(14-9*x)=reducedRatioV4 8 (1-x) by unfold reducedRatioV4; ring]
    exact ratioOrderV4 _ _ _ _ le_rfl hm hz hu (by linarith)

theorem oddRatioV4 (m z x : ℝ) (hm : 15 ≤ m) (hz : 0 ≤ z) (hx : 0 < x) (hu : z ≤ 1-x) :
    45/7 < 15*(3+x)/(7-3*x) ∧ 15*(3+x)/(7-3*x) ≤ reducedRatioV4 m z := by
  constructor
  · apply (lt_div_iff₀ (by linarith : 0 < 7-3*x)).2; linarith
  · rw [show 15*(3+x)/(7-3*x)=reducedRatioV4 15 (1-x) by
      unfold reducedRatioV4
      apply (div_eq_div_iff (by linarith : (7-3*x) ≠ 0) (by linarith : (15:ℝ)-3+9*(1-x) ≠ 0)).2
      ring]
    exact ratioOrderV4 _ _ _ _ (by norm_num) hm hz hu (by linarith)

-- M15v4|eq|1412|310|eq:grav-antipodal-staticop|-|eq1412|Static differential expression on each twice differentiable block with constant positive kinetic weight.
theorem eq1412 (l K t : ℝ) (hl : 2 ≤ l) (hK : 0 < K) (f : ℝ → ℝ) (hf : DifferentiableAt ℝ (deriv f) t) :
    -(1/K)*deriv (fun u => K*deriv f u) t + reducedRatioV4 (l*(l+2)) (1/3)*f t =
    -deriv (deriv f) t+((l+1)^2-5)*f t := by
  have hm : 0 < l*(l+2) := by nlinarith [sq_nonneg (l-2)]
  have h : reducedRatioV4 (l*(l+2)) (1/3)=(l+1)^2-5 := by
    unfold reducedRatioV4
    rw [show l*(l+2)-3+9*(1/3)=l*(l+2) by ring]
    field_simp <;> ring
  rw [h,(hf.hasDerivAt.const_mul K).deriv]
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1406
#print axioms Manuscript15.ReviewV4.eq1407
#print axioms Manuscript15.ReviewV4.ratioOrderV4
#print axioms Manuscript15.ReviewV4.evenRatioV4
#print axioms Manuscript15.ReviewV4.oddRatioV4
#print axioms Manuscript15.ReviewV4.eq1412

-- M15v4|eq|1275|288|eq:grav-charge|-|eq1275|On any connected open time interval the scalar conservation ODE implies one constant charge, with kinetic density at all positive-scale points.
theorem eq1275 (a phi : ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hscalar : ∀ t ∈ J, HasDerivAt (fun u => a u^3*deriv phi u) 0 t) :
    ∃ Q : ℝ, (∀ t ∈ J, a t^3*deriv phi t=Q) ∧
      ∀ t ∈ J, 0<a t → (deriv phi t)^2/2=Q^2/(2*a t^6) := by
  have hd : DifferentiableOn ℝ (fun u => a u^3*deriv phi u) J :=
    fun t ht => (hscalar t ht).differentiableAt.differentiableWithinAt
  have hz : Set.EqOn (deriv (fun u => a u^3*deriv phi u)) 0 J :=
    fun t ht => (hscalar t ht).deriv
  obtain ⟨Q,hQ⟩ := hJ.exists_is_const_of_deriv_eq_zero hconn hd hz
  refine ⟨Q,hQ,?_⟩
  intro t ht ha
  exact scalar_energy_density (a t) (deriv phi t) Q ha.ne' (hQ t ht)

-- M15v4|eq|1276|288|eq:grav-lorentz-constraint|-|eq1276|Substitution of the actual scalar charge into the standard closed Friedmann constraint with Lambda=3/L^2. Not a variation of the action.
theorem eq1276 (a phi : ℝ → ℝ) (t L Q M : ℝ) (ha : 0<a t) (hL : 0<L) (hM : 0<M)
    (hQ : a t^3*deriv phi t=Q)
    (hf : (deriv a t)^2 = -1+a t^2/L^2+a t^2*((deriv phi t)^2/2)/(3*M^2)) :
    (deriv a t)^2 = -1+a t^2/L^2+chargeConstant Q M/a t^4 := by
  rw [scalar_energy_density (a t) (deriv phi t) Q ha.ne' hQ] at hf
  exact hf.trans (friedmann_constraint_reduction (a t) L Q M ha.ne' hM.ne')

-- M15v4|eq|1277|288|eq:grav-lorentz-evolution|-|eq1277|Substitution into the independent acceleration equation with pressure equal to density. No nonzero-velocity hypothesis; includes turning points.
theorem eq1277 (a phi : ℝ → ℝ) (t L Q M : ℝ) (ha : 0<a t) (hL : 0<L) (hM : 0<M)
    (hQ : a t^3*deriv phi t=Q)
    (hf : deriv (deriv a) t = a t/L^2-a t*((deriv phi t)^2/2+3*((deriv phi t)^2/2))/(6*M^2)) :
    deriv (deriv a) t = a t/L^2-2*chargeConstant Q M/a t^5 := by
  rw [scalar_energy_density (a t) (deriv phi t) Q ha.ne' hQ] at hf
  exact hf.trans (friedmann_acceleration_reduction (a t) L Q M ha.ne' hM.ne')

-- M15v4|eq|1279|288|eq:grav-euclid-constraint|-|eq1279|Reduction of the Euclidean homogeneous constraint with the specified negative fixed-flux contribution. No real positive-kinetic scalar or global analytic continuation assumed.
theorem eq1279 (a : ℝ → ℝ) (t L Q M v : ℝ) (ha : 0<a t) (hL : 0<L) (hM : 0<M)
    (hflux : a t^3*v=Q)
    (hf : (deriv a t)^2=1-a t^2/L^2-a t^2*(v^2/2)/(3*M^2)) :
    (deriv a t)^2=1-a t^2/L^2-chargeConstant Q M/a t^4 := by
  rw [scalar_energy_density (a t) v Q ha.ne' hflux] at hf
  have h := friedmann_constraint_reduction (a t) L Q M ha.ne' hM.ne'
  linarith only [hf,h]


section ConnectionConstants
open Real

def connOneV4 : ℝ := π*Real.Gamma (2/3)/Real.Gamma (5/6)^2
def connTwoV4 : ℝ := π*Real.Gamma (-2/3)/Real.Gamma (1/6)^2

private theorem connThirdV4 : Real.Gamma (2/3) = 2*π/(Real.sqrt 3*Real.Gamma (1/3)) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1/3)
  rw [show (1:ℝ)-1/3=2/3 by norm_num,show π*(1/3)=π/3 by ring,Real.sin_pi_div_three] at h
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)
  have hs : 0<Real.sqrt 3 := by positivity
  apply (eq_div_iff (mul_pos hs hp).ne').2
  calc
    _ = Real.sqrt 3*(Real.Gamma (1/3)*Real.Gamma (2/3)) := by ring
    _ = _ := by rw [h]; field_simp [hs.ne'] <;> ring

private theorem connSixthV4 : Real.Gamma (5/6) = 2*π/Real.Gamma (1/6) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1/6)
  rw [show (1:ℝ)-1/6=5/6 by norm_num,show π*(1/6)=π/6 by ring,Real.sin_pi_div_six] at h
  apply (eq_div_iff (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/6)).ne').2
  linarith only [h]

private theorem connNegativeV4 : Real.Gamma (-2/3) = -3/2*Real.Gamma (1/3) := by
  have h := Real.Gamma_add_one (by norm_num : (-2/3:ℝ)≠0)
  rw [show (-2/3:ℝ)+1=1/3 by norm_num] at h
  linarith only [h]

private theorem connDuplicationV4 : Real.Gamma (1/6)^2 =
    3*(2:ℝ)^(1/3:ℝ)*Real.Gamma (1/3)^4/(2*π) := by
  have h := Real.Gamma_mul_Gamma_add_half (1/6)
  rw [show (1/6:ℝ)+1/2=2/3 by norm_num,show (2:ℝ)*(1/6)=1/3 by norm_num,
    show (1:ℝ)-1/3=2/3 by norm_num,connThirdV4] at h
  have h2 := congrArg (fun x : ℝ => x^2) h
  simp only [mul_pow,div_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] at h2
  have ht : ((2:ℝ)^(2/3:ℝ))^2=2*(2:ℝ)^(1/3:ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),show (2/3:ℝ)*(↑(2:ℕ):ℝ)=1+1/3 by norm_num,
      Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  rw [ht] at h2
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)
  have hπ := Real.pi_pos
  field_simp [hp.ne',hπ.ne'] at h2 ⊢
  first | nlinarith only [h2] | apply mul_left_cancel₀ hπ.ne'; nlinarith only [h2]

-- M15v4|eq|1332|298|eq:grav-conn-A2|-|eq1332|Gamma recurrence, reflection and duplication give the negative connection coefficient.
theorem eq1332 : connTwoV4 = -π^2/((2:ℝ)^(1/3:ℝ)*Real.Gamma (1/3)^3) := by
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)
  have hπ := Real.pi_pos
  unfold connTwoV4
  rw [connNegativeV4,connDuplicationV4]
  field_simp [hp.ne', hπ.ne'] <;> ring

-- M15v4|eq|1333|298|eq:grav-conn-product|-|eq1333|The product is evaluated directly from the two original Gamma quotients.
theorem eq1333 : connOneV4*connTwoV4 = -π*Real.sqrt 3/4 := by
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)
  have hv := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/6)
  have hπ := Real.pi_pos
  have hs : 0<Real.sqrt 3 := by positivity
  unfold connOneV4 connTwoV4
  rw [connNegativeV4,connThirdV4,connSixthV4]
  field_simp [hp.ne',hv.ne',hπ.ne',hs.ne'] <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] <;> ring

-- M15v4|eq|1331|298|eq:grav-conn-A1|-|eq1331|Positive Gamma quotient with the exact real cube root of 32, from the product and the nonzero second coefficient.
theorem eq1331 : connOneV4 = Real.sqrt 3/((32:ℝ)^(1/3:ℝ)*π)*Real.Gamma (1/3)^3 := by
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)
  have hπ := Real.pi_pos
  have ht : (32:ℝ)^(1/3:ℝ)*(2:ℝ)^(1/3:ℝ)=4 := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤32) (by norm_num : (0:ℝ)≤2),
      show (32:ℝ)*2=4^3 by norm_num,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have hn : connTwoV4≠0 := by
    rw [eq1332]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hπ.ne')) (by positivity)
  apply mul_right_cancel₀ hn
  rw [eq1333,eq1332]
  rw [show (32:ℝ)^(1/3:ℝ)=4/(2:ℝ)^(1/3:ℝ) from (eq_div_iff (by positivity)).2 ht]
  field_simp [hp.ne',hπ.ne'] <;> ring

end ConnectionConstants

#print axioms Manuscript15.ReviewV4.connThirdV4
#print axioms Manuscript15.ReviewV4.connSixthV4
#print axioms Manuscript15.ReviewV4.connNegativeV4
#print axioms Manuscript15.ReviewV4.connDuplicationV4
#print axioms Manuscript15.ReviewV4.eq1332
#print axioms Manuscript15.ReviewV4.eq1333
#print axioms Manuscript15.ReviewV4.eq1331

/-- At a matched point, the Wick rotation of velocity, not a real
positive-kinetic scalar, gives the same sign reversal of the constraint. -/
theorem wick_velocity_constraint (a L C v : ℝ)
    (h : (Complex.I*(v:ℂ))^2 = ((-1+a^2/L^2+C/a^4:ℝ):ℂ)) :
    v^2 = 1-a^2/L^2-C/a^4 := by
  have he : (Complex.I*(v:ℂ))^2 = ((-v^2:ℝ):ℂ) := by
    push_cast
    rw [mul_pow,Complex.I_sq]
    ring
  rw [he] at h
  have hr : (-v^2:ℝ) = -1+a^2/L^2+C/a^4 := by exact_mod_cast h
  linarith

/-- Cubic factorization with three actual distinct ordered real roots. -/
theorem physical_cubic_factor (c : ℝ) (hc : 0<c) (hC : c<4/27) :
    ∃ x0 xm xp : ℝ, x0<0 ∧ 0<xm ∧ xm<2/3 ∧ 2/3<xp ∧ xp<1 ∧
      GravitationalEllipticAlgebra20261201.P x0 c=0 ∧
      GravitationalEllipticAlgebra20261201.P xm c=0 ∧
      GravitationalEllipticAlgebra20261201.P xp c=0 ∧
      ∀ x : ℝ, GravitationalEllipticAlgebra20261201.P x c=(x-x0)*(x-xm)*(x-xp) := by
  obtain ⟨x0,xm,xp,h0,hm,hmb,hpb,hp,e0,em,ep⟩ :=
    GravRootsPeriodsContact20261201.three_distinct_physical_roots c hc hC
  have e0' : x0^3-x0^2+c=0 := e0
  have em' : xm^3-xm^2+c=0 := em
  have ep' : xp^3-xp^2+c=0 := ep
  have hm0 : xm-x0 ≠ 0 := by linarith
  have hp0 : xp-x0 ≠ 0 := by linarith
  have hpm : xp-xm ≠ 0 := by linarith
  have h1 : (xm-x0)*(xm^2+xm*x0+x0^2-xm-x0)=0 := by
    linear_combination em'-e0'
  have h2 : (xp-x0)*(xp^2+xp*x0+x0^2-xp-x0)=0 := by
    linear_combination ep'-e0'
  have h1' := (mul_eq_zero.mp h1).resolve_left hm0
  have h2' := (mul_eq_zero.mp h2).resolve_left hp0
  have h3 : (xp-xm)*(x0+xm+xp-1)=0 := by linear_combination h2'-h1'
  have hs : x0+xm+xp=1 := by linarith only [(mul_eq_zero.mp h3).resolve_left hpm]
  have hpair : x0*xm+x0*xp+xm*xp=0 := by
    linear_combination -h1'+(x0+xm)*hs
  have hp' : x0*xm*xp= -c := by
    linear_combination e0'-x0^2*hs+x0*hpair
  refine ⟨x0,xm,xp,h0,hm,hmb,hpb,hp,e0,em,ep,?_⟩
  intro x
  unfold GravitationalEllipticAlgebra20261201.P
  linear_combination x^2*hs-x*hpair+hp'

-- M15v4|eq|1280|289|eq:grav-polynomial|-|eq1280|The normalized Lorentzian and Euclidean polynomial expressions follow from the two constraints, with physical_cubic_factor separately proving the three ordered real roots and exact factorization.
theorem eq1280 (a L C : ℝ) (ha : 0<a) (hL : 0<L) :
    let x := a^2/L^2
    let c := C/L^4
    (2*x)^2*(-1+a^2/L^2+C/a^4)=4*GravitationalEllipticAlgebra20261201.P x c ∧
    (2*x)^2*(1-a^2/L^2-C/a^4)= -4*GravitationalEllipticAlgebra20261201.P x c := by
  dsimp only
  unfold GravitationalEllipticAlgebra20261201.P
  constructor
  · convert lorentzian_constraint_polynomial a L C ha.ne' hL.ne' using 1 <;> ring
  · convert euclidean_constraint_polynomial a L C ha.ne' hL.ne' using 1 <;> ring

/-- Dimensionless scale in actual conformal time with inverse clock t(eta). -/
def gravX (L : ℝ) (a clock : ℝ → ℝ) (η : ℝ) : ℝ := (a (clock η))^2/L^2

private theorem gravX_deriv (L : ℝ) (a clock : ℝ → ℝ) (η : ℝ)
    (hd : DifferentiableAt ℝ a (clock η)) (ht : HasDerivAt clock (a (clock η)) η) :
    HasDerivAt (gravX L a clock) (2*(a (clock η))^2/L^2*deriv a (clock η)) η := by
  have h := ((hd.hasDerivAt.comp η ht).pow 2).div_const (L^2)
  change HasDerivAt (gravX L a clock)
    (2 * a (clock η) ^ 1 * (deriv a (clock η) * a (clock η)) / L^2) η at h
  convert h using 1 <;> ring

-- M15v4|eq|1281|289|eq:grav-conformal-ode|-|eq1281|Actual chain-rule derivative in conformal time, with inverse-clock derivative a(t). Both Lorentzian and Euclidean signs follow from their respective constraints.
theorem eq1281 (L C : ℝ) (a clock : ℝ → ℝ) (η : ℝ)
    (hL : 0<L) (ha : 0<a (clock η))
    (hd : DifferentiableAt ℝ a (clock η)) (ht : HasDerivAt clock (a (clock η)) η) :
    ((deriv a (clock η))^2 = -1+(a (clock η))^2/L^2+C/(a (clock η))^4 →
      (deriv (gravX L a clock) η)^2=4*GravitationalEllipticAlgebra20261201.P (gravX L a clock η) (C/L^4)) ∧
    ((deriv a (clock η))^2 = 1-(a (clock η))^2/L^2-C/(a (clock η))^4 →
      (deriv (gravX L a clock) η)^2= -4*GravitationalEllipticAlgebra20261201.P (gravX L a clock η) (C/L^4)) := by
  rw [(gravX_deriv L a clock η hd ht).deriv]
  constructor
  · intro hh
    rw [mul_pow,hh]
    unfold gravX GravitationalEllipticAlgebra20261201.P
    convert lorentzian_constraint_polynomial (a (clock η)) L C ha.ne' hL.ne' using 1 <;> ring
  · intro hh
    rw [mul_pow,hh]
    unfold gravX GravitationalEllipticAlgebra20261201.P
    convert euclidean_constraint_polynomial (a (clock η)) L C ha.ne' hL.ne' using 1 <;> ring

-- M15v4|eq|1350|301|eq:grav-static-radius|-|eq1350|Solve the simultaneous zero velocity and acceleration equations at positive radius, recovering the critical charge as well.
theorem eq1350 (a L C : ℝ) (ha : 0 < a) (hL : 0 < L) :
    (-1+a^2/L^2+C/a^4=0 ∧ a/L^2-2*C/a^5=0) ↔
    (a=L*Real.sqrt (2/3) ∧ C=4*L^4/27) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
  have hr : a=L*Real.sqrt (2/3) ↔ a^2=L^2*(2/3) := by
    rw [show L^2*(2/3)=(L*Real.sqrt (2/3))^2 by rw [mul_pow,hs]]
    have hn : 0 < L*Real.sqrt (2/3) := by positivity
    constructor
    · intro h; rw [h]
    · intro h; nlinarith [sq_nonneg (a-L*Real.sqrt (2/3))]
  rw [hr]
  have he : -1+a^2/L^2+C/a^4=0 ↔ -L^2*a^4+a^6+C*L^2=0 := by
    have h : L^2*a^4*(-1+a^2/L^2+C/a^4)=-L^2*a^4+a^6+C*L^2 := by field_simp <;> ring
    rw [← h,mul_eq_zero,or_iff_right (show L^2*a^4 ≠ 0 by positivity)]
  have hf : a/L^2-2*C/a^5=0 ↔ a^6-2*C*L^2=0 := by
    have h : L^2*a^5*(a/L^2-2*C/a^5)=a^6-2*C*L^2 := by field_simp <;> ring
    rw [← h,mul_eq_zero,or_iff_right (show L^2*a^5 ≠ 0 by positivity)]
  rw [he,hf]
  constructor
  · rintro ⟨e,f⟩
    have h : a^2=L^2*(2/3) := by
      apply mul_left_cancel₀ (pow_ne_zero 4 ha.ne')
      linear_combination 2/3*e + 1/3*f
    refine ⟨h,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hL.ne')
    rw [show a^6=(a^2)^3 by ring,h] at f
    linear_combination -1/2*f
  · rintro ⟨h,rfl⟩
    rw [show a^6=(a^2)^3 by ring,show a^4=(a^2)^2 by ring,h]
    constructor <;> ring

-- M15v4|eq|1352|301|eq:grav-static-linear|-|eq1352|The derivative at fixed charge applied to an arbitrary perturbation, using the static acceleration condition.
theorem eq1352 (a L C δ : ℝ) (ha : 0 < a) (hL : 0 < L) (hf : a/L^2-2*C/a^5=0) :
    HasDerivAt (fun s : ℝ => (a+s*δ)/L^2-2*C/(a+s*δ)^5) (6/L^2*δ) 0 := by
  have h := (hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id' (0:ℝ)).mul_const δ)
  have hn : (a+(0:ℝ)*δ)^5 ≠ 0 := by simpa using pow_ne_zero 5 ha.ne'
  convert (h.div_const (L^2)).sub ((hasDerivAt_const (0:ℝ) (2*C)).div (h.pow 5) hn) using 1
  simp only [Pi.pow_apply,Pi.add_apply,zero_mul,zero_add,add_zero,one_mul]
  have hh : a^6=2*C*L^2 := by field_simp at hf <;> nlinarith
  have hc : C=a^6/(2*L^2) := by field_simp <;> nlinarith
  rw [hc]
  field_simp <;> ring

-- M15v4|eq|1353|301|eq:grav-static-linear-eta|-|eq1353|At constant scale the conformal second derivative is a squared times the proper time acceleration.
theorem eq1353 (a L δ w : ℝ) (hL : 0 < L) (hr : a=L*Real.sqrt (2/3)) (hw : w=6/L^2*δ) :
    a^2*w=4*δ := by
  rw [hr,hw,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)]
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1350
#print axioms Manuscript15.ReviewV4.eq1352
#print axioms Manuscript15.ReviewV4.eq1353

-- M15v4|eq|1282|289|eq:grav-weierstrass|-|eq1282|The actual derivative survives the shift w=x-1/3, with the exact Weierstrass cubic and both invariants.
theorem eq1282 (x : ℝ → ℝ) (η c : ℝ) (hd : DifferentiableAt ℝ x η)
    (h : (deriv x η)^2=4*GravitationalEllipticAlgebra20261201.P (x η) c) :
    (deriv (fun u => x u-1/3) η)^2=
      4*(x η-1/3)^3-(4/3)*(x η-1/3)-(8/27-4*c) := by
  rw [(hd.hasDerivAt.sub_const (1/3)).deriv,h]
  have he := GravitationalEllipticAlgebra20261201.weierstrass_shift (x η-1/3) c
  rw [show x η-1/3+1/3=x η by ring] at he
  exact he

/-- The invariant g2 follows from the exact shifted coefficient identity, not a new definition alone. -/
theorem grav_shift_coefficients (w c : ℝ) :
    4*GravitationalEllipticAlgebra20261201.P (w+1/3) c=
      4*w^3-(4/3)*w-(8/27-4*c) := GravitationalEllipticAlgebra20261201.weierstrass_shift w c


-- M15v4|eq|1283|289|eq:grav-g2|-|eq1283|The linear Weierstrass coefficient is uniquely forced to be 4/3 by the shifted polynomial identity; the constant coefficient is determined simultaneously.
theorem eq1283 (c A B : ℝ)
    (h : ∀ w : ℝ, 4*GravitationalEllipticAlgebra20261201.P (w+1/3) c=4*w^3-A*w-B) :
    A=4/3 ∧ B=8/27-4*c := by
  have h0 := (h 0).symm.trans (grav_shift_coefficients 0 c)
  have h1 := (h 1).symm.trans (grav_shift_coefficients 1 c)
  norm_num at h0 h1
  constructor <;> linarith

end Manuscript15.ReviewV4
end
#print axioms Manuscript15.ReviewV4.eq1249
#print axioms Manuscript15.ReviewV4.eq1246
#print axioms Manuscript15.ReviewV4.eq1247
#print axioms Manuscript15.ReviewV4.eq1248
#print axioms Manuscript15.ReviewV4.prop15_1
#print axioms Manuscript15.ReviewV4.eq1250
#print axioms Manuscript15.ReviewV4.eq1252
#print axioms Manuscript15.ReviewV4.eq1253
#print axioms Manuscript15.ReviewV4.eq1254
#print axioms Manuscript15.ReviewV4.eq1255
#print axioms Manuscript15.ReviewV4.eq1256
#print axioms Manuscript15.ReviewV4.eq1257
#print axioms Manuscript15.ReviewV4.eq1263
#print axioms Manuscript15.ReviewV4.eq1259
#print axioms Manuscript15.ReviewV4.eq1261
#print axioms Manuscript15.ReviewV4.eq1265
#print axioms Manuscript15.ReviewV4.eq1266
#print axioms Manuscript15.ReviewV4.eq1268
#print axioms Manuscript15.ReviewV4.eq1269
#print axioms Manuscript15.ReviewV4.fixed_inverse_square
#print axioms Manuscript15.ReviewV4.all_inverse_square
#print axioms Manuscript15.ReviewV4.inverse_square_functional
#print axioms Manuscript15.ReviewV4.prop15_2
#print axioms Manuscript15.ReviewV4.eq1264
#print axioms Manuscript15.ReviewV4.eq1267
#print axioms Manuscript15.ReviewV4.cardioid_ray_unique
#print axioms Manuscript15.ReviewV4.cardioid_chart_cover
#print axioms Manuscript15.ReviewV4.radObsN_on_iff
#print axioms Manuscript15.ReviewV4.radObsN_match
#print axioms Manuscript15.ReviewV4.completedTraceN_iff
#print axioms Manuscript15.ReviewV4.inverse_square_power
#print axioms Manuscript15.ReviewV4.cor15_4
#print axioms Manuscript15.ReviewV4.eq1270
#print axioms Manuscript15.ReviewV4.eq1271
#print axioms Manuscript15.ReviewV4.phase_eq_of_mand_eq
#print axioms Manuscript15.ReviewV4.chart_recover
#print axioms Manuscript15.ReviewV4.chart_injective
#print axioms Manuscript15.ReviewV4.chart_avoids_infty
#print axioms Manuscript15.ReviewV4.chart_atTop
#print axioms Manuscript15.ReviewV4.chart_atBot
#print axioms Manuscript15.ReviewV4.compactChartN_continuous
#print axioms Manuscript15.ReviewV4.compactChartN_injective
#print axioms Manuscript15.ReviewV4.compactChartN_range
#print axioms Manuscript15.ReviewV4.compactCardioidHomeo
#print axioms Manuscript15.ReviewV4.compactCardioidHomeo_spec
#print axioms Manuscript15.ReviewV4.uniform_integralN
#print axioms Manuscript15.ReviewV4.uniform_productN
#print axioms Manuscript15.ReviewV4.eq1262
#print axioms Manuscript15.ReviewV4.thm15_3
#print axioms Manuscript15.ReviewV4.eq1272
#print axioms Manuscript15.ReviewV4.eq1275
#print axioms Manuscript15.ReviewV4.eq1276
#print axioms Manuscript15.ReviewV4.eq1277
#print axioms Manuscript15.ReviewV4.eq1279
#print axioms Manuscript15.ReviewV4.wick_velocity_constraint
#print axioms Manuscript15.ReviewV4.physical_cubic_factor
#print axioms Manuscript15.ReviewV4.eq1280
#print axioms Manuscript15.ReviewV4.gravX_deriv
#print axioms Manuscript15.ReviewV4.eq1281
#print axioms Manuscript15.ReviewV4.eq1282
#print axioms Manuscript15.ReviewV4.grav_shift_coefficients
#print axioms Manuscript15.ReviewV4.eq1283
#print axioms Manuscript15.ReviewV4.period_bounds
#print axioms Manuscript15.ReviewV4.sqSin_inj
#print axioms Manuscript15.ReviewV4.sqSin_surj
#print axioms Manuscript15.ReviewV4.periodWeight_integrable
#print axioms Manuscript15.ReviewV4.periodWeight_K
#print axioms Manuscript15.ReviewV4.periodChange
#print axioms Manuscript15.ReviewV4.lorentzSub_image
#print axioms Manuscript15.ReviewV4.lorentzSub_inj
#print axioms Manuscript15.ReviewV4.euclidSub_image
#print axioms Manuscript15.ReviewV4.euclidSub_inj
#print axioms Manuscript15.ReviewV4.lorentzSub_der
#print axioms Manuscript15.ReviewV4.euclidSub_der
#print axioms Manuscript15.ReviewV4.jacRatio
#print axioms Manuscript15.ReviewV4.eq1289
#print axioms Manuscript15.ReviewV4.eq1290
#print axioms Manuscript15.ReviewV4.eq1293

noncomputable section
namespace Manuscript15.ReviewV4
open Real MeasureTheory Filter Topology

/-! The equianharmonic endpoint with its moving positive root. The square
substitution removes the endpoint singularity before dominated convergence.
These are supporting analytic lemmas, not a Gamma evaluation. -/
def eqCubic (a x : ℝ) : ℝ := 4*x^3-a*x-1

def eqRootCoeff (q : ℝ) : ℝ := 4*q^2-1/q

def eqSmoothDen (q u : ℝ) : ℝ := 4*u^4+12*q*u^2+8*q^2+1/q

def eqSmoothWeight (q u : ℝ) : ℝ := 2/Real.sqrt (eqSmoothDen q u)

theorem eq_positive_root_bound (a q q0 : ℝ) (ha : 0≤a) (hq : 0<q)
    (hq0 : 1/2≤q0) (h0 : 4*q0^3=1) (hr : eqCubic a q=0) :
    q0≤q ∧ q-q0≤a/2 := by
  unfold eqCubic at hr
  have he : 4*(q-q0)*(q^2+q*q0+q0^2)=a*q := by nlinarith only [hr,h0]
  have hq0p : 0<q0 := by linarith
  have hp : 0<q^2+q*q0+q0^2 := by positivity
  have hle : q0≤q := by
    by_contra! hh
    have hn : 4*(q-q0)*(q^2+q*q0+q0^2)<0 := mul_neg_of_neg_of_pos (by linarith) hp
    linarith [mul_nonneg ha hq.le]
  refine ⟨hle,?_⟩
  have hqhalf : 1/2≤q := hq0.trans hle
  have hdiff : 0≤q-q0 := sub_nonneg.mpr hle
  have hsum : q/2≤q^2+q*q0+q0^2 := by
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hqhalf),mul_nonneg hq.le hq0p.le,sq_nonneg q0]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0≤4*(q-q0) by positivity)
  have hc : 2*(q-q0)≤a := by
    by_contra! hn
    have hpos := mul_pos (sub_pos.mpr hn) hq
    nlinarith only [he,hmul,hpos]
  linarith

theorem eq_root_coeff (a q : ℝ) (hq : 0<q) (h : eqCubic a q=0) : a=eqRootCoeff q := by
  unfold eqCubic at h
  unfold eqRootCoeff
  field_simp [hq.ne']
  nlinarith only [h]

theorem eq_square_factor (q u : ℝ) (hq : 0<q) :
    eqCubic (eqRootCoeff q) (q+u^2)=u^2*eqSmoothDen q u := by
  unfold eqCubic eqRootCoeff eqSmoothDen
  field_simp [hq.ne'] <;> ring

theorem eq_smooth_den_lower (q u : ℝ) (hq : 1/2≤q) :
    (1+u^2)^2≤eqSmoothDen q u := by
  have hq' : 0<q := by linarith
  have h1 := mul_nonneg (show 0≤q-1/2 by linarith) (show 0≤q+1/2 by linarith)
  have h2 := mul_nonneg (show 0≤12*q-2 by linarith) (sq_nonneg u)
  unfold eqSmoothDen
  nlinarith only [h1,h2,sq_nonneg (u^2),show 0≤1/q by positivity]

theorem eq_smooth_majorant (q u : ℝ) (hq : 1/2≤q) :
    ‖eqSmoothWeight q u‖≤2*(1+u^2)⁻¹ := by
  have hp : 0<1+u^2 := by positivity
  have H := eq_smooth_den_lower q u hq
  have hd : 0<eqSmoothDen q u := lt_of_lt_of_le (by positivity) H
  have hs : 1+u^2≤Real.sqrt (eqSmoothDen q u) := by
    have H' := Real.sqrt_le_sqrt H
    rwa [Real.sqrt_sq hp.le] at H'
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤eqSmoothWeight q u by unfold eqSmoothWeight; positivity)]
  unfold eqSmoothWeight
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hp hs

private theorem eq_weight_meas (q : ℝ) : Measurable (eqSmoothWeight q) := by
  unfold eqSmoothWeight eqSmoothDen
  fun_prop

theorem eq_weight_integrable (q : ℝ) (hq : 1/2≤q) :
    IntegrableOn (eqSmoothWeight q) (Set.Ioi 0) := by
  have hb : Integrable (fun u : ℝ => 2*(1+u^2)⁻¹) := integrable_inv_one_add_sq.const_mul 2
  exact (hb.integrableOn (s := Set.Ioi (0:ℝ))).mono' (eq_weight_meas q).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => eq_smooth_majorant q u hq)

private theorem eq_square_image (q : ℝ) : (fun u : ℝ => q+u^2) '' Set.Ioi 0=Set.Ioi q := by
  ext x; constructor
  · rintro ⟨u,hu,rfl⟩
    change q<q+u^2
    have hu' : 0<u := hu
    nlinarith [mul_pos hu' hu']
  · intro hx
    have hx' : 0<x-q := sub_pos.mpr hx
    refine ⟨Real.sqrt (x-q),Real.sqrt_pos.2 hx',?_⟩
    change q+(Real.sqrt (x-q))^2=x
    rw [Real.sq_sqrt hx'.le]
    ring

private theorem eq_square_inj (q : ℝ) : Set.InjOn (fun u : ℝ => q+u^2) (Set.Ioi 0) := by
  intro u hu v hv h
  have hu' : 0<u := hu
  have hv' : 0<v := hv
  have he : (u-v)*(u+v)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))

/-- Actual improper integral after the square substitution, including integrability. -/
theorem eq_period_square (q : ℝ) (hq : 1/2≤q) :
    IntegrableOn (fun x => (Real.sqrt (eqCubic (eqRootCoeff q) x))⁻¹) (Set.Ioi q) ∧
    (∫ x in Set.Ioi q, (Real.sqrt (eqCubic (eqRootCoeff q) x))⁻¹) =
      ∫ u in Set.Ioi 0, eqSmoothWeight q u := by
  have hq' : 0<q := by linarith
  let f := fun u : ℝ => q+u^2
  let g := fun x : ℝ => (Real.sqrt (eqCubic (eqRootCoeff q) x))⁻¹
  have hd : ∀ u ∈ Set.Ioi (0:ℝ), HasDerivWithinAt f (2*u) (Set.Ioi 0) u := by
    intro u hu
    apply HasDerivAt.hasDerivWithinAt
    have H := ((hasDerivAt_id u).pow 2).const_add q
    convert H using 1 <;> simp [f] <;> ring
  have he : Set.EqOn (fun u : ℝ => |2*u| • g (f u)) (eqSmoothWeight q) (Set.Ioi 0) := by
    intro u hu
    have hu' : 0<u := hu
    have hp : 0<eqSmoothDen q u := lt_of_lt_of_le (by positivity : 0<(1+u^2)^2) (eq_smooth_den_lower q u hq)
    change |2*u| * (Real.sqrt (eqCubic (eqRootCoeff q) (q+u^2)))⁻¹=2/Real.sqrt (eqSmoothDen q u)
    rw [eq_square_factor q u hq',abs_of_pos (by positivity : 0<2*u),Real.sqrt_mul (sq_nonneg u),Real.sqrt_sq hu'.le]
    field_simp [hu'.ne',(Real.sqrt_pos.2 hp).ne'] <;> ring
  change IntegrableOn g (Set.Ioi q) ∧ (∫ x in Set.Ioi q, g x)=_
  have him : f '' Set.Ioi 0=Set.Ioi q := eq_square_image q
  have hi : Set.InjOn f (Set.Ioi 0) := eq_square_inj q
  constructor
  · rw [←him,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi g]
    exact (integrableOn_congr_fun he measurableSet_Ioi).2 (eq_weight_integrable q hq)
  · rw [←him,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi g,setIntegral_congr_fun measurableSet_Ioi he]

/-- Dominated convergence of the genuine regularized integrals. -/
theorem eq_smooth_period_limit (q : ℝ → ℝ) (q0 : ℝ) (hq0 : 1/2≤q0)
    (hq : ∀ᶠ r in atTop, 1/2≤q r) (hl : Tendsto q atTop (nhds q0)) :
    Tendsto (fun r => ∫ u in Set.Ioi 0, eqSmoothWeight (q r) u) atTop
      (nhds (∫ u in Set.Ioi 0, eqSmoothWeight q0 u)) := by
  have hb : Integrable (fun u : ℝ => 2*(1+u^2)⁻¹) := integrable_inv_one_add_sq.const_mul 2
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => 2*(1+u^2)⁻¹)
  · exact Filter.Eventually.of_forall fun r => (eq_weight_meas (q r)).aestronglyMeasurable
  · filter_upwards [hq] with r hr
    exact Filter.Eventually.of_forall fun u => eq_smooth_majorant (q r) u hr
  · exact hb.integrableOn
  · apply Filter.Eventually.of_forall
    intro u
    have hq0' : 0<q0 := by linarith
    have h1 : ContinuousAt (fun z : ℝ => eqSmoothDen z u) q0 := by
      unfold eqSmoothDen
      fun_prop (disch := positivity)
    have hp : 0<eqSmoothDen q0 u := lt_of_lt_of_le (by positivity : 0<(1+u^2)^2) (eq_smooth_den_lower q0 u hq0)
    have hc : ContinuousAt (fun z : ℝ => eqSmoothWeight z u) q0 := by
      unfold eqSmoothWeight
      exact continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp h1) (Real.sqrt_pos.2 hp).ne'
    exact hc.tendsto.comp hl

/-- Limit of the actual exterior integrals in the root-normalized family. -/
theorem eq_exterior_period_limit (q : ℝ → ℝ) (q0 : ℝ) (hq0 : 1/2≤q0)
    (h0 : 4*q0^3=1) (hq : ∀ᶠ r in atTop, 1/2≤q r) (hl : Tendsto q atTop (nhds q0)) :
    Tendsto (fun r => ∫ x in Set.Ioi (q r), (Real.sqrt (eqCubic (eqRootCoeff (q r)) x))⁻¹) atTop
      (nhds (∫ x in Set.Ioi q0, (Real.sqrt (4*x^3-1))⁻¹)) := by
  have hq0' : 0<q0 := by linarith
  have hz : eqRootCoeff q0=0 := by
    unfold eqRootCoeff
    field_simp [hq0'.ne']
    nlinarith only [h0]
  have he := (eq_period_square q0 hq0).2
  simp only [hz,eqCubic,zero_mul,sub_zero] at he
  rw [he]
  apply (eq_smooth_period_limit q q0 hq0 hq hl).congr'
  filter_upwards [hq] with r hr
  exact (eq_period_square (q r) hr).2.symm


section ExteriorScaling
open GravitationalEllipticAlgebra20261201 (P)

def gravScale (r : ℝ) : ℝ := (8*(1+2*r)/27 : ℝ)^(1/6:ℝ)
def gravAlpha (r : ℝ) : ℝ := 4/(3*gravScale r^4)
def gravEqEnd : ℝ := 1/(4:ℝ)^(1/3:ℝ)

theorem gravEqEnd_spec : 1/2≤gravEqEnd ∧ 4*gravEqEnd^3=1 := by
  have hc : ((4:ℝ)^(1/3:ℝ))^3=4 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4)]
    norm_num
  have hp : 0<(4:ℝ)^(1/3:ℝ) := by positivity
  unfold gravEqEnd
  constructor
  · apply (le_div_iff₀ hp).2
    by_contra! hh
    let d := (4:ℝ)^(1/3:ℝ)
    have hd : 2<d := by unfold d; linarith
    have hn : 0<(d-2)*(d^2+2*d+4) := mul_pos (sub_pos.mpr hd) (by positivity)
    unfold d at hn
    nlinarith only [hc,hn]
  · rw [div_pow,hc]; norm_num

theorem gravScale_spec (r : ℝ) (hr : 0<r) :
    0<gravScale r ∧ gravScale r^6=8*(1+2*r)/27 := by
  unfold gravScale
  refine ⟨by positivity,?_⟩
  rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ)≤8*(1+2*r)/27)]
  norm_num

theorem gravAlpha_zero : Tendsto gravAlpha atTop (nhds 0) := by
  have hG : Tendsto (fun r : ℝ => 8*(1+2*r)/27) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro y
    filter_upwards [eventually_ge_atTop (27*y/16)] with r hr
    linarith
  have hb : Tendsto gravScale atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp hG
  have hd : Tendsto (fun r => 3*gravScale r^4) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro y
    filter_upwards [hb.eventually (eventually_ge_atTop (max 1 y))] with r hr
    have h1 : 1≤gravScale r := (le_max_left _ _).trans hr
    have h2 : y≤gravScale r := (le_max_right _ _).trans hr
    have h3 : gravScale r≤gravScale r^2 := by nlinarith
    nlinarith [sq_nonneg (gravScale r^2-1)]
  change Tendsto (fun r => 4/(3*gravScale r^4)) atTop (nhds 0)
  simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero] using (hd.inv_tendsto_atTop.const_mul (4:ℝ))

/-- The exterior branch in the original dimensionless coordinate x. -/
theorem gravExteriorExists (r : ℝ) (hr : 0<r) : ∃! x : ℝ, 1<x ∧ P x (-4*r/27)=0 := by
  let f := fun x : ℝ => P x (-4*r/27)
  have hc : Continuous f := by unfold f P; fun_prop
  have lo : f 1<0 := by unfold f P; linarith
  have hi : 0<f (r+2) := by
    unfold f P
    nlinarith [sq_nonneg r,show 0<r^3 by positivity]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (1:ℝ)≤r+2 by linarith) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f (r+2)) from ⟨lo.le,hi.le⟩)
  have hx1 : 1<x := lt_of_le_of_ne hx.1 (by intro h; rw [←h] at he; linarith)
  refine ⟨x,⟨hx1,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have hp : 0<y^2+y*x+x^2-y-x := by nlinarith [mul_pos (show 0<y by linarith) (show 0<x by linarith)]
  unfold f P at he
  unfold P at hy'
  have hv : (y-x)*(y^2+y*x+x^2-y-x)=0 := by linear_combination hy'-he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hp.ne')

def gravExterior (r : ℝ) := if h : 0<r then (gravExteriorExists r h).exists.choose else 1

theorem gravExterior_spec (r : ℝ) (hr : 0<r) :
    1<gravExterior r ∧ P (gravExterior r) (-4*r/27)=0 := by
  rw [gravExterior,dif_pos hr]
  exact (gravExteriorExists r hr).exists.choose_spec

def gravQroot (r : ℝ) := (gravExterior r-1/3)/gravScale r^2

theorem gravScaledPolynomial (r z : ℝ) (hr : 0<r) :
    P (1/3+gravScale r^2*z) (-4*r/27) = (gravScale r^3/2)^2*eqCubic (gravAlpha r) z := by
  obtain ⟨hb,h6⟩ := gravScale_spec r hr
  unfold P eqCubic gravAlpha
  rw [show (gravScale r^3/2)^2*(4*z^3-4/(3*gravScale r^4)*z-1) =
    gravScale r^6*z^3-gravScale r^2*z/3-gravScale r^6/4 by field_simp [hb.ne'] <;> ring]
  linear_combination h6/4

theorem gravQbounds (r : ℝ) (hr : 0<r) : gravEqEnd≤gravQroot r ∧
    gravQroot r-gravEqEnd≤gravAlpha r/2 ∧ gravAlpha r=eqRootCoeff (gravQroot r) := by
  have hb := (gravScale_spec r hr).1
  obtain ⟨hx,he⟩ := gravExterior_spec r hr
  have hq : 0<gravQroot r := div_pos (by linarith : 0<gravExterior r-1/3) (by positivity)
  have ha : 0≤gravAlpha r := by unfold gravAlpha; positivity
  have hh := gravScaledPolynomial r (gravQroot r) hr
  rw [show 1/3+gravScale r^2*gravQroot r=gravExterior r by unfold gravQroot; field_simp [hb.ne'] <;> ring,he] at hh
  have hz := (mul_eq_zero.mp hh.symm).resolve_left (by positivity)
  have h := eq_positive_root_bound _ _ _ ha hq gravEqEnd_spec.1 gravEqEnd_spec.2 hz
  exact ⟨h.1,h.2,eq_root_coeff _ _ hq hz⟩

/-- Scaled integral in the same x-coordinate as (1289). -/
def gravTLnegative (r : ℝ) := ∫ x in Set.Ioi (gravExterior r), (Real.sqrt (P x (-4*r/27)))⁻¹

theorem gravPeriodChange (r : ℝ) (hr : 0<r) :
    IntegrableOn (fun x => (Real.sqrt (P x (-4*r/27)))⁻¹) (Set.Ioi (gravExterior r)) ∧
    gravScale r*gravTLnegative r = 2*(∫ z in Set.Ioi (gravQroot r),
      (Real.sqrt (eqCubic (eqRootCoeff (gravQroot r)) z))⁻¹) := by
  have hb := (gravScale_spec r hr).1
  have hb2 : 0<gravScale r^2 := by positivity
  have hq := gravQbounds r hr
  let f := fun z : ℝ => 1/3+gravScale r^2*z
  let g := fun x : ℝ => (Real.sqrt (P x (-4*r/27)))⁻¹
  let k := fun z : ℝ => (Real.sqrt (eqCubic (eqRootCoeff (gravQroot r)) z))⁻¹
  let s := Set.Ioi (gravQroot r)
  have hm : MeasurableSet s := measurableSet_Ioi
  have him : f '' s=Set.Ioi (gravExterior r) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change (gravExterior r-1/3)/gravScale r^2<z at hz
      change gravExterior r<1/3+gravScale r^2*z
      nlinarith only [(div_lt_iff₀ hb2).mp hz]
    · intro hx
      refine ⟨(x-1/3)/gravScale r^2,?_,?_⟩
      · exact div_lt_div_of_pos_right (sub_lt_sub_right (show gravExterior r<x from hx) _) hb2
      · unfold f; field_simp [hb.ne'] <;> ring
  have hi : Set.InjOn f s := by
    intro z hz w hw h
    exact mul_left_cancel₀ hb2.ne' (add_left_cancel h)
  have hd : ∀ z ∈ s, HasDerivWithinAt f (gravScale r^2) s z := by
    intro z hz
    apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul (gravScale r^2)).const_add (1/3:ℝ))
  have he : Set.EqOn (fun z => |gravScale r^2| • g (f z)) (fun z => (2/gravScale r)*k z) s := by
    intro z hz
    change |gravScale r^2| * (Real.sqrt (P (1/3+gravScale r^2*z) (-4*r/27)))⁻¹ = _
    rw [abs_of_pos hb2,gravScaledPolynomial r z hr,hq.2.2,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : 0≤gravScale r^3/2),mul_inv_rev]
    unfold k
    rw [show (gravScale r^3/2)⁻¹=2/gravScale r^3 by rw [inv_div]]
    field_simp [hb.ne'] <;> ring
  have hk : IntegrableOn k s := (eq_period_square _ (gravEqEnd_spec.1.trans hq.1)).1
  constructor
  · change IntegrableOn g (Set.Ioi (gravExterior r))
    rw [←him,integrableOn_image_iff_integrableOn_abs_deriv_smul hm hd hi g]
    exact (integrableOn_congr_fun he hm).2 (hk.const_mul (2/gravScale r))
  · change gravScale r*(∫ x in Set.Ioi (gravExterior r), g x)=2*(∫ z in s, k z)
    rw [←him,integral_image_eq_integral_abs_deriv_smul hm hd hi g,setIntegral_congr_fun hm he,integral_const_mul]
    field_simp [hb.ne'] <;> ring

theorem gravQroot_limit : Tendsto gravQroot atTop (nhds gravEqEnd) := by
  have hu : Tendsto (fun r => gravEqEnd+gravAlpha r/2) atTop (nhds gravEqEnd) := by
    simpa using (gravAlpha_zero.div_const 2).const_add gravEqEnd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (gravQbounds r hr).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    linarith only [(gravQbounds r hr).2.1]

-- M15v4|eq|1295|291|eq:grav-eq-limit|-|eq1295|Actual exterior integral at c=-4r/27, from its unique root above one. The limiting half-period is the integral in (1294), with no Gamma evaluation assumed.
theorem eq1295 : Tendsto (fun r : ℝ => gravScale r*gravTLnegative r) atTop
    (nhds (2*(∫ z in Set.Ioi gravEqEnd, (Real.sqrt (4*z^3-1))⁻¹))) := by
  have hq : ∀ᶠ r in atTop, 1/2≤gravQroot r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact gravEqEnd_spec.1.trans (gravQbounds r hr).1
  have h := eq_exterior_period_limit gravQroot gravEqEnd gravEqEnd_spec.1 gravEqEnd_spec.2 hq gravQroot_limit
  apply (h.const_mul (2:ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (gravPeriodChange r hr).2.symm

end ExteriorScaling

#print axioms Manuscript15.ReviewV4.gravEqEnd_spec
#print axioms Manuscript15.ReviewV4.gravScale_spec
#print axioms Manuscript15.ReviewV4.gravAlpha_zero
#print axioms Manuscript15.ReviewV4.gravExteriorExists
#print axioms Manuscript15.ReviewV4.gravExterior_spec
#print axioms Manuscript15.ReviewV4.gravScaledPolynomial
#print axioms Manuscript15.ReviewV4.gravQbounds
#print axioms Manuscript15.ReviewV4.gravPeriodChange
#print axioms Manuscript15.ReviewV4.gravQroot_limit
#print axioms Manuscript15.ReviewV4.eq1295

/-! Exact affine Mordell map, contact jet, division polynomials and rational
isogeny chart. These are not claims about the global algebraic group law. -/
def mordellChartV4 (x y : ℝ) : ℝ × ℝ := (36/(x+y),9*(x-y)/(x+y))

-- M15v4|eq|1297|291|eq:grav-mordell-mapX|-|eq1297|First coordinate on the actual affine Fermat chart with nonzero denominator.
theorem eq1297 (x y : ℝ) (h : x^3+y^3=432) :
    x+y≠0 ∧ (mordellChartV4 x y).1=36/(x+y) := by
  refine ⟨?_,rfl⟩
  intro hz
  have hy : y= -x := by linarith
  rw [hy] at h
  nlinarith only [h]

-- M15v4|eq|1298|291|eq:grav-mordell-mapY|-|eq1298|Second coordinate including exact inverse recovery on the nonzero affine chart.
theorem eq1298 (x y : ℝ) (h : x^3+y^3=432) :
    (mordellChartV4 x y).2=9*(x-y)/(x+y) ∧
    2*(9+(mordellChartV4 x y).2)/(mordellChartV4 x y).1=x ∧
    2*(9-(mordellChartV4 x y).2)/(mordellChartV4 x y).1=y := by
  have hn := (eq1297 x y h).1
  unfold mordellChartV4
  refine ⟨rfl,?_,?_⟩ <;> dsimp <;> field_simp [hn] <;> ring

/-- Both coordinates obey the already-reviewed equation (1299). -/
theorem mordellChartV4_curve (x y : ℝ) (h : x^3+y^3=432) :
    (mordellChartV4 x y).2^2=(mordellChartV4 x y).1^3-27 := eq1299 x y h

def gravIsogenyV4 (u v : ℝ) : ℝ × ℝ := ((u^3+4)/u^2,v*(u^3-8)/u^3)

theorem gravIsogenyV4_curve (u v : ℝ) (hu : u≠0) (hv : v^2=u^3+1) :
    (gravIsogenyV4 u v).2^2=(gravIsogenyV4 u v).1^3-27 := by
  unfold gravIsogenyV4
  dsimp
  simp only [div_pow,mul_pow,hv]
  field_simp [hu] <;> ring

-- M15v4|eq|1307|294|eq:grav-isogenyX|-|eq1307|First coordinate of the specified rational map and actual preservation of the target cubic.
theorem eq1307 (u v : ℝ) (hu : u≠0) (hv : v^2=u^3+1) :
    (gravIsogenyV4 u v).1=(u^3+4)/u^2 ∧
    (gravIsogenyV4 u v).2^2=(gravIsogenyV4 u v).1^3-27 := ⟨rfl,gravIsogenyV4_curve u v hu hv⟩

-- M15v4|eq|1308|294|eq:grav-isogenyY|-|eq1308|Second coordinate with the same curve identity, on the nonzero affine chart only.
theorem eq1308 (u v : ℝ) (hu : u≠0) (hv : v^2=u^3+1) :
    (gravIsogenyV4 u v).2=v*(u^3-8)/u^3 ∧
    (gravIsogenyV4 u v).2^2=(gravIsogenyV4 u v).1^3-27 := ⟨rfl,gravIsogenyV4_curve u v hu hv⟩

end Manuscript15.ReviewV4
end

#print axioms Manuscript15.ReviewV4.eq_positive_root_bound
#print axioms Manuscript15.ReviewV4.eq_root_coeff
#print axioms Manuscript15.ReviewV4.eq_square_factor
#print axioms Manuscript15.ReviewV4.eq_smooth_den_lower
#print axioms Manuscript15.ReviewV4.eq_smooth_majorant
#print axioms Manuscript15.ReviewV4.eq_weight_meas
#print axioms Manuscript15.ReviewV4.eq_weight_integrable
#print axioms Manuscript15.ReviewV4.eq_square_image
#print axioms Manuscript15.ReviewV4.eq_square_inj
#print axioms Manuscript15.ReviewV4.eq_period_square
#print axioms Manuscript15.ReviewV4.eq_smooth_period_limit
#print axioms Manuscript15.ReviewV4.eq_exterior_period_limit
#print axioms Manuscript15.ReviewV4.eq1297
#print axioms Manuscript15.ReviewV4.eq1298
#print axioms Manuscript15.ReviewV4.mordellChartV4_curve
#print axioms Manuscript15.ReviewV4.gravIsogenyV4_curve
#print axioms Manuscript15.ReviewV4.eq1307
#print axioms Manuscript15.ReviewV4.eq1308

namespace Manuscript15.ReviewV4

-- independent-proof potential-minima
set_option maxHeartbeats 800000 in
-- M15v4|eq|1415|311|eq:grav-antipodal-potential|-|eq1415|In unit four-vector coordinates the potential is even and its only minimizers are the two poles.
theorem eq1415 (a b c d u v w r k : ℝ) (hk : 0 < k)
    (hp : a^2+b^2+c^2+d^2=1) (hq : u^2+v^2+w^2+r^2=1) :
    let s := a*u+b*v+c*w+d*r;
    -k ≤ -k*s^2 ∧ -k*(-s)^2 = -k*s^2 ∧
    (-k*s^2 = -k ↔ (a=u ∧ b=v ∧ c=w ∧ d=r) ∨ (a= -u ∧ b= -v ∧ c= -w ∧ d= -r)) := by
  let s := a*u+b*v+c*w+d*r
  have h₁ : (a-u)^2+(b-v)^2+(c-w)^2+(d-r)^2 = 2-2*s := by unfold s; linarith
  have h₂ : (a+u)^2+(b+v)^2+(c+w)^2+(d+r)^2 = 2+2*s := by unfold s; linarith
  have lo : -1 ≤ s := by linarith [sq_nonneg (a+u),sq_nonneg (b+v),sq_nonneg (c+w),sq_nonneg (d+r)]
  have hi : s ≤ 1 := by linarith [sq_nonneg (a-u),sq_nonneg (b-v),sq_nonneg (c-w),sq_nonneg (d-r)]
  have hs : s^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  refine ⟨by change -k ≤ -k*s^2; nlinarith,by ring,?_⟩
  change -k*s^2 = -k ↔ _
  constructor
  · intro h
    have hx : (s-1)*(s+1)=0 := by
      apply mul_left_cancel₀ hk.ne'
      linarith only [h]
    rcases mul_eq_zero.mp hx with h' | h'
    · left
      have hz : (a-u)^2+(b-v)^2+(c-w)^2+(d-r)^2=0 := by linarith
      simp only [add_eq_zero_iff_of_nonneg (by positivity : 0 ≤ (a-u)^2+(b-v)^2+(c-w)^2) (sq_nonneg (d-r)),
        add_eq_zero_iff_of_nonneg (by positivity : 0 ≤ (a-u)^2+(b-v)^2) (sq_nonneg (c-w)),
        add_eq_zero_iff_of_nonneg (sq_nonneg (a-u)) (sq_nonneg (b-v)),sq_eq_zero_iff,sub_eq_zero] at hz
      exact ⟨hz.1.1.1,hz.1.1.2,hz.1.2,hz.2⟩
    · right
      have hz : (a+u)^2+(b+v)^2+(c+w)^2+(d+r)^2=0 := by linarith
      simp only [add_eq_zero_iff_of_nonneg (by positivity : 0 ≤ (a+u)^2+(b+v)^2+(c+w)^2) (sq_nonneg (d+r)),
        add_eq_zero_iff_of_nonneg (by positivity : 0 ≤ (a+u)^2+(b+v)^2) (sq_nonneg (c+w)),
        add_eq_zero_iff_of_nonneg (sq_nonneg (a+u)) (sq_nonneg (b+v)),sq_eq_zero_iff] at hz
      rcases hz with ⟨⟨⟨h₃,h₄⟩,h₅⟩,h₆⟩
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro (⟨a₁,b₁,c₁,d₁⟩ | ⟨a₁,b₁,c₁,d₁⟩)
    · have h : s=1 := by unfold s; rw [a₁,b₁,c₁,d₁]; nlinarith only [hq]
      rw [h]; ring
    · have h : s= -1 := by unfold s; rw [a₁,b₁,c₁,d₁]; nlinarith only [hq]
      rw [h]; ring

#print axioms Manuscript15.ReviewV4.eq1415
-- end-independent-proof

-- independent-proof harmonic-extension
-- M15v4|eq|1416|311|eq:grav-antipodal-Y2|-|eq1416|Unit sphere restriction and zero Euclidean Laplacian of the homogeneous extension in dimension four.
theorem eq1416 (s r u v w q : ℝ) (hr : r=1) (hq : u^2+v^2+w^2+q^2=1) :
    s^2-r^2/4=s^2-1/4 ∧ (2*u^2-1/2)+(2*v^2-1/2)+(2*w^2-1/2)+(2*q^2-1/2)=0 := by
  constructor
  · rw [hr]; ring
  · linarith

#print axioms Manuscript15.ReviewV4.eq1416
-- end-independent-proof

-- independent-proof zonal-laplacian
-- M15v4|eq|1417|311|eq:grav-antipodal-Y2eig|-|eq1417|Use the zonal S3 Laplacian in the unit inner-product coordinate.
theorem eq1417 (s : ℝ) :
    let Y := fun x : ℝ => x^2-1/4;
    -((1-s^2)*deriv (deriv Y) s-3*s*deriv Y s)=8*Y s := by
  have h : deriv (fun x : ℝ => x^2-1/4) = fun x => 2*x := by
    funext x
    simpa using (((hasDerivAt_id' x).pow 2).sub_const (1/4:ℝ)).deriv
  change -((1-s^2)*deriv (deriv (fun x : ℝ => x^2-1/4)) s-3*s*deriv (fun x : ℝ => x^2-1/4) s)=8*(s^2-1/4)
  rw [h,((hasDerivAt_id' s).const_mul (2:ℝ)).deriv]
  ring

#print axioms Manuscript15.ReviewV4.eq1417
-- end-independent-proof

-- independent-proof tidal-conjugacy
-- M15v4|eq|1418|311|eq:grav-antipodal-tidal|-|eq1418|Curvature naturality implies conjugacy and transport of each real tidal eigenvector.
theorem eq1418 {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E ≃ₗ[ℝ] E)
    (R : E → E → E → E) (h : ∀ x y z, R (A x) (A y) (A z)=A (R x y z)) (u v : E) (ev : ℝ) :
    -R (A v) (A u) (A u)=A (-R v u u) ∧
    (-R v u u=ev • v ↔ -R (A v) (A u) (A u)=ev • A v) := by
  constructor
  · rw [h,map_neg]
  · rw [h,← map_neg,← map_smul]
    exact A.injective.eq_iff.symm

#print axioms Manuscript15.ReviewV4.eq1418
-- end-independent-proof

-- independent-proof null-defocusing
-- M15v4|eq|1420|311|eq:grav-antipodal-nullcurvature|-|eq1420|Contract the warped Ricci decomposition on a nonzero radial null ray at a nondegenerate minimum.
theorem eq1420 (r r₂ N t u B : ℝ) (hr : 0 < r) (h₂ : 0 < r₂) (hn : 0 < N)
    (hk : t ≠ 0 ∨ u ≠ 0) (hnull : -N^2*t^2+u^2=0) :
    B*(-N^2*t^2+u^2)-2/r*(r₂*u^2) = -2*r₂/r*u^2 ∧ -2*r₂/r*u^2 < 0 := by
  have hu : u ≠ 0 := by
    intro e
    have ht : t ≠ 0 := hk.resolve_right (not_not.mpr e)
    have h : 0 < N^2*t^2 := by positivity
    rw [e] at hnull
    nlinarith
  constructor
  · rw [hnull]; ring
  · have hp : 0 < 2*r₂/r*u^2 := by positivity
    rw [show -2*r₂/r*u^2= -(2*r₂/r*u^2) by ring]
    exact neg_neg_of_pos hp

#print axioms Manuscript15.ReviewV4.eq1420
-- end-independent-proof

-- independent-proof scalar-nec
theorem scalarThroatObstructionV4 (r r₂ u κ v : ℝ) (hr : 0 < r) (h₂ : 0 < r₂)
    (hu : u ≠ 0) (hκ : 0 < κ) : -2*r₂/r*u^2 ≠ κ*v^2 := by
  have h : 0 < 2*r₂/r*u^2 := by positivity
  have g : 0 ≤ κ*v^2 := by positivity
  rw [show -2*r₂/r*u^2= -(2*r₂/r*u^2) by ring]
  exact ne_of_lt ((neg_neg_of_pos h).trans_le g)

#print axioms Manuscript15.ReviewV4.scalarThroatObstructionV4
-- end-independent-proof

-- independent-proof odd-source
-- M15v4|eq|1421|312|eq:grav-antipodal-source|-|eq1421|Pairing the signed source against arbitrary test functions gives zero total mass, odd parity and invariance under odd projection.
theorem eq1421 {X : Type*} (J : X → X) (hJ : Function.Involutive J) (p : X) (E : ℝ) (f : X → ℝ) :
    let T := fun g : X → ℝ => E*(g p-g (J p))
    T (fun _ => 1)=0 ∧ T (f ∘ J)= -T f ∧ (T f-T (f ∘ J))/2=T f := by
  simp only [Function.comp_apply,hJ p]
  constructor
  · ring
  · constructor <;> ring

#print axioms Manuscript15.ReviewV4.eq1421
-- end-independent-proof

-- independent-proof odd-resolvent
-- M15v4|eq|1422|312|eq:grav-antipodal-resolvent-bound|-|eq1422|For Hilbert data the coercive quadratic bound on a solution and Cauchy-Schwarz give the inverse norm estimate.
theorem eq1422 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f u : E)
    (h : 45/7*‖u‖^2 ≤ inner ℝ u f) : ‖u‖ ≤ 7/45*‖f‖ := by
  have g := h.trans (real_inner_le_norm u f)
  by_cases hu : ‖u‖=0
  · rw [hu]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu))
  linarith only [g]

#print axioms Manuscript15.ReviewV4.eq1422
-- end-independent-proof

-- independent-proof even-lapse
theorem evenLapseV4 (F : ℝ → ℝ) (h : ∀ x, F (-x)=F x) (hd : Differentiable ℝ F) (t : ℝ) :
    -deriv F (-t) = -(-deriv F t) ∧ (0 < t*deriv F t → t*(-deriv F t) < 0) := by
  have g := (hd (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg
  have e : (F ∘ fun x : ℝ => -x) = F := funext h
  change HasDerivAt (F ∘ fun x : ℝ => -x) (deriv F (-t)*(-1)) t at g
  rw [e] at g
  constructor
  · linarith only [g.deriv]
  · intro ht; linarith

#print axioms Manuscript15.ReviewV4.evenLapseV4
-- end-independent-proof

-- independent-proof radial-force
theorem radialAttractionV4 (k r : ℝ) (hk : 0 < k) (hr : 0 < r) (hu : r < Real.pi/2) :
    -deriv (fun x => -k*Real.cos x^2) r < 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hr (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,hu⟩)
  have hd : HasDerivAt (fun x => -k*Real.cos x^2) (2*k*Real.cos r*Real.sin r) r := by
    convert ((Real.hasDerivAt_cos r).pow 2).const_mul (-k) using 1 <;> ring
  rw [hd.deriv]
  exact neg_neg_of_pos (by positivity)

#print axioms Manuscript15.ReviewV4.radialAttractionV4
-- end-independent-proof

-- independent-proof hamiltonian
-- M15v4|eq|1425|313|eq:grav-regular-hamiltonian|-|eq1425|Collect the spatial, extrinsic and magnetic terms in the scaled normal constraint.
theorem eq1425 (d z p y H U : ℝ) :
    (-4*d*p+12*H*U=6*z*(2*y+6*p)) ↔ (d+9*z)*p+3*z*y=3*H*U := by
  constructor <;> intro h <;> linarith only [h]

#print axioms Manuscript15.ReviewV4.eq1425
-- end-independent-proof

-- independent-proof codazzi-flux
-- M15v4|eq|1426|313|eq:grav-regular-momentum|-|eq1426|Insert flux closure and fixed charge into the mixed constraint.
theorem eq1426 (a m Q K w U y₁ z : ℝ) (ha : 0 < a) (hm : 8 ≤ m)
    (hc : m*w= -Q*y₁) (hk : K*Q^2/a^4=6*z) (hu : 2*U/a=K*Q*w/a^5) :
    U= -3*z/m*y₁ := by
  have hp : 0 < m := by linarith
  have hw : w= -Q*y₁/m := by field_simp; linarith
  rw [hw] at hu
  rw [show z=K*Q^2/a^4/6 by linarith only [hk]]
  apply mul_left_cancel₀ (show (2:ℝ)/a ≠ 0 by positivity)
  rw [show 2/a*U=2*U/a by ring,hu]
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1426
-- end-independent-proof

-- independent-proof flux-psi
-- M15v4|eq|1423|313|eq:grav-regular-psi|-|eq1423|Unique metric amplitude from the pair of regular constraints, including H zero.
theorem eq1423 (d z m Q H F V p : ℝ) (hd : 5 ≤ d) (hz : 0 ≤ z) (hm : 8 ≤ m) (hq : Q ≠ 0) :
    ((d+9*z)*p+3*z*(F/Q)=3*H*(-3*z/m*(V/Q))) ↔
      p= -3*z/(Q*(d+9*z))*(F+3*H/m*V) := by
  have he : 0 < d+9*z := by linarith
  have hp : 0 < m := by linarith
  rw [← eq_sub_iff_add_eq,mul_comm (d+9*z),← eq_div_iff he.ne']
  have e : (3*H*(-3*z/m*(V/Q))-3*z*(F/Q))/(d+9*z) = -3*z/(Q*(d+9*z))*(F+3*H/m*V) := by field_simp <;> ring
  rw [e]

#print axioms Manuscript15.ReviewV4.eq1423
-- end-independent-proof

-- independent-proof flux-lapse
set_option maxHeartbeats 1200000 in
-- M15v4|eq|1424|313|eq:grav-regular-lapse|-|eq1424|Substitute the differentiated quotient and background evolution to obtain U minus psi prime without dividing by H.
theorem eq1424 (m Q H z F V W : ℝ) (hm : 8 ≤ m) (hq : Q ≠ 0) (hz : 0 ≤ z) :
    let d := m-3
    let b := d+9*z
    let Z := -4*H*z
    let P := H^2-1+3*z
    let T := F+3*H/m*V
    let T₁ := V+3*P/m*V+3*H/m*W
    let p₁ := (-3*Z*T-3*z*T₁)/(Q*b)+27*z*T*Z/(Q*b^2);
    -3*z/m*(V/Q)-p₁=H*(-12*d*z*F/(Q*b^2)+27*z*H*(3*z-d)*V/(m*Q*b^2)+9*z*W/(m*Q*b)) := by
  have hp : 0 < m := by linarith
  have hb : 0 < m-3+9*z := by linarith
  dsimp only
  generalize he : m-3+9*z = b at hb ⊢
  field_simp <;> rw [← he] <;> ring

#print axioms Manuscript15.ReviewV4.eq1424
-- end-independent-proof

-- independent-proof turning-point
theorem turningConstraintV4 (m x z Q V : ℝ) (hm : 8 ≤ m) (hz : 0 ≤ z) (hq : Q ≠ 0)
    (hb : 1-x-z=0) : m+3*(-x+2*z)=m-3+9*z ∧
    -3*z/(Q*(m-3+9*z))*(V+3*(-x+2*z)/m*V)= -3*z/m*(V/Q) := by
  have hp : 0 < m := by linarith
  have he : 0 < m-3+9*z := by linarith
  constructor
  · linarith
  · rw [show x=1-z by linarith]
    generalize hden : m-3+9*z = b at he ⊢
    field_simp <;> rw [← hden] <;> ring

#print axioms Manuscript15.ReviewV4.turningConstraintV4
-- end-independent-proof

-- independent-proof lapse-uniqueness
theorem lapseUniqueV4 (A B H : ℝ → ℝ) (ha : Continuous A) (hb : Continuous B)
    (hd : Dense {t | H t ≠ 0}) (h : ∀ t, H t*A t=H t*B t) : A=B := by
  have hc : IsClosed {t | A t=B t} := isClosed_eq ha hb
  have hs : {t | H t ≠ 0} ⊆ {t | A t=B t} := by
    intro t ht
    exact mul_left_cancel₀ (show H t ≠ 0 from ht) (h t)
  funext t
  exact (closure_minimal hs hc) (hd t)

#print axioms Manuscript15.ReviewV4.lapseUniqueV4
-- end-independent-proof

-- independent-proof trace-quotient
-- M15v4|eq|1388|307|eq:grav-antipodal-Zratio|-|eq1388|Cancel the common zeta value in the two trace formulas with t equal to two to the power p minus two.
theorem eq1388 (Z t : ℝ) (hz : 0 < Z) (ht : 1 < t) :
    (Z/t)/((1-1/t)*Z)=1/(t-1) := by
  have hp : 0 < t := by linarith
  have he : 0 < 1-1/t := sub_pos.mpr ((div_lt_one hp).2 ht)
  have hd : 0 < t-1 := by linarith
  apply (div_eq_div_iff (mul_pos he hz).ne' hd.ne').2
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1388
-- end-independent-proof

-- independent-proof imaginary-sixth
-- M15v4|eq|1389|307|eq:grav-antipodal-seven-eighths|-|eq1389|The omitted Euler factor at three equals one plus the sixth power of the imaginary point.
theorem eq1389 (L Z : ℝ) (hz : 0 < Z) (h : L=(1-1/2^3)*Z) :
    ((L/Z:ℝ):ℂ) = 1+(Complex.I/(Real.sqrt 2:ℂ))^6 ∧ 1+(Complex.I/(Real.sqrt 2:ℂ))^6=(7:ℂ)/8 := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hi : (Complex.I/(Real.sqrt 2:ℂ))^6=(-1:ℂ)/8 := by
    rw [show (Complex.I/(Real.sqrt 2:ℂ))^6=((Complex.I/(Real.sqrt 2:ℂ))^2)^3 by ring,div_pow,Complex.I_sq,hs]; norm_num
  have hl : L/Z=7/8 := by rw [h]; field_simp <;> ring
  rw [hl,hi]; norm_num

#print axioms Manuscript15.ReviewV4.eq1389
-- end-independent-proof

-- independent-proof quarter-polygamma
-- M15v4|eq|1393|308|eq:grav-antipodal-poly|-|eq1393|Combine the stated residue decomposition, beta value and principal Euler factor.
theorem eq1393 (Z L β P Q : ℝ) (hp : P= -2*Z) (hq : Q= -64*(L+β))
    (hl : L=(1-1/2^3)*Z) (hb : β=Real.pi^3/32) : Q=28*P-2*Real.pi^3 := by
  rw [hq,hl,hb,hp]; ring

#print axioms Manuscript15.ReviewV4.eq1393
-- end-independent-proof

-- independent-proof poly-reciprocal
-- M15v4|eq|1395|308|eq:grav-antipodal-eight-sevenths-poly|-|eq1395|Normalize the quarter argument identity with a nonzero value at one.
theorem eq1395 (P Q : ℝ) (hp : P ≠ 0) (hq : Q=28*P-2*Real.pi^3) :
    (8:ℝ)/7=32*P/(Q+2*Real.pi^3) := by
  rw [hq,sub_add_cancel]; field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1395
-- end-independent-proof

-- independent-proof half-character
-- M15v4|eq|1397|308|eq:grav-antipodal-half-L|-|eq1397|Use the Euler factor at three halves and the square of the positive radical.
theorem eq1397 (L Z : ℝ) (h : L=(1-1/Real.sqrt 8)*Z) :
    L*(1+1/Real.sqrt 8)=7/8*Z := by
  rw [h]
  have hs : (Real.sqrt 8)^2=8 := Real.sq_sqrt (by norm_num)
  have he : (1-1/Real.sqrt 8)*(1+1/Real.sqrt 8)=7/8 := by
    rw [show (1-1/Real.sqrt 8)*(1+1/Real.sqrt 8)=1-1/(Real.sqrt 8)^2 by ring,hs]; norm_num
  linear_combination Z*he

#print axioms Manuscript15.ReviewV4.eq1397
-- end-independent-proof

-- independent-proof logistic
-- M15v4|eq|1398|308|eq:grav-antipodal-logistic|-|eq1398|Recover the logistic parameter directly from the omitted Euler factor.
theorem eq1398 (L Z : ℝ) (hz : 0 < Z) (h : L=(1-1/Real.sqrt 8)*Z) :
    1+Real.sqrt 8=7/Real.sqrt 8*(Z/L) := by
  have hs : (Real.sqrt 8)^2=8 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 8 := by positivity
  have ht : 1 < Real.sqrt 8 := by nlinarith
  have hl : 0 < L := by rw [h]; exact mul_pos (sub_pos.mpr ((div_lt_one hp).2 ht)) hz
  rw [← mul_div_assoc,eq_div_iff hl.ne',h]
  field_simp <;> nlinarith only [hs,congrArg (fun x : ℝ => x*Z) hs]

#print axioms Manuscript15.ReviewV4.eq1398
-- end-independent-proof

-- independent-proof binomial-projection
-- M15v4|eq|1404|309|eq:grav-antipodal-Gpm-special|-|eq1404|Evaluate the two projected generating functions at one eighth from their closed forms.
theorem eq1404 (s : ℝ) :
    (1/Real.sqrt (1-4*(1/8))+s/Real.sqrt (1+4*(1/8)))/2=Real.sqrt 2/2*(1+s/Real.sqrt 3) := by
  rw [show (1:ℝ)-4*(1/8)=1/2 by norm_num,show (1:ℝ)+4*(1/8)=3/2 by norm_num,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_one]
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1404
-- end-independent-proof

-- independent-proof sixth-ratio
-- M15v4|eq|1405|309|eq:grav-antipodal-G6ratio|-|eq1405|Combine the positive generating value with the Euler factor at three.
theorem eq1405 (G L Z : ℝ) (hg : G=Real.sqrt 2) (hz : 0 < Z) (hl : L=(1-1/2^3)*Z) :
    G^6/(G^6-1)=Z/L ∧ Z/L=8/7 := by
  have h : G^6=8 := by
    rw [show G^6=(G^2)^3 by ring,hg,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hq : Z/L=8/7 := by rw [hl]; norm_num; field_simp <;> ring
  rw [h,hq]; norm_num

#print axioms Manuscript15.ReviewV4.eq1405
-- end-independent-proof

end Manuscript15.ReviewV4
