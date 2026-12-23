import Manuscript15.RiccatiResidualV4
import Manuscript15.EulerianRootDerivatives
import EulerianCert.Turning
import EulerianCert.FourierSeries
import Manuscript15.Sections9To12Geometry20261125
import Manuscript15.GeometryAnalysis20261126
import Manuscript15.MaxwellRadiativeKernel20261127
import Manuscript15.LipschitzDisk20261116
import Manuscript15.CircuitActionReduction
import Manuscript15.FermionicCostReduction
import Manuscript15.OrbitCrease
import Manuscript15.ConvolutionTerminalDerivatives
import Manuscript15.Section27PrimalWasserstein
import Manuscript15.GlobalRabotnovConvexity20261129
import EulerianGrothendieck.ModularImaginaryLength20261129
import Manuscript15.ToroidalPhase
import Manuscript15.EBJacobiCubical
import Manuscript15.EBDilogarithm
import Manuscript15.EBPhaseStrip
import Manuscript15.EWGlobalGeometry
import Manuscript15.EWRadialDifferential
import Manuscript15.EWIntrinsicJets
import Manuscript15.EWInverseLaw
import Manuscript15.EWScalarTensor
import Manuscript15.EWAngularThreshold
import Manuscript15.DirectedTransportRigidity20261116
import Manuscript15.Section27PrimalWassersteinMetric

import Manuscript15.EBInverseReconstruction
import Manuscript15.OrbitScale
import Manuscript15.QuarticChart
import Manuscript15.CanonicalTensorV4
import Manuscript15.FloquetReductionV4
import Manuscript15.PeriodicIntegralV4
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

/- Parametric orbit reduction and cross-section review, M15 v4.
The single-step argument from orbit_moments_v4.cjs now lives in Lean.
Only the two numbered identities are registered for Proposition 15.16. -/
namespace Manuscript15.ReviewV4
open MeasureTheory Manuscript15.PeriodicIntegralV4
set_option maxHeartbeats 1500000

noncomputable def mon (o : Orbit) (a b : ℕ) (s : ℝ) := o.x s ^ a * o.z s ^ b

noncomputable def moment (o : Orbit) (a b : ℕ) : ℝ := ∫ s in (0:ℝ)..o.T, mon o a b s

-- M15v4|eq|1482|326|eq:grav-nonstatic-moment-rec|-|orbit_step|Write the positive exponent as a+1 and use d = -t. The orbit equations and endpoint identities suffice.
theorem orbit_step (o : Orbit) (a b : ℕ) :
    moment o (a+1) b = ((4*(b:ℝ)-2*(a:ℝ))*moment o a b -
      (4*(b:ℝ)-2*(a:ℝ)+2)*moment o a (b+1))/(4*(b:ℝ)-2*(a:ℝ)-1) := by
  let d : ℝ := 4*(b:ℝ)-2*(a:ℝ)
  have hn : d-1 ≠ 0 := by
    intro h
    unfold d at h
    have he : 4*(b:ℝ) = 2*(a:ℝ)+1 := by linarith
    have he' : 4*b = 2*a+1 := by exact_mod_cast he
    omega
  have hc (c : ℝ) (i j : ℕ) : Continuous (fun s => c * mon o i j s) := by
    have hx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
    have hz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
    unfold mon
    fun_prop
  have c1 := hc (d-1) (a+1) b
  have c2 := hc d a b
  have c3 := hc (d+2) a (b+1)
  have c23 : Continuous (fun s => d*mon o a b s - (d+2)*mon o a (b+1) s) := c2.sub c3
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * mon o a b u)
      ((d-1)*mon o (a+1) b s - (d*mon o a b s - (d+2)*mon o a (b+1) s)) s := by
    intro s _
    have hm : HasDerivAt (fun u => mon o a b u) (-d * o.H s * mon o a b s) s := by
      unfold mon d
      convert ((o.dx s).pow a).mul ((o.dz s).pow b) using 1 <;>
        cases a <;> cases b <;> simp [pow_succ] <;> ring
    have hh : HasDerivAt (fun u => o.H u * mon o a b u)
        ((-o.x s+2*o.z s-d*(1-o.x s-o.z s))*mon o a b s) s := by
      rw [← o.energy s]
      convert (o.dH s).mul hm using 1 <;> ring
    convert hh using 1 <;> simp only [mon, pow_succ] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((c1.sub (c2.sub c3)).intervalIntegrable _ _)
  have hp : o.H o.T * mon o a b o.T = o.H 0 * mon o a b 0 := by simp only [mon,o.px,o.pz,o.ph]
  rw [hp, sub_self, intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c23.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact sub_eq_zero.mp hi

/-- Evaluation on the pure moments alone. Every branch decreases the first index. -/
noncomputable def reduceZ (I : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, b => I b
  | a+1, b =>
    let d : ℝ := 4*(b:ℝ)-2*(a:ℝ)
    (d * reduceZ I a b - (d+2) * reduceZ I a (b+1))/(d-1)

theorem reduceZ_local (I J : ℕ → ℝ) (a b : ℕ)
    (h : ∀ k, b ≤ k → k ≤ b+a → I k = J k) :
    reduceZ I a b = reduceZ J a b := by
  induction a generalizing b with
  | zero => exact h b le_rfl le_rfl
  | succ a ih =>
    rw [reduceZ, reduceZ, ih b (fun k l u => h k l (by omega)),
      ih (b+1) (fun k l u => h k (by omega) (by omega))]


/-- A pure moment projection has rational coefficients on any finite grid
containing the interval [b,b+a]. The coefficients are independent of the orbit. -/
theorem reduceZ_coeff (a b : ℕ) (S : Finset ℕ)
    (cover : ∀ k, b ≤ k → k ≤ b+a → k ∈ S) :
    ∃ c : ℕ → ℚ, ∀ I : ℕ → ℝ, reduceZ I a b = ∑ k ∈ S, (c k : ℝ) * I k := by
  induction a generalizing b with
  | zero =>
    refine ⟨fun k => if k = b then 1 else 0, ?_⟩
    intro I
    have hb : b ∈ S := cover b le_rfl le_rfl
    rw [Finset.sum_eq_single_of_mem b hb]
    · simp [reduceZ]
    · intro i _ hi
      simp [hi]
  | succ a ih =>
    obtain ⟨p, hp⟩ := ih b (fun k l u => cover k l (by omega))
    obtain ⟨q, hq⟩ := ih (b+1) (fun k l u => cover k (by omega) (by omega))
    let d : ℚ := 4*(b:ℚ)-2*(a:ℚ)
    refine ⟨fun k => (d * p k - (d+2) * q k) / (d-1), ?_⟩
    intro I
    rw [reduceZ, hp, hq]
    simp only [div_eq_mul_inv, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [d]
    push_cast
    ring

-- M15v4|eq|1475|325|eq:grav-nonstatic-moments|-|eq1475|The zeroth x row agrees with the pure z integral, including the extension to k = 0.
theorem eq1475 (o : Orbit) (k : ℕ) :
    moment o 0 k = ∫ s in (0:ℝ)..o.T, o.z s ^ k := by
  simp only [moment, mon, pow_zero, one_mul]

theorem pureZ (o : Orbit) (a b : ℕ) :
    moment o a b = reduceZ (moment o 0) a b := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    rw [orbit_step, reduceZ, ih b, ih (b+1)]

/-- The full finite weighted projection. Use S = {1,...,j+1} and the two
coefficient columns in (1469) for the manuscript. No index cutoff. -/
theorem weightedPureZ (o : Orbit) (a r : ℕ) (S : Finset ℕ) (A B : ℕ → ℝ) :
    (∫ s in (0:ℝ)..o.T, o.x s ^ a * o.z s ^ r *
        ∑ k ∈ S, (A k * o.x s + B k) * o.z s ^ k) =
    ∑ k ∈ S, (A k * reduceZ (moment o 0) (a+1) (r+k) +
               B k * reduceZ (moment o 0) a (r+k)) := by
  let F := fun (k : ℕ) (s : ℝ) => A k * mon o (a+1) (r+k) s + B k * mon o a (r+k) s
  have hx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have hz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have hc (c : ℝ) (u v : ℕ) : Continuous (fun s => c * mon o u v s) := by
    unfold mon
    fun_prop
  have hf (k : ℕ) : Continuous (F k) :=
    (hc (A k) (a+1) (r+k)).add (hc (B k) a (r+k))
  have he (s : ℝ) : o.x s ^ a * o.z s ^ r *
      (∑ k ∈ S, (A k * o.x s + B k) * o.z s ^ k) = ∑ k ∈ S, F k s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [F, mon, pow_add, pow_one]
    ring
  simp_rw [he]
  clear he
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hs : Continuous (fun s => ∑ i ∈ S, F i s) := by
        clear ih hk
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert i U hi hu =>
          simp_rw [Finset.sum_insert hi]
          exact (hf i).add hu
    rw [intervalIntegral.integral_add ((hf k).intervalIntegrable _ _)
      (hs.intervalIntegrable _ _), ih]
    congr 1
    unfold F
    rw [intervalIntegral.integral_add ((hc (A k) (a+1) (r+k)).intervalIntegrable _ _)
      ((hc (B k) a (r+k)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← pureZ, ← pureZ]
    rfl
end Manuscript15.ReviewV4

namespace Manuscript15.ReviewV4
open Real
set_option maxHeartbeats 1200000

-- M15v4|eq|40|19|eq:cayley|-|chartHalfAngle|The null pole in (39) gives sin τ/(cos τ+1). The open interval makes cos (τ/2) positive.
theorem chartHalfAngle (t : ℝ) (h : -π < t) (k : t < π) :
    sin t / (cos t + 1) = tan (t / 2) := by
  have hp : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hc : cos t + 1 = 2 * cos (t / 2)^2 := by
    linarith [show cos t = 2 * cos (t / 2)^2 - 1 by rw [← cos_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]]
  rw [hs, hc, tan_eq_sin_div_cos]
  field_simp <;> ring

-- M15v4|eq|41|19|eq:cayley-inverse|-|chartInverse|The same pole coordinate determines the lifted angle on the principal chart.
theorem chartInverse (t : ℝ) (h : -π < t) (k : t < π) :
    t = 2 * arctan (sin t / (cos t + 1)) := by
  rw [chartHalfAngle t h k, arctan_tan (by linarith) (by linarith)]
  ring

-- M15v4|eq|42|19|eq:cayley-exponential|-|chartExponential|The complex exponential in the pole coordinate, using (39) and the open chart.
theorem chartExponential (t : ℝ) (h : -π < t) (k : t < π) :
    let q := sin t / (cos t + 1)
    Complex.exp (Complex.I * t) = (1 + Complex.I * q) / (1 - Complex.I * q) := by
  intro q
  have den : 1 - Complex.I * (q : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
  have hp : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hg : 0 < cos t + 1 := by
    have hh := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hh
    nlinarith [sq_pos_of_pos hp]
  rw [eq_div_iff den, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> unfold q <;> field_simp <;> nlinarith [sin_sq_add_cos_sq t]

-- M15v4|eq|43|19|eq:conformal-specials|-|chartAtHalf|Expand Ω from (37) and pγ from (30).
theorem chartAtHalf : 1 / (2 * π) * (2 * arctan (1 / 2)) = 1 / π * arctan (1 / 2) := by ring

-- M15v4|eq|44|19|eq:conformal-eulerian-angle|-|chartAtInvPi|Use the two Eulerian values at π preceding (4) in the slope of (37).
theorem chartAtInvPi : 2 * arctan (1 / π) = 2 * arctan (|-2 / π^2| / (2 / π)) := by
  have hp := Real.pi_pos
  rw [neg_div, abs_neg, abs_of_pos (by positivity : 0 < 2 / π^2)]
  congr 2
  field_simp <;> ring

-- M15v4|result|2.5|19|prop:conformal|-|poleChartProposition|The stated representative fixes q by (39). All identities (40)–(44) follow on the prescribed chart, with angles as in (4),(30),(37).
theorem poleChartProposition (t : ℝ) (h : -π < t) (k : t < π) :
    let q := sin t / (cos t + 1)
    let Ω := fun x : ℝ => 2 * arctan x
    q = tan (t / 2) ∧ t = 2 * arctan q ∧
    Complex.exp (Complex.I * t) = (1 + Complex.I * q) / (1 - Complex.I * q) ∧
    1 / (2 * π) * Ω (1 / 2) = 1 / π * arctan (1 / 2) ∧ Ω (1 / π) = 2 * arctan (|-2 / π^2| / (2 / π)) :=
  ⟨chartHalfAngle t h k, chartInverse t h k, chartExponential t h k, chartAtHalf, chartAtInvPi⟩

-- M15v4|eq|85|27|eq:rigidity-differentiation|-|rigidityXDerivative|Product and chain rules for (58) at any real t where f has derivative df at 2t.
theorem rigidityXDerivative (f : ℝ → ℝ) (a t df : ℝ) (hf : HasDerivAt f df (2*t)) :
    HasDerivAt (fun x => a*x*(1-f (2*x))) (a*(1-f (2*t)-2*t*df)) t := by
  have hc := hf.comp t ((hasDerivAt_id' t).const_mul 2)
  have hd : HasDerivAt (fun x => a*x*(1-f (2*x)))
      (a*1*(1-f (2*t)) + a*t * -(df*(2*1))) t :=
    ((hasDerivAt_id' t).const_mul a).mul (hc.const_sub 1)
  rw [show a*(1-f (2*t)-2*t*df) = a*1*(1-f (2*t)) + a*t * -(df*(2*1)) by ring]
  exact hd

-- M15v4|eq|86|27|eq:rigidity-ode|-|rigidityEquation|Assumption (i), namely the derivative of X equal to Y in (58), with a positive scale.
theorem rigidityEquation (f : ℝ → ℝ) (a t df : ℝ) (ha : 0 < a) (hf : HasDerivAt f df (2*t))
    (hi : HasDerivAt (fun x => a*x*(1-f (2*x))) (a*t^2/2 * f t^2) t) :
    1-f (2*t)-2*t*df = t^2/2 * f t^2 := by
  apply mul_left_cancel₀ ha.ne'
  rw [(rigidityXDerivative f a t df hf).unique hi]
  ring

-- M15v4|eq|90|28|eq:pantograph-antecedent|-|rigidityPantograph|Substitute y(x)=x f(2x) under (86), with the initial value at zero.
theorem rigidityPantograph (f : ℝ → ℝ) (x df : ℝ) (hf : HasDerivAt f df (2*x))
    (he : 1-f (2*x)-2*x*df = x^2/2 * f x^2) :
    let y := fun u : ℝ => u * f (2*u)
    HasDerivAt y (1-2*y (x/2)^2) x ∧ y 0 = 0 := by
  refine ⟨?_, by simp⟩
  have hc := hf.comp x ((hasDerivAt_id' x).const_mul 2)
  have hd : HasDerivAt (fun u => u*f (2*u)) (1*f (2*x)+x*(df*(2*1))) x :=
    (hasDerivAt_id' x).mul hc
  change HasDerivAt (fun u => u*f (2*u)) (1-2*(x/2*f (2*(x/2)))^2) x
  rw [show 2*(x/2) = x by ring, show 1-2*(x/2*f x)^2 = 1*f (2*x)+x*(df*(2*1)) by linarith]
  exact hd

-- M15v4|eq|177|42|eq:hopf-fefferman-between-squares|-|hopfStrictSquares|Strict bounds for every positive degree j in Corollary 6.8.
theorem hopfStrictSquares (j : ℤ) (hj : 1 ≤ j) : j^2 < j*(j+1) ∧ j*(j+1) < (j+1)^2 := by
  constructor <;> nlinarith

-- M15v4|eq|414|93|eq:agnesi-circle-difference|-|agnesiCircleDifference|Substitute the upper ordinate (406). The rational identity extends beyond the comparison interval.
theorem agnesiCircleDifference (x : ℝ) :
    ((1-x^2)/(2*(1+x^2)))^2 - (1/4-x^2) = x^4*(2+x^2)/(1+x^2)^2 := by
  have h : 0 < 1 + x^2 := by positivity
  field_simp <;> ring

-- M15v4|eq|516|116|eq:ks-median-phase|-|maxwellMedianPhase|For ordered lifted phases the minimum over shifts is attained at minus the second phase.
theorem maxwellMedianPhase (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IsLeast (Set.range (fun x : ℝ => |a+x| + |b+x| + |c+x| + |d+x|)) (d+c-b-a) := by
  constructor
  · refine ⟨-b, ?_⟩
    dsimp only
    rw [abs_of_nonpos (by linarith : a + -b ≤ 0), abs_of_nonpos (by linarith : b + -b ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ c + -b), abs_of_nonneg (by linarith : 0 ≤ d + -b)]
    ring
  · rintro _ ⟨x, rfl⟩
    dsimp only
    linarith [neg_le_abs (a+x), neg_le_abs (b+x), le_abs_self (c+x), le_abs_self (d+x)]

-- M15v4|eq|596|133|eq:eb-inverse-a|-|recoverThroatScale|Algebraic inversion of two adjacent invariants under (595), extending to real indices at least one.
theorem recoverThroatScale (l a m i j : ℝ) (hl : 1 ≤ l) (ha : 0 < a)
    (hi : i = a^2 + m^2/(l+1)^2) (hj : j = a^2 + m^2/(l+2)^2) :
    a = √(((l+2)^2*j - (l+1)^2*i)/(2*l+3)) := by
  have h1 : 0 < l+1 := by linarith
  have h2 : 0 < l+2 := by linarith
  have h3 : 0 < 2*l+3 := by linarith
  rw [hi, hj, show ((l+2)^2*(a^2 + m^2/(l+2)^2) - (l+1)^2*(a^2 + m^2/(l+1)^2))/(2*l+3) = a^2 by
    field_simp
    ring, Real.sqrt_sq ha.le]

-- M15v4|eq|597|133|eq:eb-inverse-m|-|recoverThroatMass|Adjacent invariants as in (595), including the zero mass on the specified nonnegative branch.
theorem recoverThroatMass (l a m i j : ℝ) (hl : 1 ≤ l) (hm : 0 ≤ m)
    (hi : i = a^2 + m^2/(l+1)^2) (hj : j = a^2 + m^2/(l+2)^2) :
    m = (l+1)*(l+2)/√(2*l+3) * √(i-j) := by
  have h1 : 0 < l+1 := by linarith
  have h2 : 0 < l+2 := by linarith
  have h3 : 0 < 2*l+3 := by linarith
  have h : i-j = (m * √(2*l+3) / ((l+1)*(l+2)))^2 := by
    rw [hi, hj, div_pow (m * _), mul_pow m, Real.sq_sqrt h3.le]
    field_simp <;> ring
  rw [h, Real.sqrt_sq (by positivity)]
  field_simp <;> ring

-- M15v4|eq|600|134|eq:eb-inverse-i1|-|dipoleInvariant|Insert l=1 into (593) and (594) with the first two dimensional amplitudes.
theorem dipoleInvariant (x y : ℝ) :
    ((2*1+1)^2*(2*1+3)^2/(1*(1+2))) * (y/x) = 75*(y/x) := by norm_num

-- M15v4|eq|601|134|eq:eb-inverse-i2|-|quadrupoleInvariant|Insert l=2 into (593) and (594) with the next two dimensional amplitudes.
theorem quadrupoleInvariant (y z : ℝ) :
    ((2*2+1)^2*(2*2+3)^2/(2*(2+2))) * (z/y) = 1225/8*(z/y) := by norm_num

-- M15v4|eq|602|134|eq:eb-inverse-first-a|-|firstScale|The first two invariants are the l=1 and l=2 values in (595).
theorem firstScale (a m i j : ℝ) (ha : 0 < a) (hi : i = a^2 + m^2/4) (hj : j = a^2 + m^2/9) :
    a = √((9*j - 4*i)/5) := by
  rw [hi, hj, show (9*(a^2+m^2/9) - 4*(a^2+m^2/4))/5 = a^2 by ring, Real.sqrt_sq ha.le]

-- M15v4|eq|603|135|eq:eb-inverse-first-m|-|firstMass|Use (595) on the nonnegative mass branch, without dividing by m.
theorem firstMass (a m i j : ℝ) (hm : 0 ≤ m) (hi : i = a^2 + m^2/4) (hj : j = a^2 + m^2/9) :
    m = 6/√5 * √(i-j) := by
  have h := recoverThroatMass 1 a m i j le_rfl hm (by norm_num; exact hi) (by norm_num; exact hj)
  norm_num at h
  exact h

-- M15v4|eq|604|135|eq:eb-inverse-first-mu|-|firstMassRatio|The recovered ratio m/a uses a positive scale and a nonnegative mass in (595).
theorem firstMassRatio (a m i j : ℝ) (ha : 0 < a) (hm : 0 ≤ m)
    (hi : i = a^2 + m^2/4) (hj : j = a^2 + m^2/9) :
    m/a = 6 * √((i-j)/(9*j-4*i)) := by
  rw [show (i-j)/(9*j-4*i) = (m/(6*a))^2 by
    rw [hi, hj, show 9*(a^2+m^2/9)-4*(a^2+m^2/4)=5*a^2 by ring]
    field_simp
    ring, Real.sqrt_sq (by positivity)]
  field_simp <;> ring

-- M15v4|eq|605|135|eq:eb-inverse-lipschitz-triacontahedron|-|triacontahedronFactor|Substitute the exceptional angle in (22) and compute both normalizations.
theorem triacontahedronFactor :
    6/√5 = 3 * cos ((2 * arctan (1/2))/2) ∧ 3 * cos ((2 * arctan (1/2))/2) = 12*√5/10 := by
  rw [show 2 * arctan (1/2) / 2 = arctan (1/2) by ring, cos_arctan,
    show (1 : ℝ) + (1/2)^2 = 5 / 2^2 by norm_num, sqrt_div (by norm_num), sqrt_sq (by norm_num)]
  have hs : 0 < √5 := by positivity
  constructor <;> field_simp <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

-- M15v4|result|9.19|134|cor:eb-inverse-first-three|-|firstThreeAmplitudes|Corollary conditional on (595) at l=1,2 with (593),(594) expanded. Uses the apex angle (22). This does not prove the threshold law itself.
theorem firstThreeAmplitudes (x y z a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m)
    (hi : ((2*1+1)^2*(2*1+3)^2/(1*(1+2))) * (y/x) = a^2 + m^2/4)
    (hj : ((2*2+1)^2*(2*2+3)^2/(2*(2+2))) * (z/y) = a^2 + m^2/9) :
    let i := ((2*1+1)^2*(2*1+3)^2/(1*(1+2))) * (y/x)
    let j := ((2*2+1)^2*(2*2+3)^2/(2*(2+2))) * (z/y)
    i = 75*(y/x) ∧ j = 1225/8*(z/y) ∧ a = √((9*j - 4*i)/5) ∧
    m = 6/√5 * √(i-j) ∧ m/a = 6 * √((i-j)/(9*j-4*i)) ∧
    6/√5 = 3 * cos ((2 * arctan (1/2))/2) ∧ 3 * cos ((2 * arctan (1/2))/2) = 12*√5/10 :=
  ⟨dipoleInvariant x y, quadrupoleInvariant y z, firstScale a m _ _ ha hi hj, firstMass a m _ _ hm hi hj,
    firstMassRatio a m _ _ ha hm hi hj, triacontahedronFactor⟩

-- M15v4|eq|742|168|eq:ew-v-order|-|orderFromPotential|Use the throat values (741),(738) and the convolution variance n/12. V and D denote the potential and its second derivative at zero.
theorem orderFromPotential (a n V D : ℝ) (hv : V = 1/a^2) (hd : a^4*D = 12*(n/12)-5) :
    n = 5 + D/V^2 := by
  rw [hv, show D / (1/a^2)^2 = a^4*D by field_simp <;> ring]
  linarith

-- M15v4|eq|856|195|eq:ew-jg-equivalence|-|eliminateOrder|Eliminate n between (854) and (855) using the signed radius jet r and right volume jet v.
theorem eliminateOrder (a n r v : ℝ) (hr : n = a^3*r-3) (hv : n = 1+a^2/(16*π)*v) :
    a^3*r - a^2/(16*π)*v = 4 := by linarith

-- M15v4|eq|944|215|eq:ew-massive-ms|-|misnerSharpMass|Use the spherical mass R(1-F R'²)/2 with lapse (941) and arbitrary radial derivative p.
theorem misnerSharpMass (M R p : ℝ) (h : 0 < R) :
    R*(1-(1-2*M/R)*p^2)/2 = M+(1-2*M/R)*(R*(1-p^2)/2) := by
  field_simp <;> ring

-- M15v4|eq|951|216|eq:ew-massive-C6|-|massiveSix|Substitute f₀=1−2η and n=6 into the coefficient (948).
theorem massiveSix (e : ℝ) :
    4*e^2*(6-10)+8*(1-2*e)^2*(6-5)+32*e*(1-2*e)-8*(1+(1-2*e)) = -8*(6*e^2-2*e+1) := by ring

-- M15v4|eq|952|216|eq:ew-massive-C7|-|massiveSeven|Substitute f₀=1−2η and n=7 into the coefficient (948).
theorem massiveSeven (e : ℝ) :
    4*e^2*(7-10)+8*(1-2*e)^2*(7-5)+32*e*(1-2*e)-8*(1+(1-2*e)) = -4*e*(3*e+4) := by ring

-- M15v4|eq|953|216|eq:ew-massive-C8|-|massiveEight|Substitute f₀=1−2η and n=8 into the coefficient (948).
theorem massiveEight (e : ℝ) :
    4*e^2*(8-10)+8*(1-2*e)^2*(8-5)+32*e*(1-2*e)-8*(1+(1-2*e)) = 8*(3*e^2-6*e+1) := by ring

-- M15v4|eq|1028|233|eq:transport-W1-W2-relation|-|transportElimination|Eliminate the area parameter a from (1026) and (1027).
theorem transportElimination (a W₁ W₂ : ℝ) (h : W₁ = 1/2 - 2*a) (k : W₂^2 = 5/6-2*(1-2*a)^2) :
    W₂^2 = 1/3-2*W₁-2*W₁^2 := by rw [h,k]; ring

-- M15v4|eq|1123|249|eq:ridge-aperture-ratio|-|ridgeApertureRatio|Using (1122) with the sinc formula for the Eulerian profile at π/2 and π.
theorem ridgeApertureRatio (R : ℝ) (h : 0 < R) :
    (R*(sin (π/4)/(π/4))) / (R*(sin (π/2)/(π/2))) = √2 := by
  have hp := Real.pi_pos
  rw [sin_pi_div_four, sin_pi_div_two]
  field_simp <;> ring

-- M15v4|eq|1171|258|eq:ridge-tensor-eigs|-|tensorQuadraticRoots|Both and only roots of the nonconstant quadratic in (1170) are listed, including the repeated root at zero shear.
theorem tensorQuadraticRoots (r t : ℝ) :
    t^2 - (2+r^2)*t + 1 = 0 ↔ t = (2+r^2+r*√(r^2+4))/2 ∨ t = (2+r^2-r*√(r^2+4))/2 := by
  have h : t^2 - (2+r^2)*t + 1 =
      (t - (2+r^2+r*√(r^2+4))/2) * (t - (2+r^2-r*√(r^2+4))/2) := by
    have hs := congrArg (fun x : ℝ => r^2*x) (sq_sqrt (by positivity : 0 ≤ r^2+4))
    try dsimp only at hs
    linarith
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

-- M15v4|eq|1198|266|eq:ridge-node-new|-|ridgeNode|Evaluate both analytic branches at s and substitute the stated coordinates U and V.
theorem ridgeNode (h p m : ℝ) :
    (h-p)*(h-m) = (h-(p+m)/2)^2-((p-m)/2)^2 := by ring

-- M15v4|eq|1532|337|eq:overlap-intensity|-|overlapIntensity|Pointwise complex amplitudes from (1531), with the relative phase exponential expressed as its cosine and sine.
theorem overlapIntensity (f g : ℂ) (a : ℝ) :
    Complex.normSq (f + Complex.exp (Complex.I*a) * g) =
    Complex.normSq f + Complex.normSq g + 2 * (Complex.exp (Complex.I*a) * star f * g).re := by
  rw [mul_comm Complex.I (a : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin, -Complex.ofReal_cos]
  have h := congrArg (fun x : ℝ => (g.re^2 + g.im^2)*x) (sin_sq_add_cos_sq a)
  try dsimp only at h
  linarith

-- M15v4|eq|1533|337|eq:overlap-quadrature|-|overlapQuadrature|Additional positive quarter-turn of g in (1531), yielding the negative imaginary cross term.
theorem overlapQuadrature (f g : ℂ) :
    Complex.normSq (f + Complex.I * g) =
    Complex.normSq f + Complex.normSq g - 2 * (star f * g).im := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

-- M15v4|eq|1573|351|eq:ph-dyn-routh|-|routhElimination|The phase charge is fixed by (1570). Subtract q times the phase velocity from (1569) with positive inertia and height.
theorem routhElimination (x u w y J q : ℝ) (hy : 0 < y) (hJ : 0 < J) (hq : q = J*(w-x/(4*y))) :
    ((x^2+u^2)/(2*y^2) + J/2*(w-x/(4*y))^2) - q*w =
    (x^2+u^2)/(2*y^2) - q*x/(4*y) - q^2/(2*J) := by
  rw [hq]
  field_simp <;> ring

-- M15v4|eq|1696|389|eq:m15-action-gap|-|firstWindingGap|Insert w=1 and compare the m and zero terms of the action factor in (1687).
theorem firstWindingGap (m C : ℝ) :
    (2*(1+2*(2*m+1))^2-4+C^2) - (2*(1+2*(2*0+1))^2-4+C^2) = 16*m*(2*m+3) := by ring

-- M15v4|eq|1715|395|eq:ph-F-mixing-square|-|mixingSquare|Square the two-by-two matrix from the proof with the standard first and third Pauli matrices. The identity extends to complex inputs.
theorem mixingSquare (d w : ℂ) :
    !![Complex.I*w/2,d;d,-(Complex.I*w/2)] ^ 2 =
    !![d^2-w^2/4,0;0,d^2-w^2/4] := by
  rw [sq, Matrix.mul_fin_two]
  have h : Complex.I^2 = -1 := Complex.I_sq
  have u : Complex.I*w/2*(Complex.I*w/2)+d*d = d^2-w^2/4 := by
    rw [← sq, div_pow, mul_pow, h]
    ring
  have v : d*d + -(Complex.I*w/2) * -(Complex.I*w/2) = d^2-w^2/4 := by rw [neg_mul_neg, add_comm, u]
  rw [u, v, show Complex.I*w/2*d+d* -(Complex.I*w/2) = 0 by ring,
    show d*(Complex.I*w/2) + -(Complex.I*w/2)*d = 0 by ring]

-- M15v4|eq|1753|407|eq:grav-station-transfer-factor|-|stationTransferProduct|The two free transfers and the jump at positive scale a multiply to (1749). No limit interchange is assumed here.
theorem stationTransferProduct (a H : ℝ) (ha : 0 < a) :
    !![1,a*(H-1);0,1] * !![1,0;2/a,1] * !![1,a*(H-1);0,1] =
    !![2*H-1,2*a*H*(H-1);2/a,2*H-1] := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

-- M15v4|eq|1782|414|eq:grav-elastic-impulse-speed|-|impulseSpeedCriterion|Apply (1779) with a positive scale and frequency in the ideal impulsive model.
theorem impulseSpeedCriterion (a Ω w ε : ℝ) (ha : 0 < a) (hf : 0 < Ω) :
    2*w/(a*Ω) ≤ ε ↔ w ≤ a*Ω*ε/2 := by
  rw [div_le_iff₀ (mul_pos ha hf), le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

-- M15v4|eq|1822|421|eq:penrose-conformal-energy|-|penroseAngle|Use the energy fraction (1817) and the conformal chart (37). The identity extends from the spin interval to all real F.
theorem penroseAngle (F : ℝ) :
    1 - 1/√(1+F^2) = 2 * sin ((2 * arctan F)/4)^2 := by
  have h := cos_two_mul' ((2 * arctan F)/4)
  rw [show 2 * (2 * arctan F / 4) = arctan F by ring, cos_arctan] at h
  linarith [sin_sq_add_cos_sq ((2 * arctan F)/4)]
end Manuscript15.ReviewV4

namespace Manuscript15.ReviewV4
open Real
set_option maxHeartbeats 1200000

-- M15v4|eq|598|134|eq:eb-inverse-symmetric-ratio|-|symmetricMaxwellRatio|Use (558) with common positive prefactor P. F,G,D,E denote the two factorials and two semifactorials, advanced by the factorial recurrences.
theorem symmetricMaxwellRatio (l P F G D E : ℝ) (hl : 0 < l) (hp : 0 < P) (hf : 0 < F) (hg : 0 < G)
    (hd : 0 < D) (he : 0 < E) :
    √((P*((l*F)*((l+2)*G)/(((2*l+1)*D)^2*((2*l+3)*E)^2))^2) /
       (P*(F*G/(D^2*E^2))^2)) = 1/((2*l+1)^2*(2*l+3)^2/(l*(l+2))) := by
  rw [← Real.sqrt_sq (show 0 ≤ 1/((2*l+1)^2*(2*l+3)^2/(l*(l+2))) by positivity)]
  congr 1
  field_simp <;> ring

-- M15v4|eq|595|133|eq:eb-inverse-affine|-|affineMaxwellInvariant|Use the positive transmission law from (557), successive quotient (571), and the symmetric ratio (598). γ is the positive multiplier (593).
theorem affineMaxwellInvariant (l : ℕ) (a m γ c d u v : ℝ) (ha : 0 < a)
    (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (hg : 0 < γ)
    (hs : √(v/u) = 1/γ)
    (hq : d*u/(v*c) = (1+(m/a)^2/((l:ℝ)+1)^2)^2) :
    γ * ((a^(2*(l+1)+1)*√d)/(a^(2*l+1)*√c)) = a^2 + m^2/((l:ℝ)+1)^2 := by
  have hsq := congrArg (fun y : ℝ => y^2) hs
  try dsimp only at hsq
  rw [sq_sqrt (by positivity)] at hsq
  have hh : d/c = (1/γ)^2 * (1+(m/a)^2/((l:ℝ)+1)^2)^2 := by
    rw [← hsq, ← hq]
    field_simp <;> ring
  have hsqrt := congrArg Real.sqrt hh
  rw [sqrt_div hd.le, ← mul_pow, sqrt_sq (by positivity)] at hsqrt
  rw [show 2*(l+1)+1 = 2*l+1+2 by omega, pow_add,
    show a^(2*l+1)*a^2*√d/(a^(2*l+1)*√c) = a^2 * (√d/√c) by field_simp <;> ring,
    hsqrt]
  field_simp <;> ring

-- M15v4|eq|606|135|eq:eb-inverse-a-error|-|throatScaleError|The squared scale reconstruction (596) is linear. x,y are independent absolute-error bounded perturbations of adjacent invariants.
theorem throatScaleError (l x y e f : ℝ) (hl : 1 ≤ l) (hx : |x| ≤ e) (hy : |y| ≤ f) :
    |((l+2)^2*y - (l+1)^2*x)/(2*l+3)| ≤ ((l+1)^2*e+(l+2)^2*f)/(2*l+3) := by
  have h : 0 < 2*l+3 := by linarith
  rw [abs_div, abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (l+2)), abs_of_nonneg (sq_nonneg (l+1)), add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (mul_le_mul_of_nonneg_left hy (sq_nonneg _))

-- M15v4|eq|607|135|eq:eb-inverse-m-error|-|throatMassError|Apply the independent error bounds to the linear reconstruction of the squared mass from (597).
theorem throatMassError (l x y e f : ℝ) (hl : 1 ≤ l) (hx : |x| ≤ e) (hy : |y| ≤ f) :
    |((l+1)^2*(l+2)^2/(2*l+3))*(x-y)| ≤ ((l+1)^2*(l+2)^2/(2*l+3))*(e+f) := by
  have h : 0 < 2*l+3 := by linarith
  have hp : 0 ≤ (l+1)^2*(l+2)^2/(2*l+3) := by positivity
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hy)) hp
end Manuscript15.ReviewV4

namespace Manuscript15.ReviewV4

-- M15v4|eq|1245|278|eq:ridge-error-coefficient-new|-|selectivityBound|At fixed delta, w is the positive scale, s and s0 exact, u and u0 numerical.
theorem selectivityBound (w c s s0 u u0 b e e0 : ℝ) (hw : 0 < w)
    (hr : |s - s0 - c*w| ≤ b) (hd : |u - s| ≤ e) (hz : |u0 - s0| ≤ e0) :
    |c - (u-u0)/w| ≤ (b+e+e0)/w := by
  rw [← mul_div_cancel_right₀ c hw.ne']
  rw [← sub_div, abs_div, abs_of_pos hw]
  apply div_le_div_of_nonneg_right _ hw.le
  rw [abs_le] at hr hd hz ⊢
  constructor <;> linarith

-- M15v4|result|14.22|277|prop:ridge-error-test-new|-|selectivitySign|Error bound and both signs, including the conditional fine pilot under half-unit rounding at six decimals.
theorem selectivitySign (w c s s0 u u0 b e e0 : ℝ) (hw : 0 < w)
    (hr : |s - s0 - c*w| ≤ b) (hd : |u - s| ≤ e) (hz : |u0 - s0| ≤ e0) :
    |c - (u-u0)/w| ≤ (b+e+e0)/w ∧
    (b+e+e0 < |u-u0| → (0 < u-u0 ∧ 0 < c) ∨ (u-u0 < 0 ∧ c < 0)) ∧
    (|u - 0.055376| ≤ 0.0000005 → |u0 - 0.055554| ≤ 0.0000005 →
      b+e+e0 < 0.000177 → c < 0) := by
  refine ⟨selectivityBound w c s s0 u u0 b e e0 hw hr hd hz, ?_, ?_⟩
  · intro h
    have hb := add_nonneg (add_nonneg ((abs_nonneg _).trans hr)
      ((abs_nonneg _).trans hd)) ((abs_nonneg _).trans hz)
    rw [abs_le] at hr hd hz
    rcases lt_abs.mp h with hpos | hneg
    · exact Or.inl ⟨by linarith, pos_of_mul_pos_left (by linarith : 0 < c*w) hw.le⟩
    · exact Or.inr ⟨by linarith, neg_of_mul_neg_left (by linarith : c*w < 0) hw.le⟩
  · intro hu hu0 hbudget
    rw [abs_le] at hr hd hz hu hu0
    exact neg_of_mul_neg_left (by linarith : c*w < 0) hw.le

noncomputable def quarticZ (t : ℝ) : ℝ := Real.sqrt 2 * t / (1 - t^2)
noncomputable def quarticW (t y : ℝ) : ℝ := (1+t^2)*y / (1-t^2)^2

-- M15v4|eq|1794|416|eq:cross-curveTarget|-|quarticTarget|Substitution of the coordinates (1792)-(1793) in the real affine chart.
theorem quarticTarget (t y : ℝ) (ht : t^2 ≠ 1) (hy : y^2 = 1+t^4) :
    quarticW t y ^ 2 = (1+quarticZ t ^ 2)*(1+2*quarticZ t ^ 2) := by
  have h := sub_ne_zero.mpr (Ne.symm ht)
  unfold quarticW quarticZ
  rw [div_pow, mul_pow, hy, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp <;> ring

-- M15v4|eq|1795|416|eq:cross-curveDiff|-|quarticPullback|Real derivative of (1792) divided by (1793), with nonvanishing deduced from the curve.
theorem quarticPullback (t y : ℝ) (ht : t^2 ≠ 1) (hy : y^2 = 1+t^4) :
    deriv quarticZ t / quarticW t y = Real.sqrt 2 / y := by
  have h := sub_ne_zero.mpr (Ne.symm ht)
  have hy0 : y ≠ 0 := by intro hh; rw [hh] at hy; nlinarith [sq_nonneg (t^2)]
  exact QuarticChart.differential (t := t) (y := y) h hy0

-- A point of the target with nonzero z has precisely two distinct real preimages.
private theorem quarticLift (z w t y : ℝ) (hw : w^2 = (1+z^2)*(1+2*z^2)) :
    (t^2 ≠ 1 ∧ y^2 = 1+t^4 ∧ quarticZ t = z ∧ quarticW t y = w) ↔
      z*t^2 + Real.sqrt 2*t - z = 0 ∧ y = w*(1-t^2)^2/(1+t^2) := by
  constructor
  · rintro ⟨ht, _, hz, h⟩
    have hz' := (div_eq_iff (sub_ne_zero.mpr (Ne.symm ht))).mp hz
    have hc : 1+t^2 ≠ 0 := by nlinarith [sq_nonneg t]
    refine ⟨by linarith, ?_⟩
    rw [eq_div_iff hc, mul_comm y]
    exact (div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ht)))).mp h
  rintro ⟨hr, rfl⟩
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht : t^2 ≠ 1 := by
    intro h
    rw [h] at hr
    have hn : t = 0 := (mul_eq_zero.mp (by linarith : Real.sqrt 2*t = 0)).resolve_left hs.ne'
    rw [hn] at h
    norm_num at h
  have hd := sub_ne_zero.mpr (Ne.symm ht)
  have hc : 1+t^2 ≠ 0 := by nlinarith [sq_nonneg t]
  have hz : quarticZ t = z := (div_eq_iff hd).mpr (by linarith)
  have h1 : 1+z^2 = (1+t^4)/(1-t^2)^2 := by
    rw [← hz, quarticZ, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp <;> ring
  have h2 : 1+2*z^2 = (1+t^2)^2/(1-t^2)^2 := by
    rw [← hz, quarticZ, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp <;> ring
  refine ⟨ht, ?_, hz, ?_⟩
  · rw [div_pow, mul_pow, hw, h1, h2]
    field_simp <;> ring
  · unfold quarticW
    field_simp

-- M15v4|result|19.3|416|prop:cross-curve15|-|quarticAffineMap|Affine real map and differential, plus two distinct lifts of each real target with nonzero z. Projective extension and period integrals are outside this statement.
theorem quarticAffineMap :
    (∀ t y : ℝ, t^2 ≠ 1 → y^2 = 1+t^4 →
      quarticW t y ^ 2 = (1+quarticZ t ^ 2)*(1+2*quarticZ t ^ 2) ∧
      deriv quarticZ t / quarticW t y = Real.sqrt 2 / y) ∧
    (∀ z w : ℝ, z ≠ 0 → w^2 = (1+z^2)*(1+2*z^2) →
      ∃ a b : ℝ, a ≠ b ∧ ∀ t y : ℝ,
        (t^2 ≠ 1 ∧ y^2 = 1+t^4 ∧ quarticZ t = z ∧ quarticW t y = w) ↔
        (t = a ∨ t = b) ∧ y = w*(1-t^2)^2/(1+t^2)) := by
  refine ⟨fun t y h hy => ⟨quarticTarget t y h hy, quarticPullback t y h hy⟩, ?_⟩
  intro z w hz hw
  let d := Real.sqrt (2 + 4*z^2)
  have hp : 0 < 2 + 4*z^2 := by nlinarith [sq_nonneg z]
  have hdp : 0 < d := Real.sqrt_pos.mpr hp
  have hd : d^2 = 2 + 4*z^2 := Real.sq_sqrt hp.le
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let a := (-Real.sqrt 2 + d)/(2*z)
  let b := (-Real.sqrt 2 - d)/(2*z)
  have h2 : 2*z ≠ 0 := mul_ne_zero (by norm_num) hz
  refine ⟨a,b, ?_, ?_⟩
  · intro he
    have h := (div_left_inj' h2).mp he
    linarith
  · intro t y
    have hf : z*t^2 + Real.sqrt 2*t - z = z*((t-a)*(t-b)) := by
      unfold a b
      field_simp
      ring_nf
      rw [hs,hd]
      ring
    rw [quarticLift z w t y hw, hf, mul_eq_zero, or_iff_right hz, mul_eq_zero,
        sub_eq_zero, sub_eq_zero]

-- Real values along a one-sided ray force the directional derivative to be real.
private theorem realRay (f : ℂ → ℂ) (A : AnalyticAt ℂ f 0)
    (a : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hr : ∀ t ∈ Set.Ico (0:ℝ) ε, (f (a * (t:ℂ))).im = 0) :
    (deriv f 0 * a).im = 0 := by
  have h : HasDerivAt f (deriv f 0) (a * ((0:ℝ):ℂ)) := by
    simpa using A.differentiableAt.hasDerivAt
  have h' := ((h.comp ((0:ℝ):ℂ) ((hasDerivAt_id' _).const_mul a)).const_mul
    Complex.I).real_of_complex
  have hx : (0:ℝ) ∈ Set.Ico (0:ℝ) ε := ⟨le_rfl, hε⟩
  have hu := uniqueDiffOn_Ico 0 ε 0 hx
  have h0 : ∀ t ∈ Set.Ico (0:ℝ) ε, (0 : ℝ) = (Complex.I * f (a * (t:ℂ))).re :=
    fun t ht => by rw [Complex.I_mul_re, hr t ht, neg_zero]
  have hz := (h'.hasDerivWithinAt.congr (f₁ := fun _ => (0:ℝ)) h0 (h0 0 hx)).derivWithin hu
  rw [(hasDerivWithinAt_const 0 (Set.Ico 0 ε) (0 : ℝ)).derivWithin hu] at hz
  simpa only [Complex.I_mul_re, mul_one, neg_eq_zero] using hz.symm

-- M15v4|result|17.9|391|prop:ph-wick-shape|-|wickTurningPoint|G is centred at the finite station. Nonzero real ray factors allow either orientation. The speed functional vanishes on the zero tangent, and the orbit speed is the stated affine law.
theorem wickTurningPoint (G : Fin 2 → Fin 2 → ℂ → ℂ) (A : ∀ i j, AnalyticAt ℂ (G i j) 0)
    (s r ε : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) (hε : 0 < ε)
    (realAxis : ∀ i j, ∀ t ∈ Set.Ico (0:ℝ) ε, (G i j ((s:ℂ) * (t:ℂ))).im = 0)
    (wickAxis : ∀ i j, ∀ t ∈ Set.Ico (0:ℝ) ε, (G i j ((r:ℂ)*Complex.I * (t:ℂ))).im = 0) :
    (fun i j => deriv (G i j) 0) = 0 ∧
    (fun i j => deriv (fun t : ℝ => G i j t) 0) = 0 ∧
    ∀ (speed : (Fin 2 → Fin 2 → ℂ) → ℝ), speed 0 = 0 →
      ∀ (a v : ℝ) (D : ℕ), 0 < a → 0 < v →
        speed (fun i j => deriv (G i j) 0) ≠ v / a^(D-1) := by
  have hG : (fun i j => deriv (G i j) 0) = 0 := by
    funext i j
    have he := realRay _ (A i j) s ε hε (realAxis i j)
    have hw := realRay _ (A i j) ((r:ℂ)*Complex.I) ε hε (wickAxis i j)
    rw [← mul_assoc, Complex.mul_I_im, Complex.mul_re] at hw
    rw [Complex.mul_im] at he
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, sub_zero] at hw he
    exact Complex.ext ((mul_eq_zero.mp hw).resolve_right hr) ((mul_eq_zero.mp he).resolve_right hs)
  refine ⟨hG, ?_, ?_⟩
  · funext i j
    have hd : HasDerivAt (G i j) (deriv (G i j) 0) ((0:ℝ):ℂ) := by
      simpa using (A i j).differentiableAt.hasDerivAt
    rw [hd.comp_ofReal.deriv]
    exact congrFun (congrFun hG i) j
  intro speed hspeed a v D ha hv
  rw [hG, hspeed]
  exact (div_pos hv (pow_pos ha _)).ne


end Manuscript15.ReviewV4

#print axioms Manuscript15.ReviewV4.orbit_step
#print axioms Manuscript15.ReviewV4.reduceZ_local
#print axioms Manuscript15.ReviewV4.reduceZ_coeff
#print axioms Manuscript15.ReviewV4.eq1475
#print axioms Manuscript15.ReviewV4.pureZ
#print axioms Manuscript15.ReviewV4.weightedPureZ
#print axioms Manuscript15.ReviewV4.chartHalfAngle
#print axioms Manuscript15.ReviewV4.chartInverse
#print axioms Manuscript15.ReviewV4.chartExponential
#print axioms Manuscript15.ReviewV4.chartAtHalf
#print axioms Manuscript15.ReviewV4.chartAtInvPi
#print axioms Manuscript15.ReviewV4.poleChartProposition
#print axioms Manuscript15.ReviewV4.rigidityXDerivative
#print axioms Manuscript15.ReviewV4.rigidityEquation
#print axioms Manuscript15.ReviewV4.rigidityPantograph
#print axioms Manuscript15.ReviewV4.hopfStrictSquares
#print axioms Manuscript15.ReviewV4.agnesiCircleDifference
#print axioms Manuscript15.ReviewV4.maxwellMedianPhase
#print axioms Manuscript15.ReviewV4.recoverThroatScale
#print axioms Manuscript15.ReviewV4.recoverThroatMass
#print axioms Manuscript15.ReviewV4.dipoleInvariant
#print axioms Manuscript15.ReviewV4.quadrupoleInvariant
#print axioms Manuscript15.ReviewV4.firstScale
#print axioms Manuscript15.ReviewV4.firstMass
#print axioms Manuscript15.ReviewV4.firstMassRatio
#print axioms Manuscript15.ReviewV4.triacontahedronFactor
#print axioms Manuscript15.ReviewV4.firstThreeAmplitudes
#print axioms Manuscript15.ReviewV4.orderFromPotential
#print axioms Manuscript15.ReviewV4.eliminateOrder
#print axioms Manuscript15.ReviewV4.misnerSharpMass
#print axioms Manuscript15.ReviewV4.massiveSix
#print axioms Manuscript15.ReviewV4.massiveSeven
#print axioms Manuscript15.ReviewV4.massiveEight
#print axioms Manuscript15.ReviewV4.transportElimination
#print axioms Manuscript15.ReviewV4.ridgeApertureRatio
#print axioms Manuscript15.ReviewV4.tensorQuadraticRoots
#print axioms Manuscript15.ReviewV4.ridgeNode
#print axioms Manuscript15.ReviewV4.overlapIntensity
#print axioms Manuscript15.ReviewV4.overlapQuadrature
#print axioms Manuscript15.ReviewV4.routhElimination
#print axioms Manuscript15.ReviewV4.firstWindingGap
#print axioms Manuscript15.ReviewV4.mixingSquare
#print axioms Manuscript15.ReviewV4.stationTransferProduct
#print axioms Manuscript15.ReviewV4.impulseSpeedCriterion
#print axioms Manuscript15.ReviewV4.penroseAngle
#print axioms Manuscript15.ReviewV4.symmetricMaxwellRatio
#print axioms Manuscript15.ReviewV4.affineMaxwellInvariant
#print axioms Manuscript15.ReviewV4.throatScaleError
#print axioms Manuscript15.ReviewV4.throatMassError
#print axioms Manuscript15.ReviewV4.selectivityBound
#print axioms Manuscript15.ReviewV4.selectivitySign
#print axioms Manuscript15.ReviewV4.quarticTarget
#print axioms Manuscript15.ReviewV4.quarticPullback
#print axioms Manuscript15.ReviewV4.quarticAffineMap
#print axioms Manuscript15.ReviewV4.wickTurningPoint

/- Cross-checks using previously compiled M15 modules. -/
namespace Manuscript15.ReviewV4
open Real Manuscript15.EBInverseReconstruction

private theorem amplitudeFrom586 (l : ℕ) (a w C x r : ℝ)
    (ha : 0 < a) (hw : 0 < w) (hc : 0 < C) (hr : 0 < 1+r)
    (hx : x^2 = C*(a*w)^(4*l+2)*(1+r)) :
    |x| = w^(2*l+1)*(a^(2*l+1)*√C)*√(1+r) := by
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, hx, mul_pow (_*_) (√_), mul_pow (_^_) (_*_), mul_pow (_^_) (√_),
    sq_sqrt hr.le, sq_sqrt hc.le, ← pow_mul, ← pow_mul, show (2*l+1)*2 = 4*l+2 by omega,
    mul_pow a w]
  ring

-- M15v4|eq|609|136|eq:eb-inverse-finite-error|-|finiteTransmissionError|Insert the moduli x,y from (586) into (608), normalizing by (594) with positive threshold amplitudes from (557). No uniformity in l.
theorem finiteTransmissionError (l : ℕ) (a w g C D x y r s e : ℝ)
    (ha : 0 < a) (hw : 0 < w) (hg : 0 < g) (hc : 0 < C) (hd : 0 < D)
    (hr : |r| ≤ e) (hs : |s| ≤ e) (he : e < 1)
    (hx : x^2 = C*(a*w)^(4*l+2)*(1+r)) (hy : y^2 = D*(a*w)^(4*(l+1)+2)*(1+s)) :
    |(g*|y| /(w^2*|x|))/(g*(a^(2*(l+1)+1)*√D)/(a^(2*l+1)*√C))-1| ≤ √((1+e)/(1-e))-1 := by
  have hu : 0 < 1+r := by linarith [neg_le_abs r]
  have hv : 0 < 1+s := by linarith [neg_le_abs s]
  have ratio : (g*|y| /(w^2*|x|))/(g*(a^(2*(l+1)+1)*√D)/(a^(2*l+1)*√C)) =
      √(1+s)/√(1+r) := by
    rw [amplitudeFrom586 l a w C x r ha hw hc hu hx, amplitudeFrom586 (l+1) a w D y s ha hw hd hv hy]
    rw [show 2*(l+1)+1 = 2*l+1+2 by omega, pow_add w]
    field_simp <;> ring
  have h := finite_ratio_error s r e ((abs_nonneg r).trans hr) he hs hr
  rw [sqrt_div hv.le] at h
  rw [ratio]
  exact h

private theorem rootControl (x y B : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |y-x| ≤ B) :
    |√y - √x| ≤ √B ∧ (∀ b : ℝ, 0 < b → b ≤ √x → |√y - √x| ≤ B/b) := by
  have hs : |√y - √x| *(√y + √x) ≤ B := by
    rw [← abs_of_nonneg (show 0 ≤ √y+√x by positivity), ← abs_mul, mul_comm (√y - √x), ← sq_sub_sq,
      sq_sqrt hy, sq_sqrt hx]
    exact h
  have hle : |√y - √x| ≤ √y + √x :=
    abs_sub _ _ |>.trans (by rw [abs_of_nonneg (sqrt_nonneg y), abs_of_nonneg (sqrt_nonneg x)])
  refine ⟨?_, ?_⟩
  · apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_sqrt ((abs_nonneg _).trans h), sq]
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans hs
  · intro b hb hb'
    apply (le_div_iff₀ hb).mpr
    exact (mul_le_mul_of_nonneg_left (hb'.trans (le_add_of_nonneg_left (sqrt_nonneg y))) (abs_nonneg _)).trans hs


-- M15v4|result|9.20|135|cor:eb-inverse-stability|-|stabilityAndRecovery|Simultaneous linear error bounds and explicit extremizers before admissibility. On nonnegative reconstructions the root bounds are uniform above each positive lower threshold b and Hölder down to zero. The last conjunct conditions only on positive normalization and (586).
theorem stabilityAndRecovery (l : ℕ) (hl : 1 ≤ l) (i j u v p q : ℝ)
    (hu : |u| ≤ p) (hv : |v| ≤ q) :
    let L := (l : ℝ)
    let A := scaleSq L i j
    let M := massSq L i j
    let A' := scaleSq L (i+u) (j+v)
    let M' := massSq L (i+u) (j+v)
    let E := ((L+1)^2*p+(L+2)^2*q)/(2*L+3)
    let F := (L+1)^2*(L+2)^2/(2*L+3)*(p+q)
    |A'-A| ≤ E ∧ |M'-M| ≤ F ∧
    |scaleSq L (i-p) (j+q)-A| = E ∧ |massSq L (i+p) (j-q)-M| = F ∧
    (0 ≤ A → 0 ≤ A' → |√A'-√A| ≤ √E ∧ (∀ b : ℝ, 0 < b → b ≤ √A → |√A'-√A| ≤ E/b)) ∧
    (0 ≤ M → 0 ≤ M' → |√M'-√M| ≤ √F ∧ (∀ b : ℝ, 0 < b → b ≤ √M → |√M'-√M| ≤ F/b)) ∧
    (∀ a w g C D x y r s e : ℝ, 0 < a → 0 < w → 0 < g → 0 < C → 0 < D →
      |r| ≤ e → |s| ≤ e → e < 1 →
      x^2 = C*(a*w)^(4*l+2)*(1+r) → y^2 = D*(a*w)^(4*(l+1)+2)*(1+s) →
      |(g*|y| /(w^2*|x|))/(g*(a^(2*(l+1)+1)*√D)/(a^(2*l+1)*√C))-1| ≤ √((1+e)/(1-e))-1) := by
  intro L A M A' M' E F
  have hL : 1 ≤ L := by unfold L; exact_mod_cast hl
  have hp := (abs_nonneg u).trans hu
  have hq := (abs_nonneg v).trans hv
  have hA := scale_error L i j u v p q hL hu hv
  have hM := mass_error L i j u v p q hL hu hv
  exact ⟨hA, hM, scale_error_sharp L i j p q hL hp hq, mass_error_sharp L i j p q hL hp hq,
    fun h k => rootControl A A' E h k hA, fun h k => rootControl M M' F h k hM,
    finiteTransmissionError l⟩

end Manuscript15.ReviewV4

namespace Manuscript15.ReviewV4
open Real Filter Set Topology MeasureTheory EllipticRay OrbitScale

-- M15v4|eq|446|100|eq:ridge-ellis-orbit|-|eq446|The positive complementary parameter c satisfies c² = 1-b². Use the integral orbit with its actual derivative.
theorem eq446 (b c x : ℝ) (hc : 0 < c) (h : c^2 = 1-b^2) :
    orbit b c 0 = 0 ∧ HasDerivAt (orbit b c)
      (b / √((1+x^2)*(1+x^2-b^2))) x := by
  refine ⟨orbit_zero b c, ?_⟩
  rw [show 1+x^2-b^2 = c^2+x^2 by rw [h] <;> ring]
  simpa only [Q, mul_one_div] using orbit_deriv b hc x

private theorem selfComplement : (1 / √2 : ℝ)^2 = 1-(1 / √2 : ℝ)^2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

-- M15v4|eq|447|101|eq:ridge-agnesi|-|eq447|At the self-dual point use (448) for both Agnesi profiles, with the normalized orbit of (446).
theorem eq447 (x : ℝ) :
    HasDerivAt (orbit (1/√2) (1/√2))
      (√((1 / (1+x^2))*(1 / (1+(√2*x)^2)))) x := by
  have hd := (eq446 _ _ x (by positivity) selfComplement).2
  rw [QuarticChart.special] at hd
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [show (1 / (1+x^2))*(1 / (1+2*x^2)) = 1 / ((1+x^2)*(1+2*x^2)) by rw [div_mul_div_comm, one_mul],
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
  exact hd

-- M15v4|eq|1784|415|eq:cross-throatK15|-|eq1784|Normalized physical potentials from (1783). The elliptic modulus is b, the complementary parameter is c.
theorem eq1784 (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2) :
    overlap a (potentials a c) = c*K b :=
  physical_period ha hc h

-- M15v4|eq|1785|415|eq:cross-throatZ15|-|eq1785|The cited binary quartic normalization is explicit in hz. Both constants use (407).
theorem eq1785 (a b c Z : ℝ) (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2)
    (hz : Z = √(5/(2*π))*K b) :
    overlap a (potentials a c) = √((2/5)*π)*c*Z ∧
    overlap a (potentials a c) = √π/cm*c*Z :=
  overlap_normalization ha hc h (physical_product ha hc) hz

-- M15v4|eq|1787|415|eq:cross-amplitudeZ|-|eq1787|A is the limit of the integral orbit. The input hz is the cited binary quartic identity.
theorem eq1787 (b c A Z : ℝ) (hb : 0 < b) (hc : 0 < c) (h : c^2 = 1-b^2)
    (hl : Tendsto (orbit b c) atTop (𝓝 A)) (hz : Z = √(5/(2*π))*K b) :
    Z = √(5/(2*π))*(A/b) ∧ Z = cm/√π*(A/b) :=
  amplitude_normalization hb hc h hl hz

-- M15v4|eq|1788|415|eq:cross-amplitudeT|-|eq1788|Both the orbit and the two-scale overlap are integrals. The positive complementary parameter c equals sqrt(1-b²).
theorem eq1788 (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2) :
    Tendsto (orbit b c) atTop (𝓝 ((b / √(1-b^2))*overlap a (potentials a c))) := by
  rw [← h, Real.sqrt_sq hc.le]
  exact physical_amplitude ha hc h

-- M15v4|eq|1789|415|eq:cross-ridgePotential15|-|eq1789|The fourth root is the iterated positive square root of the product of normalized potentials in (1783).
theorem eq1789 (a b c x : ℝ) (ha : 0 < a) (hc : 0 < c) :
    HasDerivAt (orbit b c) ((b/c)*√(√(potentials a c (a*x)))) x :=
  physical_deriv ha hc b x

-- M15v4|eq|1796|416|eq:cross-curvePeriod15|-|eq1796|Identify the actual self-dual amplitude limit with both integrals. Open endpoints of the finite integral have zero measure.
theorem eq1796 :
    Tendsto (orbit (1/√2) (1/√2)) atTop (𝓝 (∫ x in Ioi (0:ℝ), QuarticChart.dst x)) ∧
    (∫ x in Ioi (0:ℝ), QuarticChart.dst x) =
      √2 * ∫ t in Ioo (0:ℝ) 1, QuarticChart.src t := by
  refine ⟨?_, QuarticChart.period⟩
  have h := orbit_limit (by positivity : (0:ℝ) < 1/√2) selfComplement
  rw [← ray_period (by positivity : (0:ℝ) < 1/√2) selfComplement, ← integral_const_mul] at h
  have he (x : ℝ) : 1/√2 * Q (1/√2) x = QuarticChart.dst x := by
    rw [Q, mul_one_div, show (1/√2:ℝ)^2+x^2 = 1+x^2-(1/√2)^2 by linarith [selfComplement]]
    exact QuarticChart.special x
  simp_rw [he] at h
  exact h

end Manuscript15.ReviewV4

namespace Manuscript15.ReviewV4
/- Bridge the two pre-existing, separately compiled modules into the central register.
Each target states a typed obligation. Only the original proof supplies its evidence.
The potential polynomial with index n+1 is the coefficient of order n in
  P/(1-uD) + u R/(1-uD)^2
where D = 4-9z and P, R are the two pole numerators of (1467).
No estimate of the asymptotic remainder is inferred here. -/
noncomputable def potentialColumn (n : ℕ) (x z : ℝ) : ℝ :=
  (90*x*z+252*z^2-144*z)*(4-9*z)^n +
    (n:ℝ)*972*z^2*(1-x-z)*(4-9*z)^(n-1)

-- M15v4|eq|1432|315|eq:grav-regular-mom|-|review1432|The canonical shift removes the singular contribution on H nonzero and leaves twice the regular kinetic weight times velocity.
theorem review1432 (a m d z H Q F v : ℝ) (ha : 0 < a) (hm : 0 < m) (hd : 0 < d)
    (hz : 0 ≤ z) (hh : H ≠ 0) (hq : Q ≠ 0) :
    let B := d+9*z
    let ψ := -3*z/(Q*B)*(F+3*H/m*v)
    let A := -(m*a^2*B)/(2*d)
    let b := 3*z*m/(d*H)
    v/(m*a^2)+Q*ψ/(H*a^2)-b*F/(2*A)=d*v/(m*a^2*B) ∧
      d*v/(m*a^2*B)=2*(d/(2*m*a^2*B))*v := eq1432 a m d z H Q F v ha hm hd hz hh hq

-- M15v4|eq|1433|315|eq:grav-regular-phase-density|-|review1433|Complete the square and recover the configuration density at the unique stationary momentum.
theorem review1433 (K V F v P : ℝ) (hk : 0 < K) :
    P*v-P^2/(4*K)+V*F^2=K*v^2+V*F^2-(P-2*K*v)^2/(4*K) ∧
    (P*v-P^2/(4*K)+V*F^2=K*v^2+V*F^2 ↔ P=2*K*v) := eq1433 K V F v P hk

-- M15v4|eq|1434|315|eq:grav-regular-gaussian|-|review1434|Evaluate the real Gaussian on a positive time slice with the scale factor retained.
theorem review1434 (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    (∫ r : ℝ, 1 / Real.exp (δ*r^2/(4*K))) = Real.sqrt (4*Real.pi*K/δ) := eq1434 K δ hk hd

-- M15v4|eq|1483|327|eq:grav-pot20-v2|-|review1483|Use the pole coefficient for j = 1 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1483 (x z : ℝ) :
    potentialColumn 0 x z =
      90*x*z^1 - 144*z^1 + 252*z^2 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1483 x z

-- M15v4|eq|1484|327|eq:grav-pot20-v4|-|review1484|Use the pole coefficient for j = 2 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1484 (x z : ℝ) :
    potentialColumn 1 x z =
      360*x*z^1 - 576*z^1 - 1782*x*z^2 + 3276*z^2 - 3240*z^3 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1484 x z

-- M15v4|eq|1485|327|eq:grav-pot20-v6|-|review1485|Use the pole coefficient for j = 3 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1485 (x z : ℝ) :
    potentialColumn 2 x z =
      1440*x*z^1 - 2304*z^1 - 14256*x*z^2 + 22176*z^2 + 24786*x*z^3 - 55080*z^3 + 37908*z^4 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1485 x z

-- M15v4|eq|1486|327|eq:grav-pot20-v8|-|review1486|Use the pole coefficient for j = 4 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1486 (x z : ℝ) :
    potentialColumn 3 x z =
      5760*x*z^1 - 9216*z^1 - 85536*x*z^2 + 124992*z^2 + 297432*x*z^3 - 505440*z^3 - 301806*x*z^4 + 796068*z^4 - 419904*z^5 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1486 x z

-- M15v4|eq|1487|327|eq:grav-pot20-v10|-|review1487|Use the pole coefficient for j = 5 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1487 (x z : ℝ) :
    potentialColumn 4 x z =
      23040*x*z^1 - 36864*z^1 - 456192*x*z^2 + 645120*z^2 + 2379456*x*z^3 - 3628800*z^3 - 4828896*x*z^4 + 9097920*z^4 + 3424842*x*z^5 - 10497600*z^5 + 4487724*z^6 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1487 x z

-- M15v4|eq|1488|327|eq:grav-pot20-v12|-|review1488|Use the pole coefficient for j = 6 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1488 (x z : ℝ) :
    potentialColumn 5 x z =
      92160*x*z^1 - 147456*z^1 - 2280960*x*z^2 + 3161088*z^2 + 15863040*x*z^3 - 22809600*z^3 - 48288960*x*z^4 + 78848640*z^4 + 68496840*x*z^5 - 142767360*z^5 - 37200870*x*z^6 + 130143996*z^6 - 46766808*z^7 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1488 x z

-- M15v4|eq|1489|327|eq:grav-pot20-v14|-|review1489|Use the pole coefficient for j = 7 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1489 (x z : ℝ) :
    potentialColumn 6 x z =
      368640*x*z^1 - 589824*z^1 - 10948608*x*z^2 + 14966784*z^2 + 95178240*x*z^3 - 131880960*z^3 - 386311680*x*z^4 + 582266880*z^4 + 821962080*x*z^5 - 1444469760*z^5 - 892820880*x*z^6 + 2046402144*z^6 + 392203458*x*z^7 - 1543304664*z^7 + 478296900*z^8 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1489 x z

-- M15v4|eq|1490|328|eq:grav-pot20-v16|-|review1490|Use the pole coefficient for j = 8 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1490 (x z : ℝ) :
    potentialColumn 7 x z =
      1474560*x*z^1 - 2359296*z^1 - 51093504*x*z^2 + 69156864*z^2 + 532998144*x*z^3 - 719953920*z^3 - 2704181760*x*z^4 + 3872074752*z^4 + 7671646080*x*z^5 - 12227604480*z^5 - 12499492320*x*z^6 + 23623379136*z^6 + 10981696824*x*z^7 - 27498883104*z^7 - 4046391774*x*z^8 + 17696985300*z^8 - 4821232752*z^9 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1490 x z

-- M15v4|eq|1491|328|eq:grav-pot20-v18|-|review1491|Use the pole coefficient for j = 9 from (1467). The expanded coefficients match (1469) through (1471) at this index.
theorem review1491 (x z : ℝ) :
    potentialColumn 8 x z =
      5898240*x*z^1 - 9437184*z^1 - 233570304*x*z^2 + 313786368*z^2 + 2842656768*x*z^3 - 3768975360*z^3 - 17306763264*x*z^4 + 23911759872*z^4 + 61373168640*x*z^5 - 91801092096*z^5 - 133327918080*x*z^6 + 225176039424*z^6 + 175707149184*x*z^7 - 356176009728*z^7 - 129484536768*x*z^8 + 352026518400*z^8 + 41066571834*x*z^9 - 197670542832*z^9 + 48040140636*z^10 := by
  simpa only [potentialColumn, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero] using eq1491 x z

end Manuscript15.ReviewV4

#print axioms Manuscript15.ReviewV4.finiteTransmissionError
#print axioms Manuscript15.ReviewV4.stabilityAndRecovery
#print axioms Manuscript15.ReviewV4.eq446
#print axioms Manuscript15.ReviewV4.eq447
#print axioms Manuscript15.ReviewV4.eq1784
#print axioms Manuscript15.ReviewV4.eq1785
#print axioms Manuscript15.ReviewV4.eq1787
#print axioms Manuscript15.ReviewV4.eq1788
#print axioms Manuscript15.ReviewV4.eq1789
#print axioms Manuscript15.ReviewV4.eq1796
#print axioms Manuscript15.ReviewV4.review1432
#print axioms Manuscript15.ReviewV4.review1433
#print axioms Manuscript15.ReviewV4.review1434
#print axioms Manuscript15.ReviewV4.review1483
#print axioms Manuscript15.ReviewV4.review1484
#print axioms Manuscript15.ReviewV4.review1485
#print axioms Manuscript15.ReviewV4.review1486
#print axioms Manuscript15.ReviewV4.review1487
#print axioms Manuscript15.ReviewV4.review1488
#print axioms Manuscript15.ReviewV4.review1489
#print axioms Manuscript15.ReviewV4.review1490
#print axioms Manuscript15.ReviewV4.review1491

namespace Manuscript15.ReviewV4
noncomputable section
open Finset
set_option maxHeartbeats 1400000
/- Put j=n+1. The omitted binomial terms on either end are zero. -/
def binRow (n m : ℕ) : ℝ := (-9:ℝ)^m * 4^(n-m) * (n.choose m:ℝ)
def prevRow (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => binRow n m

def aColumn (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => 18*(6*((m:ℝ)+1)-1)*binRow n m

def bColumn (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => 36*(3*((m:ℝ)+1)+1)*(prevRow n m - binRow n m)

private theorem bin_sum (n : ℕ) (z : ℝ) :
    ∑ m ∈ range (n+1), binRow n m * z^m = (4-9*z)^n := by
  rw [show (4:ℝ)-9*z = (-9)*z+4 by ring, add_pow]
  apply sum_congr rfl
  intro m _
  rw [mul_pow, binRow]
  ring

/-- The weighted binomial identity follows from Pascal's recurrence. -/
private theorem columnWeight (n m : ℕ) :
    n.succ * n.choose m = n.succ.choose m.succ * m.succ := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => decide
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k.succ),
        Nat.choose_eq_zero_of_lt (by omega : (0:ℕ).succ < k.succ.succ), mul_zero, zero_mul]
  | succ n ih =>
    cases m with
    | zero =>
      have h := ih 0
      rw [Nat.choose_succ_succ n.succ 0]
      simp only [Nat.choose_zero_right, Nat.succ_eq_add_one, Nat.zero_add, mul_one] at h ⊢
      omega
    | succ k =>
      rw [Nat.choose_succ_succ n.succ k.succ]
      calc
        _ = n.succ * (n.choose k + n.choose k.succ) + n.succ.choose k.succ := by
          rw [← Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one]
          ring
        _ = _ := by
          rw [mul_add, ih k, ih k.succ]
          simp only [Nat.succ_eq_add_one]
          ring

private theorem bin_weight (n : ℕ) (z : ℝ) :
    ∑ m ∈ range (n+1), (m:ℝ)*(binRow n m * z^m) =
      (n:ℝ)*(-9*z)*(4-9*z)^(n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', Nat.succ_sub_one, ← bin_sum, mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro m _
    have h : (n.succ:ℝ)*(n.choose m:ℝ) =
        (n.succ.choose m.succ:ℝ)*(m.succ:ℝ) := by
      exact_mod_cast columnWeight n m
    rw [binRow, binRow, Nat.succ_sub_succ, pow_succ, pow_succ z]
    calc
      _ = ((n.succ.choose m.succ:ℝ)*(m.succ:ℝ)) *
          ((-9:ℝ)^m * (-9) * 4^(n-m) * (z^m*z)) := by ring
      _ = _ := by rw [← h]; ring

-- M15v4|eq|1469|324|eq:grav-nonstatic-vpoly|-|binomialColumn|Use j=n+1. The k=0 summand vanishes and the finite sum stops at j+1. The coefficient is defined independently from the two rational poles.
theorem binomialColumn (n : ℕ) (x z : ℝ) :
    potentialColumn n x z =
    ∑ k ∈ range (n+3), (aColumn n k * x + bColumn n k) * z^k := by
  let U := fun m : ℕ => ((90+108*(m:ℝ))*x-144-108*(m:ℝ))*binRow n m*z^(m+1)
  let V := fun m : ℕ => (252+108*(m:ℝ))*binRow n m*z^(m+2)
  let W := fun m : ℕ => 36*(3*((m:ℝ)+1)+1)*prevRow n m*z^(m+1)
  have sp (m : ℕ) : (aColumn n (m+1)*x + bColumn n (m+1))*z^(m+1) = U m + W m := by
    rw [aColumn, bColumn]
    unfold U W
    ring
  have hu : U (n+1) = 0 := by
    simp [U, binRow, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  have hw (m : ℕ) : W (m+1) = V m := by
    simp only [W, V, prevRow, Nat.cast_add, Nat.cast_one]
    ring
  rw [sum_range_succ', show (aColumn n 0 * x + bColumn n 0) * z^0 = 0 by simp [aColumn,bColumn], add_zero]
  simp_rw [sp]
  rw [sum_add_distrib, sum_range_succ U, hu, add_zero, sum_range_succ' W,
      show W 0 = 0 by simp [W,prevRow], add_zero]
  simp_rw [hw]
  rw [← sum_add_distrib]
  let P := 90*x*z+252*z^2-144*z
  let Q := 108*z*(x-1+z)
  have hm (m : ℕ) : U m + V m =
      P * (binRow n m*z^m) + Q * ((m:ℝ)*(binRow n m*z^m)) := by
    simp only [U, V, P, Q, pow_add]
    ring
  simp_rw [hm]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, bin_sum, bin_weight]
  unfold potentialColumn P Q
  ring

theorem finitePoleTail (P R D u : ℝ) (h : 1-u*D ≠ 0) (n : ℕ) :
    u*P/(1-u*D) + u^2*R/(1-u*D)^2 =
    (∑ k ∈ range n, u^(k+1)*(P*D^k + (k:ℝ)*R*D^(k-1))) +
    u^(n+1)*(P*D^n/(1-u*D) + R*((n:ℝ)*D^(n-1)/(1-u*D) + u*D^n/(1-u*D)^2)) := by
  induction n with
  | zero => simp; field_simp <;> ring
  | succ n ih =>
    rw [ih, sum_range_succ, Nat.succ_sub_one, pow_succ D, pow_succ u (n+1), Nat.cast_succ]
    rw [add_assoc]
    apply congrArg (_ + ·)
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, add_zero, pow_zero]
      field_simp <;> ring
    | succ n =>
      rw [Nat.succ_sub_one]
      simp only [pow_succ]
      field_simp <;> ring

theorem rationalExpansion (x z u : ℝ) (n : ℕ) (h : 1-u*(4-9*z) ≠ 0) :
    let P := 90*x*z+252*z^2-144*z
    let R := 972*z^2*(1-x-z)
    let D := 4-9*z
    u*P/(1-u*D) + u^2*R/(1-u*D)^2 =
    (∑ j ∈ range n, u^(j+1)*∑ k ∈ range (j+3), (aColumn j k * x + bColumn j k)*z^k) +
    u^(n+1)*(P*D^n/(1-u*D) + R*((n:ℝ)*D^(n-1)/(1-u*D) + u*D^n/(1-u*D)^2)) := by
  intro P R D
  rw [finitePoleTail P R D u h n]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro j _
  rw [← binomialColumn]
  unfold P R D potentialColumn
  ring


/-- Uniform bound on the Taylor remainder in u = 1/N² over the full
physical range 0 ≤ x,z ≤ 1. At order 9 this gives O(1/N^20). -/
theorem uniformPoleExpansion (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z u : ℝ, x ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
      u ∈ Set.Icc (0:ℝ) (1/10) →
      |u*(90*x*z+252*z^2-144*z)/(1-u*(4-9*z)) + u^2*(972*z^2*(1-x-z))/(1-u*(4-9*z))^2 -
        (∑ j ∈ range n, u^(j+1)*potentialColumn j x z)| ≤ C * u^(n+1) := by
  let B := (Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) (1/10))
  have compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have den (z u : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) (1/10)) :
      1-u*(4-9*z) ≠ 0 := by
    apply ne_of_gt
    nlinarith only [hu.2, mul_nonneg hu.1 hz.1]
  let F := fun t : ℝ × ℝ × ℝ =>
    let x := t.1
    let z := t.2.1
    let u := t.2.2
    let P := 90*x*z+252*z^2-144*z
    let R := 972*z^2*(1-x-z)
    let D := 4-9*z
    |P*D^n/(1-u*D) + R*((n:ℝ)*D^(n-1)/(1-u*D) + u*D^n/(1-u*D)^2)|
  have hc : ContinuousOn F B := by
    intro t ht
    have hd := den _ _ ht.2.1 ht.2.2
    apply ContinuousAt.continuousWithinAt
    have hd2 := pow_ne_zero 2 hd
    unfold F
    fun_prop (disch := assumption)
  obtain ⟨c,hc'⟩ := compact.bddAbove_image hc
  refine ⟨|c|+1, by positivity, ?_⟩
  intro x z u hx hz hu
  have hf : F (x,z,u) ≤ |c|+1 :=
    (hc' (Set.mem_image_of_mem F (show (x,z,u) ∈ B from ⟨hx,hz,hu⟩))).trans
      ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
  have he := rationalExpansion x z u n (den z u hz hu)
  simp only [← binomialColumn] at he
  rw [he, add_sub_cancel_left, abs_mul, abs_of_nonneg (pow_nonneg hu.1 _), mul_comm]
  exact mul_le_mul_of_nonneg_right hf (pow_nonneg hu.1 _)

-- M15v4|eq|1468|324|eq:grav-nonstatic-pot20|-|polePhysical|The potential after removing the common kinetic term and N²−15z. At p=9 the error is bounded by C/N^20 uniformly on the physical square. No derivative estimate is used.
theorem polePhysical (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z N : ℝ, x ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
      4 ≤ N →
      |(90*x*z+252*z^2-144*z)/(N^2-4+9*z) + (972*z^2*(1-x-z))/(N^2-4+9*z)^2 -
        (∑ j ∈ range p, potentialColumn j x z / N^(2*(j+1)))| ≤ C / N^(2*(p+1)) := by
  obtain ⟨C,hC,h⟩ := uniformPoleExpansion p
  refine ⟨C,hC,?_⟩
  intro x z N hx hz hN
  have hn : 0 < N := by linarith
  have hu : (1/N^2:ℝ) ∈ Set.Icc (0:ℝ) (1/10) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hd : 0 < N^2-4+9*z := by nlinarith [hz.1]
  have he : 1-1/N^2*(4-9*z) = (N^2-4+9*z)/N^2 := by field_simp <;> ring
  have hr := h x z (1/N^2) hx hz hu
  rw [he, show 1/N^2*(90*x*z+252*z^2-144*z)/((N^2-4+9*z)/N^2) =
      (90*x*z+252*z^2-144*z)/(N^2-4+9*z) by field_simp <;> ring,
    show (1/N^2)^2*(972*z^2*(1-x-z))/((N^2-4+9*z)/N^2)^2 =
      (972*z^2*(1-x-z))/(N^2-4+9*z)^2 by field_simp <;> ring] at hr
  have hp (j : ℕ) : (1/N^2)^(j+1)*potentialColumn j x z = potentialColumn j x z / N^(2*(j+1)) := by
    rw [div_pow, one_pow, pow_mul, mul_comm (1/_), mul_one_div]
  simp_rw [hp] at hr
  rw [div_pow, one_pow, mul_one_div, ← pow_mul] at hr
  exact hr

-- M15v4|eq|1472|325|eq:grav-nonstatic-v2|-|firstPole|First coefficient from the single and double pole expansion.
theorem firstPole (x z : ℝ) :
    potentialColumn 0 x z = 90*x*z+252*z^2-144*z := by
  simp [potentialColumn]

-- M15v4|eq|1473|325|eq:grav-nonstatic-v4|-|secondPole|Second coefficient from the single and double pole expansion.
theorem secondPole (x z : ℝ) :
    potentialColumn 1 x z = -1782*x*z^2+360*x*z-3240*z^3+3276*z^2-576*z := by
  norm_num [potentialColumn]
  ring


-- M15v4|eq|1470|324|eq:grav-nonstatic-a|-|aFormula|For 1 ≤ k ≤ j, including the vanishing coefficient at the extra endpoint j+1.
theorem aFormula (j k : ℕ) (hk : 1 ≤ k) (hb : k ≤ j) :
    aColumn (j-1) k = 18*(6*(k:ℝ)-1)*(-9)^(k-1)*4^(j-k)*((j-1).choose (k-1):ℝ) ∧
    aColumn (j-1) (j+1) = 0 := by
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [aColumn, Nat.cast_succ, Nat.succ_sub_one, binRow, show j-1-m = j-m.succ by omega]
    ring
  · simp [aColumn, binRow, Nat.choose_eq_zero_of_lt (by omega : j-1 < j)]

-- M15v4|eq|1471|325|eq:grav-nonstatic-b|-|bFormula|The indicators implement omission of both out-of-range terms, including j=1.
theorem bFormula (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (hb : k ≤ j+1) :
    bColumn (j-1) k =
    36*(3*(k:ℝ)+1)*(
      (if 2 ≤ k then ((j-1).choose (k-2):ℝ)*4^(j+1-k)*(-9)^(k-2) else 0) -
      (if k ≤ j then ((j-1).choose (k-1):ℝ)*4^(j-k)*(-9)^(k-1) else 0)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hp : prevRow (j-1) m =
      (if 2 ≤ m.succ then ((j-1).choose (m.succ-2):ℝ)*4^(j+1-m.succ)*(-9)^(m.succ-2) else 0) := by
    cases m with
    | zero => simp [prevRow]
    | succ m =>
      rw [prevRow, binRow, if_pos (by omega), show m.succ.succ-2=m by omega,
        show j+1-m.succ.succ=j-1-m by omega]
      ring
  have hc : binRow (j-1) m =
      (if m.succ ≤ j then ((j-1).choose (m.succ-1):ℝ)*4^(j-m.succ)*(-9)^(m.succ-1) else 0) := by
    by_cases h : m.succ ≤ j
    · rw [if_pos h, binRow, Nat.succ_sub_one, show j-m.succ = j-1-m by omega]
      ring
    · simp [h, binRow, Nat.choose_eq_zero_of_lt (by omega : j-1 < m)]
  rw [bColumn, Nat.cast_succ, hp, hc]

open MeasureTheory Manuscript15.PeriodicIntegralV4

/-- Integral of the actual pole coefficient. No numerical bound on a, r or j=n+1. -/
theorem potentialIntegral (o : Orbit) (a r n : ℕ) :
    (∫ s in (0:ℝ)..o.T, o.x s ^ a * o.z s ^ r * potentialColumn n (o.x s) (o.z s)) =
    ∑ k ∈ range (n+3), (aColumn n k * reduceZ (moment o 0) (a+1) (r+k) +
                        bColumn n k * reduceZ (moment o 0) a (r+k)) := by
  simp_rw [binomialColumn]
  exact weightedPureZ o a r _ (aColumn n) (bColumn n)

end
end Manuscript15.ReviewV4

#print axioms Manuscript15.ReviewV4.binomialColumn
#print axioms Manuscript15.ReviewV4.finitePoleTail
#print axioms Manuscript15.ReviewV4.rationalExpansion
#print axioms Manuscript15.ReviewV4.uniformPoleExpansion
#print axioms Manuscript15.ReviewV4.polePhysical
#print axioms Manuscript15.ReviewV4.firstPole
#print axioms Manuscript15.ReviewV4.secondPole
#print axioms Manuscript15.ReviewV4.aFormula
#print axioms Manuscript15.ReviewV4.bFormula
#print axioms Manuscript15.ReviewV4.potentialIntegral

namespace Manuscript15.ReviewV4
open MeasureTheory Manuscript15.LipschitzExtensions Manuscript15.Section27.Primal

-- M15v4|eq|1004|229|eq:directed-transport-pointwise|-|directedCostSplit|Use the orientation y−x in the signed term. The absolute value is invariant under exchange.
theorem directedCostSplit (l x y : ℝ) :
    directed l x y = (l+1)/2 * |y-x| + (l-1)/2 * (y-x) := by
  rw [abs_sub_comm y x]
  exact directed_pointwise l x y

-- M15v4|eq|1003|229|eq:directed-transport-exact|-|directedExact|Both infima use all couplings with the prescribed marginals. Integrability of the identity expresses the finite first moments.
theorem directedExact (l : ℝ) (hl : 0 < l)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    directedW l μ ν = (l+1)/2 * wasserstein1 μ ν +
      (l-1)/2 * ((∫ y, y ∂ν) - ∫ x, x ∂μ) :=
  directedW_eq l hl μ ν hμ hν

-- M15v4|result|12.4|228|prop:directed-transport-rigidity|-|directedRigidity|Definitions (1001) and (1002) use max and the infimum over actual probability couplings. The equal-mean assertion includes both proportionality and symmetry for the same positive cost parameter.
theorem directedRigidity (l : ℝ) (hl : 0 < l)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    directedW l μ ν = (l+1)/2 * wasserstein1 μ ν +
      (l-1)/2 * ((∫ y, y ∂ν) - ∫ x, x ∂μ) ∧
    ((∫ x, x ∂μ) = (∫ y, y ∂ν) →
      directedW l μ ν = (l+1)/2 * wasserstein1 μ ν ∧ directedW l μ ν = directedW l ν μ) := by
  refine ⟨directedExact l hl μ ν hμ hν, ?_⟩
  intro h
  have h₁ := directedW_same_mean l hl μ ν hμ hν h
  have h₂ := directedW_same_mean l hl ν μ hν hμ h.symm
  exact ⟨h₁, h₁.trans ((congrArg (fun x : ℝ => (l+1)/2*x) (wasserstein1_symm μ ν)).trans h₂.symm)⟩

end Manuscript15.ReviewV4
#print axioms Manuscript15.ReviewV4.directedCostSplit
#print axioms Manuscript15.ReviewV4.directedExact
#print axioms Manuscript15.ReviewV4.directedRigidity

namespace Manuscript15.ReviewV4
open MeasureTheory Manuscript15.PeriodicIntegralV4

/-- Every monomial odd in H after eliminating H² integrates to zero.
For a=2b the primitive needs the logarithmic factor. -/
theorem oddMoment (o : Orbit) (a b : ℕ)
    (hx : ∀ s ∈ Set.uIcc (0:ℝ) o.T, 0 < o.x s) :
    (∫ s in (0:ℝ)..o.T, o.H s * mon o a b s) = 0 := by
  let d : ℝ := 2*(a:ℝ)-4*(b:ℝ)
  have hm (s : ℝ) : HasDerivAt (mon o a b) (d * o.H s * mon o a b s) s := by
    unfold mon d
    convert ((o.dx s).pow a).mul ((o.dz s).pow b) using 1 <;>
      cases a <;> cases b <;> simp [pow_succ] <;> ring
  have he : mon o a b o.T = mon o a b 0 := by simp only [mon, o.px, o.pz]
  have cm : Continuous (mon o a b) := continuous_iff_continuousAt.mpr fun s => (hm s).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun s => (o.dH s).continuousAt
  have fact (f : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (hp : f o.T = f 0)
      (hf : ∀ s ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt f (c * (o.H s * mon o a b s)) s) :
      (∫ s in (0:ℝ)..o.T, o.H s * mon o a b s) = 0 := by
    have ci : Continuous (fun s => c * (o.H s * mon o a b s)) := continuous_const.mul (ch.mul cm)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hf (ci.intervalIntegrable _ _)
    rw [hp, sub_self, intervalIntegral.integral_const_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  by_cases hd : d = 0
  · apply fact (fun s => mon o a b s * Real.log (o.x s)) 2 (by norm_num) (by simp only [he, o.px])
    intro s hs
    have hn := (hx s hs).ne'
    have hv : HasDerivAt (fun t => mon o a b t * Real.log (o.x t))
        (d*o.H s*mon o a b s * Real.log (o.x s) + mon o a b s * (2*o.H s*o.x s/o.x s)) s :=
      (hm s).mul ((o.dx s).log hn)
    rw [hd, zero_mul, zero_mul, zero_mul, zero_add, mul_div_cancel_right₀ _ hn] at hv
    rw [show (2:ℝ)*(o.H s * mon o a b s) = mon o a b s * (2*o.H s) by ring]
    exact hv
  · apply fact (mon o a b) d hd he
    intro s _
    rw [← mul_assoc]
    exact hm s


/- Integrals of the actual Riccati polynomials of FloquetCoefficientsV4.
The odd-indexed entries of that module are polynomials in x and z.
The even-indexed entries have one more factor H, after reducing H².
Coefficients below are rational before embedding in the reals. -/
section OrbitIntegrals
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
abbrev OrbitTerms := List (ℚ × ℕ × ℕ)

noncomputable def alongOrbit (o : Orbit) : OrbitTerms → ℝ → ℝ
  | [] => fun _ => 0
  | (c,a,b) :: l => fun s => (c:ℝ) * mon o a b s + alongOrbit o l s

noncomputable def onMoments (o : Orbit) : OrbitTerms → ℝ
  | [] => 0
  | (c,a,b) :: l => (c:ℝ) * moment o a b + onMoments o l

theorem orbitContinuous (o : Orbit) (l : OrbitTerms) : Continuous (alongOrbit o l) := by
  have hx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have hz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  induction l with
  | nil => exact continuous_const
  | cons tr l ih =>
    obtain ⟨c,a,b⟩ := tr
    simp only [alongOrbit, mon]
    fun_prop

theorem integrateOrbit (o : Orbit) (l : OrbitTerms) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o l s) = onMoments o l := by
  induction l with
  | nil => simp [alongOrbit, onMoments]
  | cons tr l ih =>
    obtain ⟨c,a,b⟩ := tr
    have hc : Continuous (fun s => (c:ℝ) * mon o a b s) := by
      have hx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
      have hz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
      unfold mon
      fun_prop
    simp only [alongOrbit, onMoments]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((orbitContinuous o l).intervalIntegrable _ _), intervalIntegral.integral_const_mul, ih] <;> rfl

theorem integrateOrbitH (o : Orbit) (l : OrbitTerms)
    (hx : ∀ s ∈ Set.uIcc (0:ℝ) o.T, 0 < o.x s) :
    (∫ s in (0:ℝ)..o.T, o.H s * alongOrbit o l s) = 0 := by
  have hh : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  induction l with
  | nil => simp [alongOrbit]
  | cons tr l ih =>
    obtain ⟨c,a,b⟩ := tr
    have hc : Continuous (fun s => (c:ℝ) * (o.H s * mon o a b s)) := by
      have hxx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
      have hz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
      unfold mon
      fun_prop
    have ht (s : ℝ) : o.H s * alongOrbit o ((c,a,b)::l) s =
        (c:ℝ) * (o.H s * mon o a b s) + o.H s * alongOrbit o l s := by
      simp only [alongOrbit]
      ring
    have htail : Continuous (fun s => o.H s * alongOrbit o l s) :=
      hh.mul (orbitContinuous o l)
    simp only [ht]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
        (htail.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, oddMoment o a b hx, ih, mul_zero, add_zero]

/-- A single table of rational coefficients works for all orbits.
No expansion for a particular choice of initial data is used. -/
theorem rationalOrbitRow (j : ℕ) (l : OrbitTerms)
    (hs : ∀ u ∈ l, 1 ≤ u.2.2 ∧ u.2.2 + u.2.1 ≤ j) :
    ∃ d : ℕ → ℚ, ∀ o : Orbit,
      onMoments o l = ∑ k ∈ Finset.Icc 1 j, (d k : ℝ) * moment o 0 k := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun o => by simp [onMoments]⟩
  | cons tr l ih =>
    obtain ⟨c,a,b⟩ := tr
    have hhead : 1 ≤ b ∧ b+a ≤ j := hs _ (List.mem_cons_self ..)
    obtain ⟨d,hd⟩ := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    obtain ⟨e,he⟩ := reduceZ_coeff a b (Finset.Icc 1 j) (by
      intro k hk hlo
      exact Finset.mem_Icc.mpr ⟨le_trans hhead.1 hk, le_trans hlo hhead.2⟩)
    refine ⟨fun k => c * e k + d k, ?_⟩
    intro o
    rw [onMoments, hd, pureZ o a b, he, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring

/-- Coefficients of p_1 through p_20, with the common factor H
removed for even indices. Entries are (rational coefficient, x power, z power).
Each entry has been compared to the Riccati identities before projection. -/
def riccatiTerms : ℕ → OrbitTerms
  | 1 => [(-15/2,0,1)]
  | 2 => [(-15,0,1)]
  | 3 => [(-102,0,1), (1143/8,0,2), (135/2,1,1)]
  | 4 => [(-204,0,1), (459,0,2), (135/2,1,1)]
  | 5 => [(-696,0,1), (6417/2,0,2), (-43695/16,0,3), (1107/2,1,1),
      (-8055/4,1,2), (-135/4,2,1)]
  | 6 => [(-1392,0,1), (9774,0,2), (-10800,0,3), (1107/2,1,1),
      (-9045/2,1,2)]
  | 7 => [(-3936,0,1), (40878,0,2), (-92628,0,3), (7293483/128,0,4),
      (6723/2,1,1), (-163611/4,1,2), (915813/16,1,3), (-1107/4,2,1),
      (15525/2,2,2)]
  | 8 => [(-7872,0,1), (121824,0,2), (-358371,0,3), (268299,0,4),
      (6723/2,1,1), (-179199/2,1,2), (181440,1,3), (20925/2,2,2)]
  | 9 => [(-20352,0,1), (431208,0,2), (-1996839,0,3), (49820103/16,0,4),
      (-394180425/256,0,5), (36099/2,1,1), (-2209059/4,1,2), (35462205/16,1,3),
      (-63497115/32,1,4), (-6723/4,2,1), (710775/4,2,2), (-17529615/32,2,3),
      (-22275/2,3,2)]
  | 10 => [(-40704,0,1), (1322784,0,2), (-8284356,0,3), (16304976,0,4),
      (-9734175,0,5), (36099/2,1,1), (-2541699/2,1,2), (7714845,1,3),
      (-18373635/2,1,4), (1078515/4,2,2), (-3079215/2,2,3), (-70875/8,3,2)]
  | 11 => [(-99840,0,1), (4537440,0,2), (-43073136,0,3), (1113130269/8,0,4),
      (-11336128767/64,0,5), (78765846579/1024,0,6), (181251/2,1,1), (-27671931/4,1,2),
      (1084517829/16,1,3), (-5503886091/32,1,4), (30916570293/256,1,5), (-36099/4,2,1),
      (2977317,2,2), (-1019402091/32,2,3), (1607129505/32,2,4), (-338580,3,2),
      (68298795/16,3,3), (123525/32,4,2)]
  | 12 => [(-199680,0,1), (14964480,0,2), (-207084384,0,3), (886748310,0,4),
      (-1408223475,0,5), (732953124,0,6), (181251/2,1,1), (-34732935/2,1,2),
      (554941935/2,1,3), (-978983901,1,4), (879994125,1,5), (5065821,2,2),
      (-214406595/2,2,3), (1003729725/4,2,4), (-1204875/4,3,2), (89517555/8,3,3)]
  | 13 => [(-473088,0,1), (53288064,0,2), (-1141634160,0,3), (7410289536,0,4),
      (-153231624369/8,0,5), (5398517050731/256,0,6), (-16940625659055/2048,0,7), (872451/2,1,1),
      (-367762131/4,1,2), (36336418749/16,1,3), (-425195585739/32,1,4), (6529516881201/256,1,5),
      (-7714676761785/512,1,6), (-181251/4,2,1), (189063585/4,2,2), (-48116986551/32,2,3),
      (59672348379/8,2,4), (-4183453560825/512,2,5), (-14279571/2,3,2), (1487639925/4,3,3),
      (-41137009515/32,3,4), (2260305/16,4,2), (-1669914225/64,4,3)]
  | 14 => [(-946176,0,1), (190895616,0,2), (-6226042752,0,3), (54211024656,0,4),
      (-175307900265,0,5), (231374285136,0,6), (-105708494340,0,7), (872451/2,1,1),
      (-501167115/2,1,2), (10462919040,1,3), (-171854278155/2,1,4), (423420295779/2,1,5),
      (-304875069345/2,1,6), (348979077/4,2,2), (-11250556317/2,2,3), (41791112055,2,4),
      (-60759967860,2,5), (-54077625/8,3,2), (8485272045/8,3,3), (-48561028875/8,3,4),
      (-201696075/4,4,3)]
  | 15 => [(-2187264,0,1), (716004864,0,2), (-36191840256,0,3), (451991098782,0,4),
      (-4238429174829/2,0,5), (142030648654929/32,0,6), (-1081107504261207/256,0,7), (48780080812094643/32768,0,8),
      (4079619/2,1,1), (-5323348971/4,1,2), (1331499438837/16,1,3), (-32601811236507/32,1,4),
      (1034285804132769/256,1,5), (-3125147813342541/512,1,6), (6286681604862369/2048,1,7), (-872451/4,2,1),
      (1510160679/2,2,2), (-2140076726163/32,2,3), (25627995371223/32,2,4), (-1256976241754445/512,2,5),
      (130299527481507/64,2,6), (-131468994,3,2), (353646805707/16,3,3), (-254388054546,3,4),
      (60222310573725/128,3,5), (105114591/32,4,2), (-85854834225/32,4,3), (6806445059925/256,4,4),
      (4761700425/64,5,3)]
  | 16 => [(-4374528,0,1), (2721447936,0,2), (-209741923584,0,3), (3493523805120,0,4),
      (-20408730008940,0,5), (51102081058653,0,6), (-56528775737091,0,7), (22702980748059,0,8),
      (4079619/2,1,1), (-7647146415/2,1,2), (808055017065/2,1,3), (-6914631852135,1,4),
      (35102989397070,1,5), (-64530775831797,1,6), (38201788137240,1,7), (2916466155/2,2,2),
      (-522361999575/2,2,3), (4676449144455,2,4), (-19009846840770,2,5), (78414385004415/4,2,6),
      (-256780125/2,3,2), (260409840705/4,3,3), (-4970945016765/4,3,4), (25573384111905/8,3,5),
      (-42374163825/8,4,3), (417338156925/4,4,4), (1181472075/16,5,3)]
  | 17 => [(-9928704,0,1), (10576668672,0,2), (-1246189600512,0,3), (28763786839824,0,4),
      (-229413331905255,0,5), (6502879966553685/8,0,6), (-11262268496330145/8,0,7), (2391881319843439635/2048,0,8),
      (-24329938743394892325/65536,0,9), (18677763/2,1,1), (-81682786755/4,1,2), (50105605778541/16,1,3),
      (-2414379453854571/32,1,4), (141083464203889137/256,1,5), (-819654111229222341/512,1,6), (4030748816472492273/2048,1,7),
      (-3503344192020310275/4096,1,8), (-4079619/4,2,1), (48690319131/4,2,2), (-90342720372015/32,2,3),
      (1166871708045801/16,2,4), (-241584963898265829/512,2,5), (519899041333830591/512,2,6), (-2748714897128061015/4096,2,7),
      (-4544449515/2,3,2), (1095895052712,3,3), (-1013326124904819/32,3,4), (2698008861728565/16,3,5),
      (-26380023412379805/128,3,6), (507402387/8,4,2), (-10989549331335/64,4,3), (760476278334015/128,4,4),
      (-10686083949294975/512,4,5), (509925129975/64,5,3), (-46227784033125/128,5,4), (-4709212425/128,6,3)]
  | 18 => [(-19857408,0,1), (41449660416,0,2), (-7384200109056,0,3), (226610600444928,0,4),
      (-2249755646812560,0,5), (9527297895379512,0,6), (-19182375913980636,0,7), (18131973983679024,0,8),
      (-6467115142909845,0,9), (18677763/2,1,1), (-120427060851/2,1,2), (15492090061125,1,3),
      (-1041703061314041/2,1,4), (9738361554471837/2,1,5), (-34426059159252717/2,1,6), (24915400334879067,1,7),
      (-12453258149507700,1,8), (96033148263/4,2,2), (-22389107445657/2,2,3), (864424041129783/2,2,4),
      (-3710192059621278,2,5), (9934363143998280,2,6), (-7846788740612895,2,7), (-18003738375/8,3,2),
      (13061229948369/4,3,3), (-626644468069245/4,3,4), (9294580431578295/8,3,5), (-14532647994230175/8,3,6),
      (-2733737698125/8,4,3), (23557595772510,4,4), (-987679798809075/8,4,5), (127092638925/16,5,3),
      (-17216777344725/16,5,4)]
  | 19 => [(-44433408,0,1), (163931185152,0,2), (-44173130821632,0,3), (1844681307496992,0,4),
      (-24180926819383044,0,5), (546252184442970765/4,0,6), (-6145878122960113125/16,0,7), (577668353751837336771/1024,0,8),
      (-6776840463287994807525/16384,0,9), (31313213464921521996969/262144,0,10), (84148227/2,1,1), (-1288971777627/4,1,2),
      (1880288333561637/16,1,3), (-172315547912072763/32,1,4), (17510123416705675713/256,1,5), (-174834328114307684637/512,1,6),
      (1583022626674446194073/2048,1,7), (-3266149733189820451899/4096,1,8), (19944824461958300403573/65536,1,9), (-18677763/4,2,1),
      (196689652866,2,2), (-3644996284110987/32,2,3), (191389243345047837/32,2,4), (-37438472889613698525/512,2,5),
      (78877878385620950559/256,2,6), (-2065732159196107615635/4096,2,7), (1130393433882742570143/4096,2,8), (-37982338236,3,2),
      (780019956845235/16,3,3), (-25188905840584941/8,3,4), (4665357450194249133/128,3,5), (-7555167226013780169/64,3,6),
      (217559699839358567865/2048,3,7), (35833417065/32,4,2), (-8814590974719,4,3), (203497102565141463/256,4,4),
      (-2129091078268424925/256,4,5), (65744026303397704515/4096,4,6), (16614401262165/32,5,3), (-10910315459562795/128,5,4),
      (346426311311241525/512,5,5), (-507623531175/128,6,3), (85735900031625/32,6,4)]
  | 20 => [(-88866816,0,1), (650817110016,0,2), (-263769863159808,0,3), (14643625134223872,0,4),
      (-239074809193134144,0,5), (1614672423831685608,0,6), (-5282518513518314712,0,7), (8842994294419261584,0,8),
      (-7277558231340960354,0,9), (2330554163941520379,0,10), (84148227/2,1,1), (-1921152463191/2,1,2),
      (1170379922256675/2,1,3), (-37431241238469582,1,4), (1218057698707622613/2,1,5), (-3702902588834992488,1,6),
      (19748843396357030631/2,1,7), (-23442759616893632955/2,1,8), (10115890993528632315/2,1,9), (391336450254,2,2),
      (-908185448704995/2,2,3), (71330479644488877/2,2,4), (-579187926597933720,2,5), (6078624117617161665/2,2,6),
      (-5949818738193583170,2,7), (15149783611994040135/4,2,8), (-151368233625/4,3,2), (1166933687128461/8,3,3),
      (-125287422778477935/8,3,4), (2022724330217191755/8,3,5), (-8390287558434954285/8,3,6), (9195583644609605595/8,3,7),
      (-70378775534025/4,4,3), (50658591184196535/16,4,4), (-792052187700431295/16,4,5), (1014938228330113995/8,4,6),
      (4148486018775/8,5,3), (-8156076797259405/32,5,4), (107523877775144625/32,5,5), (171075026595375/32,6,4)]
  | _ => []

/-- Every even coefficient has zero integral. -/
theorem evenRiccatiZero (o : Orbit) (j : ℕ)
    (hx : ∀ s ∈ Set.uIcc (0:ℝ) o.T, 0 < o.x s) :
    (∫ s in (0:ℝ)..o.T, o.H s * alongOrbit o (riccatiTerms (2*j)) s) = 0 :=
  integrateOrbitH o _ hx

-- M15v4|eq|1476|325|eq:grav-nonstatic-cpoly|-|rationalRiccatiTable|Use the polynomials p1 through p19 of FloquetCoefficientsV4. One family of rational coefficients suffices for every orbit, with support in the stated range. Identification with the actual multiplier needs the analytic residual estimate.
theorem rationalRiccatiTable (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 10) :
    ∃ d : ℕ → ℚ, ∀ o : Orbit,
      (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms (2*j-1)) s) =
      ∑ k ∈ Finset.Icc 1 j, (d k : ℝ) * moment o 0 k := by
  have hs : ∀ u ∈ riccatiTerms (2*j-1), 1 ≤ u.2.2 ∧ u.2.2 + u.2.1 ≤ j := by
    interval_cases j <;> norm_num [riccatiTerms, List.forall_mem_cons]
  obtain ⟨d,hd⟩ := rationalOrbitRow j (riccatiTerms (2*j-1)) hs
  exact ⟨d, fun o => (integrateOrbit o _).trans (hd o)⟩

private theorem monR_1_1 (o : Orbit) :
    moment o 1 1 = (4/3) * moment o 0 1 + (-2) * moment o 0 2 := by
  rw [orbit_step o 0 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_1_2 (o : Orbit) :
    moment o 1 2 = (8/7) * moment o 0 2 + (-10/7) * moment o 0 3 := by
  rw [orbit_step o 0 2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_1_3 (o : Orbit) :
    moment o 1 3 = (12/11) * moment o 0 3 + (-14/11) * moment o 0 4 := by
  rw [orbit_step o 0 3]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_1_4 (o : Orbit) :
    moment o 1 4 = (16/15) * moment o 0 4 + (-6/5) * moment o 0 5 := by
  rw [orbit_step o 0 4]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_1_5 (o : Orbit) :
    moment o 1 5 = (20/19) * moment o 0 5 + (-22/19) * moment o 0 6 := by
  rw [orbit_step o 0 5]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_1_6 (o : Orbit) :
    moment o 1 6 = (24/23) * moment o 0 6 + (-26/23) * moment o 0 7 := by
  rw [orbit_step o 0 6]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_1_7 (o : Orbit) :
    moment o 1 7 = (28/27) * moment o 0 7 + (-10/9) * moment o 0 8 := by
  rw [orbit_step o 0 7]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_1_8 (o : Orbit) :
    moment o 1 8 = (32/31) * moment o 0 8 + (-34/31) * moment o 0 9 := by
  rw [orbit_step o 0 8]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_1_9 (o : Orbit) :
    moment o 1 9 = (36/35) * moment o 0 9 + (-38/35) * moment o 0 10 := by
  rw [orbit_step o 0 9]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  ring

private theorem monR_2_1 (o : Orbit) :
    moment o 2 1 = (8/3) * moment o 0 1 + (-60/7) * moment o 0 2 + (40/7) * moment o 0 3 := by
  rw [orbit_step o 1 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_1_1, monR_1_2]
  ring

private theorem monR_2_2 (o : Orbit) :
    moment o 2 2 = (48/35) * moment o 0 2 + (-1332/385) * moment o 0 3 + (112/55) * moment o 0 4 := by
  rw [orbit_step o 1 2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_1_2, monR_1_3]
  ring

private theorem monR_2_3 (o : Orbit) :
    moment o 2 3 = (40/33) * moment o 0 3 + (-156/55) * moment o 0 4 + (8/5) * moment o 0 5 := by
  rw [orbit_step o 1 3]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_1_3, monR_1_4]
  ring

private theorem monR_2_4 (o : Orbit) :
    moment o 2 4 = (224/195) * moment o 0 4 + (-3196/1235) * moment o 0 5 + (352/247) * moment o 0 6 := by
  rw [orbit_step o 1 4]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_1_4, monR_1_5]
  ring

private theorem monR_2_5 (o : Orbit) :
    moment o 2 5 = (360/323) * moment o 0 5 + (-18228/7429) * moment o 0 6 + (520/391) * moment o 0 7 := by
  rw [orbit_step o 1 5]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_1_5, monR_1_6]
  ring

private theorem monR_2_6 (o : Orbit) :
    moment o 2 6 = (176/161) * moment o 0 6 + (-10300/4347) * moment o 0 7 + (80/63) * moment o 0 8 := by
  rw [orbit_step o 1 6]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_1_6, monR_1_7]
  ring

private theorem monR_2_7 (o : Orbit) :
    moment o 2 7 = (728/675) * moment o 0 7 + (-16124/6975) * moment o 0 8 + (952/775) * moment o 0 9 := by
  rw [orbit_step o 1 7]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_1_7, monR_1_8]
  ring

private theorem monR_2_8 (o : Orbit) :
    moment o 2 8 = (960/899) * moment o 0 8 + (-71412/31465) * moment o 0 9 + (1216/1015) * moment o 0 10 := by
  rw [orbit_step o 1 8]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_1_8, monR_1_9]
  ring

private theorem monR_3_1 (o : Orbit) :
    moment o 3 1 = (96/35) * moment o 0 2 + (-2664/385) * moment o 0 3 + (224/55) * moment o 0 4 := by
  rw [orbit_step o 2 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_2_1, monR_2_2]
  ring

private theorem monR_3_2 (o : Orbit) :
    moment o 3 2 = (64/35) * moment o 0 2 + (-8128/1155) * moment o 0 3 + (1384/165) * moment o 0 4 + (-16/5) * moment o 0 5 := by
  rw [orbit_step o 2 2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_2_2, monR_2_3]
  ring

private theorem monR_3_3 (o : Orbit) :
    moment o 3 3 = (320/231) * moment o 0 3 + (-73312/15015) * moment o 0 4 + (6824/1235) * moment o 0 5 + (-3520/1729) * moment o 0 6 := by
  rw [orbit_step o 2 3]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_2_3, monR_2_4]
  ring

private theorem monR_3_4 (o : Orbit) :
    moment o 3 4 = (896/715) * moment o 0 4 + (-979584/230945) * moment o 0 5 + (4969080/1062347) * moment o 0 6 + (-7280/4301) * moment o 0 7 := by
  rw [orbit_step o 2 4]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_2_4, monR_2_5]
  ring

private theorem monR_3_5 (o : Orbit) :
    moment o 3 5 = (384/323) * moment o 0 5 + (-204320/52003) * moment o 0 6 + (104984/24633) * moment o 0 7 + (-32/21) * moment o 0 8 := by
  rw [orbit_step o 2 5]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_2_5, monR_2_6]
  ring

private theorem monR_3_6 (o : Orbit) :
    moment o 3 6 = (3520/3059) * moment o 0 6 + (-2576192/688275) * moment o 0 7 + (1241032/309225) * moment o 0 8 + (-20944/14725) * moment o 0 9 := by
  rw [orbit_step o 2 6]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_2_6, monR_2_7]
  ring

private theorem monR_3_7 (o : Orbit) :
    moment o 3 7 = (5824/5175) * moment o 0 7 + (-5612768/1550775) * moment o 0 8 + (13921704/3618475) * moment o 0 9 + (-31616/23345) * moment o 0 10 := by
  rw [orbit_step o 2 7]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_2_7, monR_2_8]
  ring

private theorem monR_4_1 (o : Orbit) :
    moment o 4 1 = (64/35) * moment o 0 2 + (-1776/385) * moment o 0 3 + (448/165) * moment o 0 4 := by
  rw [orbit_step o 3 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_3_1, monR_3_2]
  ring

private theorem monR_4_2 (o : Orbit) :
    moment o 4 2 = (128/35) * moment o 0 2 + (-7552/385) * moment o 0 3 + (181712/5005) * moment o 0 4 + (-7040/247) * moment o 0 5 + (14080/1729) * moment o 0 6 := by
  rw [orbit_step o 3 2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_3_2, monR_3_3]
  ring

private theorem monR_4_3 (o : Orbit) :
    moment o 4 3 = (128/77) * moment o 0 3 + (-7872/1001) * moment o 0 4 + (619728/46189) * moment o 0 5 + (-73821120/7436429) * moment o 0 6 + (11648/4301) * moment o 0 7 := by
  rw [orbit_step o 3 3]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_3_3, monR_3_4]
  ring

private theorem monR_4_4 (o : Orbit) :
    moment o 4 4 = (1792/1287) * moment o 0 4 + (-872704/138567) * moment o 0 5 + (232816240/22309287) * moment o 0 6 + (-6148096/812889) * moment o 0 7 + (128/63) * moment o 0 8 := by
  rw [orbit_step o 3 4]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_3_4, monR_3_5]
  ring

private theorem monR_4_5 (o : Orbit) :
    moment o 4 5 = (5376/4199) * moment o 0 5 + (-3817920/676039) * moment o 0 6 + (1398867824/152108775) * moment o 0 7 + (-26453312/4019925) * moment o 0 8 + (335104/191425) * moment o 0 9 := by
  rw [orbit_step o 3 5]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_3_5, monR_3_6]
  ring

private theorem monR_4_6 (o : Orbit) :
    moment o 4 6 = (63360/52003) * moment o 0 6 + (-61863296/11700675) * moment o 0 7 + (29829793072/3506302275) * moment o 0 8 + (-7050423168/1168767425) * moment o 0 9 + (126464/79373) * moment o 0 10 := by
  rw [orbit_step o 3 6]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_3_6, monR_3_7]
  ring

private theorem monR_5_1 (o : Orbit) :
    moment o 5 1 = (320/77) * moment o 0 3 + (-37088/3003) * moment o 0 4 + (2816/247) * moment o 0 5 + (-5632/1729) * moment o 0 6 := by
  rw [orbit_step o 4 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_4_1, monR_4_2]
  ring

private theorem monR_5_2 (o : Orbit) :
    moment o 5 2 = (256/77) * moment o 0 3 + (-15744/1001) * moment o 0 4 + (1239456/46189) * moment o 0 5 + (-147642240/7436429) * moment o 0 6 + (23296/4301) * moment o 0 7 := by
  rw [orbit_step o 4 2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_4_2, monR_4_3]
  ring

private theorem monR_5_3 (o : Orbit) :
    moment o 5 3 = (512/231) * moment o 0 3 + (-119552/9009) * moment o 0 4 + (4224320/138567) * moment o 0 5 + (-760916960/22309287) * moment o 0 6 + (15231488/812889) * moment o 0 7 + (-256/63) * moment o 0 8 := by
  rw [orbit_step o 4 3]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_4_3, monR_4_4]
  ring

private theorem monR_5_4 (o : Orbit) :
    moment o 5 4 = (2048/1287) * moment o 0 4 + (-1250816/138567) * moment o 0 5 + (446063360/22309287) * moment o 0 6 + (-21866923552/1003917915) * moment o 0 7 + (28274816/2411955) * moment o 0 8 + (-95744/38285) * moment o 0 9 := by
  rw [orbit_step o 4 4]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_4_4, monR_4_5]
  ring

private theorem monR_5_5 (o : Orbit) :
    moment o 5 5 = (64512/46189) * moment o 0 5 + (-3018240/391391) * moment o 0 6 + (329947456/19684665) * moment o 0 7 + (-164154029024/9116385915) * moment o 0 8 + (45781586688/4775249765) * moment o 0 9 + (-252928/124729) * moment o 0 10 := by
  rw [orbit_step o 4 5]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_4_5, monR_4_6]
  ring

private theorem monR_6_1 (o : Orbit) :
    moment o 6 1 = (128/77) * moment o 0 3 + (-1600/1001) * moment o 0 4 + (-256896/46189) * moment o 0 5 + (63604224/7436429) * moment o 0 6 + (-13312/4301) * moment o 0 7 := by
  rw [orbit_step o 5 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_5_1, monR_5_2]
  ring

private theorem monR_6_2 (o : Orbit) :
    moment o 6 2 = (512/231) * moment o 0 3 + (-10496/1001) * moment o 0 4 + (826304/46189) * moment o 0 5 + (-98428160/7436429) * moment o 0 6 + (46592/12903) * moment o 0 7 := by
  rw [orbit_step o 5 2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_5_2, monR_5_3]
  ring

private theorem monR_6_3 (o : Orbit) :
    moment o 6 3 = (1024/231) * moment o 0 3 + (-98816/3003) * moment o 0 4 + (4483968/46189) * moment o 0 5 + (-1102029120/7436429) * moment o 0 6 + (1985547136/15935205) * moment o 0 7 + (-2106368/38285) * moment o 0 8 + (382976/38285) * moment o 0 9 := by
  rw [orbit_step o 5 3]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_5_3, monR_5_4]
  ring

private theorem monR_6_4 (o : Orbit) :
    moment o 6 4 = (4096/2145) * moment o 0 4 + (-3017728/230945) * moment o 0 5 + (38597120/1062347) * moment o 0 6 + (-843873344/15935205) * moment o 0 7 + (18613795328/434113615) * moment o 0 8 + (-87581002752/4775249765) * moment o 0 9 + (2023424/623645) * moment o 0 10 := by
  rw [orbit_step o 5 4]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_5_4, monR_5_5]
  ring

private theorem monR_7_1 (o : Orbit) :
    moment o 7 1 = (7168/1287) * moment o 0 4 + (-2337664/138567) * moment o 0 5 + (52352512/3187041) * moment o 0 6 + (-66560/12903) * moment o 0 7 := by
  rw [orbit_step o 6 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_6_1, monR_6_2]
  ring

private theorem monR_7_2 (o : Orbit) :
    moment o 7 2 = (2048/429) * moment o 0 4 + (-1132544/46189) * moment o 0 5 + (51724160/1062347) * moment o 0 6 + (-3740929792/79676025) * moment o 0 7 + (4212736/191425) * moment o 0 8 + (-765952/191425) * moment o 0 9 := by
  rw [orbit_step o 6 2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_6_2, monR_6_3]
  ring

private theorem monR_7_3 (o : Orbit) :
    moment o 7 3 = (8192/2145) * moment o 0 4 + (-6035456/230945) * moment o 0 5 + (77194240/1062347) * moment o 0 6 + (-1687746688/15935205) * moment o 0 7 + (37227590656/434113615) * moment o 0 8 + (-175162005504/4775249765) * moment o 0 9 + (4046848/623645) * moment o 0 10 := by
  rw [orbit_step o 6 3]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_6_3, monR_6_4]
  ring

private theorem monR_8_1 (o : Orbit) :
    moment o 8 1 = (2048/1287) * moment o 0 4 + (345856/138567) * moment o 0 5 + (-65259520/3187041) * moment o 0 6 + (782344192/26558675) * moment o 0 7 + (-3063808/191425) * moment o 0 8 + (557056/191425) * moment o 0 9 := by
  rw [orbit_step o 7 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_7_1, monR_7_2]
  ring

private theorem monR_8_2 (o : Orbit) :
    moment o 8 2 = (4096/2145) * moment o 0 4 + (-1404928/230945) * moment o 0 5 + (224000/1062347) * moment o 0 6 + (1615622144/79676025) * moment o 0 7 + (-65420361728/2170568075) * moment o 0 8 + (2930021548032/167133741775) * moment o 0 9 + (-16187392/4365515) * moment o 0 10 := by
  rw [orbit_step o 7 2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_7_2, monR_7_3]
  ring

private theorem monR_9_1 (o : Orbit) :
    moment o 9 1 = (322560/46189) * moment o 0 5 + (-20252160/1062347) * moment o 0 6 + (923705344/79676025) * moment o 0 7 + (18255183872/2170568075) * moment o 0 8 + (-1804908331008/167133741775) * moment o 0 9 + (2490368/873103) * moment o 0 10 := by
  rw [orbit_step o 8 1]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd]
  rw [monR_8_1, monR_8_2]
  ring

-- M15v4|eq|1492|328|eq:grav-floquet20-c1|-|orbitCoeffC1|Integrate the actual rational polynomial p1 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC1 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 1) s) =
      (-15/2) * moment o 0 1 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  push_cast <;> ring

-- M15v4|eq|1493|328|eq:grav-floquet20-c3|-|orbitCoeffC3|Integrate the actual rational polynomial p3 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC3 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 3) s) =
      (-12) * moment o 0 1 + (63/8) * moment o 0 2 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1]
  push_cast <;> ring

-- M15v4|eq|1494|328|eq:grav-floquet20-c5|-|orbitCoeffC5|Integrate the actual rational polynomial p5 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC5 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 5) s) =
      (-48) * moment o 0 1 + (1251/14) * moment o 0 2 + (-5265/112) * moment o 0 3 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1, monR_1_2, monR_2_1]
  push_cast <;> ring

-- M15v4|eq|1495|328|eq:grav-floquet20-c7|-|orbitCoeffC7|Integrate the actual rational polynomial p7 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC7 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 7) s) =
      (-192) * moment o 0 1 + (2988/7) * moment o 0 2 + (-58941/308) * moment o 0 3 + (-86103/1408) * moment o 0 4 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1, monR_1_2, monR_1_3, monR_2_1, monR_2_2]
  push_cast <;> ring

-- M15v4|eq|1496|328|eq:grav-floquet20-c9|-|orbitCoeffC9|Integrate the actual rational polynomial p9 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC9 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 9) s) =
      (-768) * moment o 0 1 + (11790/7) * moment o 0 2 + (-1053/77) * moment o 0 3 + (-260631/176) * moment o 0 4 + (136647/256) * moment o 0 5 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1, monR_1_2, monR_1_3, monR_1_4, monR_2_1, monR_2_2, monR_2_3, monR_3_2]
  push_cast <;> ring

-- M15v4|eq|1497|329|eq:grav-floquet20-c11|-|orbitCoeffC11|Integrate the actual rational polynomial p11 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC11 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 11) s) =
      (-3072) * moment o 0 1 + (190926/35) * moment o 0 2 + (3205656/385) * moment o 0 3 + (-849278277/40040) * moment o 0 4 + (66246417/4940) * moment o 0 5 + (-5496074613/1770496) * moment o 0 6 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1, monR_1_2, monR_1_3, monR_1_4, monR_1_5, monR_2_1, monR_2_2, monR_2_3, monR_2_4, monR_3_2, monR_3_3, monR_4_2]
  push_cast <;> ring

-- M15v4|eq|1498|329|eq:grav-floquet20-c13|-|orbitCoeffC13|Integrate the actual rational polynomial p13 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC13 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 13) s) =
      (-12288) * moment o 0 1 + (418158/35) * moment o 0 2 + (35260488/385) * moment o 0 3 + (-3947314923/20020) * moment o 0 4 + (561180215043/3695120) * moment o 0 5 + (-109048820902821/1903725824) * moment o 0 6 + (103556582325/8808448) * moment o 0 7 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1, monR_1_2, monR_1_3, monR_1_4, monR_1_5, monR_1_6, monR_2_1, monR_2_2, monR_2_3, monR_2_4, monR_2_5, monR_3_2, monR_3_3, monR_3_4, monR_4_2, monR_4_3]
  push_cast <;> ring

-- M15v4|eq|1499|329|eq:grav-floquet20-c15|-|orbitCoeffC15|Integrate the actual rational polynomial p15 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC15 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 15) s) =
      (-49152) * moment o 0 1 + (-373266/35) * moment o 0 2 + (268933284/385) * moment o 0 3 + (-4086735957/2860) * moment o 0 4 + (1126378241091/923780) * moment o 0 5 + (-49289064212871/67990208) * moment o 0 6 + (1145296383417/2202112) * moment o 0 7 + (-7857738477/32768) * moment o 0 8 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1, monR_1_2, monR_1_3, monR_1_4, monR_1_5, monR_1_6, monR_1_7, monR_2_1, monR_2_2, monR_2_3, monR_2_4, monR_2_5, monR_2_6, monR_3_2, monR_3_3, monR_3_4, monR_3_5, monR_4_2, monR_4_3, monR_4_4, monR_5_3]
  push_cast <;> ring

-- M15v4|eq|1500|329|eq:grav-floquet20-c17|-|orbitCoeffC17|Integrate the actual rational polynomial p17 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC17 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 17) s) =
      (-196608) * moment o 0 1 + (-12331026/35) * moment o 0 2 + (156361104/35) * moment o 0 3 + (-174717270459/20020) * moment o 0 4 + (7620781924341/923780) * moment o 0 5 + (-697830746013711/67990208) * moment o 0 6 + (51280125427386/2860165) * moment o 0 7 + (-776304767028447/42219520) * moment o 0 8 + (1478566157293179/193003520) * moment o 0 9 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1, monR_1_2, monR_1_3, monR_1_4, monR_1_5, monR_1_6, monR_1_7, monR_1_8, monR_2_1, monR_2_2, monR_2_3, monR_2_4, monR_2_5, monR_2_6, monR_2_7, monR_3_2, monR_3_3, monR_3_4, monR_3_5, monR_3_6, monR_4_2, monR_4_3, monR_4_4, monR_4_5, monR_5_3, monR_5_4, monR_6_3]
  push_cast <;> ring

-- M15v4|eq|1501|329|eq:grav-floquet20-c19|-|orbitCoeffC19|Integrate the actual rational polynomial p19 on a closed orbit, reducing each mixed moment by (1482). This checks the coefficient of the formal expansion independently of the large-index remainder.
theorem orbitCoeffC19 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 19) s) =
      (-786432) * moment o 0 1 + (-103292946/35) * moment o 0 2 + (9828312444/385) * moment o 0 3 + (-942562038699/20020) * moment o 0 4 + (56356040722851/923780) * moment o 0 5 + (-91806873429270177/475931456) * moment o 0 6 + (20871597271679829/38630800) * moment o 0 7 + (-1923279978334722072201/2222661708800) * moment o 0 8 + (148403828377562311394001/195594230374400) * moment o 0 9 + (-47215471353048375651/163484794880) * moment o 0 10 := by
  rw [integrateOrbit]
  simp only [riccatiTerms, onMoments]
  simp only [monR_1_1, monR_1_2, monR_1_3, monR_1_4, monR_1_5, monR_1_6, monR_1_7, monR_1_8, monR_1_9, monR_2_1, monR_2_2, monR_2_3, monR_2_4, monR_2_5, monR_2_6, monR_2_7, monR_2_8, monR_3_2, monR_3_3, monR_3_4, monR_3_5, monR_3_6, monR_3_7, monR_4_2, monR_4_3, monR_4_4, monR_4_5, monR_4_6, monR_5_3, monR_5_4, monR_5_5, monR_6_3, monR_6_4]
  push_cast <;> ring

-- M15v4|eq|1477|325|eq:grav-nonstatic-c1|-|leadingRiccatiC1|The same value is repeated in (1492). The integral is taken before passing to the closed expression in pure moments.
theorem leadingRiccatiC1 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 1) s) =
      (-15/2) * moment o 0 1 :=
  orbitCoeffC1 o

-- M15v4|eq|1478|325|eq:grav-nonstatic-c3|-|leadingRiccatiC3|The same value is repeated in (1493). The integral is taken before passing to the closed expression in pure moments.
theorem leadingRiccatiC3 (o : Orbit) :
    (∫ s in (0:ℝ)..o.T, alongOrbit o (riccatiTerms 3) s) =
      (-12) * moment o 0 1 + (63/8) * moment o 0 2 :=
  orbitCoeffC3 o


/-- Truncation in pairs. At m = 10 this is p^[20], before any integration. -/
noncomputable def pairedTerms (o : Orbit) (n : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (1 / n^(2*j+1)) * alongOrbit o (riccatiTerms (2*j+1)) s +
  (1 / n^(2*(j+1))) * (o.H s * alongOrbit o (riccatiTerms (2*(j+1))) s)

noncomputable def partialRiccati (o : Orbit) (n : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => n
  | j+1 => fun s => partialRiccati o n j s + pairedTerms o n j s

theorem pairContinuous (o : Orbit) (n : ℝ) (j : ℕ) : Continuous (pairedTerms o n j) := by
  have hh : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have h₁ := orbitContinuous o (riccatiTerms (2*j+1))
  have h₂ := orbitContinuous o (riccatiTerms (2*(j+1)))
  unfold pairedTerms
  fun_prop

theorem partialContinuous (o : Orbit) (n : ℝ) (m : ℕ) : Continuous (partialRiccati o n m) := by
  induction m with
  | zero => exact continuous_const
  | succ j ih => exact ih.add (pairContinuous o n j)

/-- Integral of the concrete paired truncation. In the application m ≤ 10.
The cancellation is obtained by the orbit equation for every monomial. -/
theorem partialIntegral (o : Orbit) (n : ℝ) (m : ℕ)
    (hx : ∀ s ∈ Set.uIcc (0:ℝ) o.T, 0 < o.x s) :
    (∫ s in (0:ℝ)..o.T, partialRiccati o n m s) =
      n * o.T + ∑ j ∈ Finset.range m,
        (1 / n^(2*j+1)) * onMoments o (riccatiTerms (2*j+1)) := by
  have hh : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  induction m with
  | zero =>
    simp [partialRiccati, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  | succ j ih =>
    have ho : Continuous (fun s => (1 / n^(2*j+1)) *
        alongOrbit o (riccatiTerms (2*j+1)) s) :=
      continuous_const.mul (orbitContinuous o _)
    have he : Continuous (fun s => (1 / n^(2*(j+1))) *
        (o.H s * alongOrbit o (riccatiTerms (2*(j+1))) s)) :=
      continuous_const.mul (hh.mul (orbitContinuous o _))
    have hp : (∫ s in (0:ℝ)..o.T, pairedTerms o n j s) =
        (1 / n^(2*j+1)) * onMoments o (riccatiTerms (2*j+1)) := by
      unfold pairedTerms
      rw [intervalIntegral.integral_add (ho.intervalIntegrable _ _) (he.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integrateOrbit, integrateOrbitH o _ hx, mul_zero, add_zero]
    simp only [partialRiccati]
    rw [intervalIntegral.integral_add ((partialContinuous o n j).intervalIntegrable _ _)
      ((pairContinuous o n j).intervalIntegrable _ _), ih, hp, Finset.sum_range_succ, add_assoc]

end OrbitIntegrals

#print axioms Manuscript15.ReviewV4.orbitContinuous
#print axioms Manuscript15.ReviewV4.integrateOrbit
#print axioms Manuscript15.ReviewV4.integrateOrbitH
#print axioms Manuscript15.ReviewV4.rationalOrbitRow
#print axioms Manuscript15.ReviewV4.evenRiccatiZero
#print axioms Manuscript15.ReviewV4.rationalRiccatiTable
#print axioms Manuscript15.ReviewV4.orbitCoeffC1
#print axioms Manuscript15.ReviewV4.orbitCoeffC3
#print axioms Manuscript15.ReviewV4.orbitCoeffC5
#print axioms Manuscript15.ReviewV4.orbitCoeffC7
#print axioms Manuscript15.ReviewV4.orbitCoeffC9
#print axioms Manuscript15.ReviewV4.orbitCoeffC11
#print axioms Manuscript15.ReviewV4.orbitCoeffC13
#print axioms Manuscript15.ReviewV4.orbitCoeffC15
#print axioms Manuscript15.ReviewV4.orbitCoeffC17
#print axioms Manuscript15.ReviewV4.orbitCoeffC19
#print axioms Manuscript15.ReviewV4.leadingRiccatiC1
#print axioms Manuscript15.ReviewV4.leadingRiccatiC3
#print axioms Manuscript15.ReviewV4.pairContinuous
#print axioms Manuscript15.ReviewV4.partialContinuous
#print axioms Manuscript15.ReviewV4.partialIntegral

end Manuscript15.ReviewV4
#print axioms Manuscript15.ReviewV4.oddMoment

/- Sections 11 to 14.
   M15 v4, 15.tex SHA-256 8be5e698ac3ab7d17e134b993047950b11daf097c2c7d60f0762ab56b07d4a05 -/
namespace Manuscript15.ReviewV4
noncomputable section
open Real
set_option maxHeartbeats 800000

-- M15v4|eq|916|208|eq:ew-kretschmann-poly|-|kretschmannDeficit|Exact numerator of the deficit in the subcritical comparison, with no restriction on the polynomial variable.
theorem kretschmannDeficit (v : ℝ) :
    3*(1+v/2)^4*(1+v)^4 - 2*(1+v/2)^2*(1+7*v/2+49*v^2/72)^2 - (1+v)^2 =
      v^2/10368*(1944*v^6+23328*v^5+118127*v^4+315620*v^3+
        445076*v^2+282528*v+39168) := by ring

theorem kretschmannStrict (v : ℝ) (hv : 0 < v) :
    8*(1+7*v/2+49*v^2/72)^2/((1+v/2)^2*(1+v)^4) +
      4/((1+v/2)^4*(1+v)^2) < 12 := by
  have h : 0 < 3*(1+v/2)^4*(1+v)^4 - 2*(1+v/2)^2*(1+7*v/2+49*v^2/72)^2 - (1+v)^2 := by
    rw [kretschmannDeficit]
    positivity
  have h₁ : 0 < 1+v/2 := by positivity
  have h₂ : 0 < 1+v := by positivity
  have clearDen (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
      (hk : 0 < 3*a^4*b^4 - 2*a^2*c^2 - b^2) :
      8*c^2/(a^2*b^4)+4/(a^4*b^2)<12 := by
    have e : 8*c^2/(a^2*b^4)+4/(a^4*b^2) =
        (8*c^2*a^2 + 4*b^2)/(a^4*b^4) := by
      field_simp [ha.ne', hb.ne'] <;> ring
    rw [e]
    apply (div_lt_iff₀ (by positivity : 0 < a^4*b^4)).mpr
    linarith only [hk]
  exact clearDen _ _ _ h₁ h₂ h

-- M15v4|eq|964|221|eq:cat-lipschitz-bound|-|lipschitzDiscChain|Closed disc in the real coordinates u,v of z. All three inequalities include the boundary.
theorem lipschitzDiscChain (z : ℂ) (hz : z.re^2+(z.im-1)^2 ≤ 1/4) :
    1-z.re^2+z.im^2 ≤ ‖1-z^2‖ ∧
    5/4+2*(z.im-1/2)^2 ≤ 1-z.re^2+z.im^2 ∧
    (5:ℝ)/4 ≤ 5/4+2*(z.im-1/2)^2 := by
  refine ⟨?_, Manuscript15.LipschitzDisk20261116.disk_quadratic_bound _ _ hz, ?_⟩
  · have hr : (1-z^2).re = 1-z.re^2+z.im^2 := by
      simp [pow_two, Complex.mul_re] <;> ring
    rw [← hr]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  · nlinarith [sq_nonneg (z.im-1/2)]

-- M15v4|eq|978|224|eq:oct-square-mod-intersections|-|octagonBoundaryPair|Exactly the two common points in Cartesian coordinates of the closed-disc boundary and the horocircle.
theorem octagonBoundaryPair (x y : ℝ) :
    x^2+(y-1)^2=1/4 ∧ x^2+(y-1/3)^2=1/9 ↔
      (x=√15/16 ∨ x= -(√15/16)) ∧ y=9/16 := by
  have hs : (√15:ℝ)^2 = 15 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨h,k⟩
    have hy : y=9/16 := by linarith
    subst y
    have e : (x-√15/16)*(x+√15/16) = 0 := by nlinarith [h]
    refine ⟨?_, rfl⟩
    rcases mul_eq_zero.mp e with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · right
      linarith
  · rintro ⟨ha,rfl⟩
    rcases ha with rfl | rfl <;> constructor <;> nlinarith [hs]

def arcTransportU (x : ℝ) := 2/π*(1-Real.cos (π*x/2))

-- M15v4|eq|1016|231|eq:arcsine-transport-potential|-|arcTransportGradient|The displayed potential differentiates to the sine transport on the whole real line.
theorem arcTransportGradient (x : ℝ) :
    HasDerivAt arcTransportU (Real.sin (π*x/2)) x := by
  have ht : HasDerivAt (fun t : ℝ => π*t/2) (π/2) x := by
    simpa using ((hasDerivAt_id' x).const_mul π).div_const 2
  unfold arcTransportU
  convert ((ht.cos.const_sub 1).const_mul (2/π)) using 1 <;>
    field_simp [Real.pi_ne_zero] <;> ring

-- M15v4|eq|1017|231|eq:arcsine-transport-potential-convexity|-|arcTransportConvex|The positivity interval is exactly the open support interval used in the transport argument.
theorem arcTransportConvex (x : ℝ) (hl : -1 < x) (hr : x < 1) :
    deriv (deriv arcTransportU) x = π/2*Real.cos (π*x/2) ∧ 0 < π/2*Real.cos (π*x/2) := by
  have ht : HasDerivAt (fun t : ℝ => π*t/2) (π/2) x := by
    simpa using ((hasDerivAt_id' x).const_mul π).div_const 2
  have hu : deriv arcTransportU = fun t => Real.sin (π*t/2) :=
    funext fun t => (arcTransportGradient t).deriv
  have hp := Real.pi_pos
  have hc : 0 < Real.cos (π*x/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [mul_lt_mul_of_pos_left hl hp], by linarith [mul_lt_mul_of_pos_left hr hp]⟩
  constructor
  · rw [hu]
    exact ht.sin.deriv.trans (mul_comm _ _)
  · positivity

-- M15v4|eq|1020|232|eq:arcsine-monge-ampere|-|arcTransportJacobian|The arcsine density at the actual gradient times the second derivative equals the uniform density.
theorem arcTransportJacobian (x : ℝ) (hl : -1 < x) (hr : x < 1) :
    1/(π*√(1-(deriv arcTransportU x)^2))*deriv (deriv arcTransportU) x = 1/2 := by
  obtain ⟨h,k⟩ := arcTransportConvex x hl hr
  have hc : 0 < Real.cos (π*x/2) := pos_of_mul_pos_right k (by positivity)
  rw [h, (arcTransportGradient x).deriv,
    show 1-Real.sin (π*x/2)^2 = Real.cos (π*x/2)^2 by
      linarith [Real.sin_sq_add_cos_sq (π*x/2)], Real.sqrt_sq hc.le]
  field_simp [Real.pi_ne_zero, hc.ne'] <;> ring

section Junction
open EulerianCert.FourierModes

-- M15v4|eq|1117|248|eq:ridge-jump|-|ridgeJunctionJump|Endpoint derivatives of the original smooth sinc branch give the right and left derivatives at the periodic junction.
theorem ridgeJunctionJump :
    deriv rE (-π) - deriv rE π = 4/π^2 ∧ 4/π^2 = (rE π)^2 := by
  rw [(eulerian_kernel_hasDerivAt_nonzero (neg_ne_zero.mpr Real.pi_ne_zero)).deriv,
    (eulerian_kernel_hasDerivAt_nonzero Real.pi_ne_zero).deriv,
    EulerianCert.Turning.rE'_neg, EulerianCert.Corner.rE'_pi, rE_pi]
  constructor <;> ring

-- M15v4|eq|1118|248|eq:ridge-fourier|-|ridgeSineCoefficients|A is the cosine integral on the whole principal interval divided by pi. Si is the sine integral.
theorem ridgeSineCoefficients (n : ℕ) (hn : 1 ≤ n) :
    A n = 2/π*(Si ((n:ℝ)*π+π/2)-Si ((n:ℝ)*π-π/2)) := by
  rw [A_succ_eq_Si n hn,
    show π/2*(2*(n:ℝ)+1)=(n:ℝ)*π+π/2 by ring,
    show π/2*(2*(n:ℝ)-1)=(n:ℝ)*π-π/2 by ring]

-- M15v4|eq|1119|249|eq:ridge-tail|-|ridgeExplicitTail|The constant in the fourth-order remainder is explicit and valid for every positive index.
theorem ridgeExplicitTail (n : ℕ) (hn : 1 ≤ n) :
    |A n - (-1:ℝ)^(n+1)*(4/(π^3*(n:ℝ)^2))| ≤ 4/(3*π^3)*(1/(n:ℝ)^4) :=
  A_asymptotic n hn

def ridgePlanarVelocity (t : ℝ) : ℝ × ℝ :=
  (deriv (fun u => rE u * Real.cos u) t, deriv (fun u => rE u * Real.sin u) t)

theorem ridgeVelocityFormula (t : ℝ) (ht : t ≠ 0) :
    ridgePlanarVelocity t = EulerianCert.Corner.polarVel (rE t) (EulerianCert.Corner.rE' t) t := by
  have hd := eulerian_kernel_hasDerivAt_nonzero ht
  unfold ridgePlanarVelocity EulerianCert.Corner.polarVel
  change (deriv (rE * Real.cos) t, deriv (rE * Real.sin) t) = _
  rw [(hd.mul (Real.hasDerivAt_cos t)).deriv, (hd.mul (Real.hasDerivAt_sin t)).deriv]
  congr 1 <;> ring

/-- Both velocities lie in the open lower half plane, so their angles
    from the downward vertical use a single continuous arctangent chart. -/
def ridgeBearing (v : ℝ × ℝ) := Real.arctan (v.1/(-v.2))

theorem ridgeTangentAngle :
    (ridgePlanarVelocity π).2 < 0 ∧ (ridgePlanarVelocity (-π)).2 < 0 ∧
    ridgeBearing (ridgePlanarVelocity π) - ridgeBearing (ridgePlanarVelocity (-π)) =
      EulerianCert.Corner.varthetaE := by
  rw [ridgeVelocityFormula π Real.pi_ne_zero, ridgeVelocityFormula (-π) (neg_ne_zero.mpr Real.pi_ne_zero),
    rE_neg, eulerian_kernel_nonzero_eq_corner Real.pi_ne_zero,
    EulerianCert.Turning.rE'_neg, EulerianCert.Corner.tangent_minus, EulerianCert.Corner.tangent_plus]
  simp only [ridgeBearing, neg_neg, neg_div, EulerianCert.Corner.half_angle_ratio,
    Real.arctan_neg, EulerianCert.Corner.varthetaE]
  have hp : 0 < (2:ℝ)/π := by positivity
  exact ⟨by linarith, by linarith, by ring⟩

-- M15v4|result|13.1|248|prop:ridge-fourier|-|ridgeJunctionAndTail|The actual oriented planar tangents have downward components. Their angular separation, jump, Fourier reconstruction, exact coefficients and explicit tail use the same sinc.
theorem ridgeJunctionAndTail :
    (deriv rE (-π) - deriv rE π = 4/π^2 ∧ 4/π^2 = (rE π)^2) ∧
    ((ridgePlanarVelocity π).2 < 0 ∧ (ridgePlanarVelocity (-π)).2 < 0 ∧
      ridgeBearing (ridgePlanarVelocity π) - ridgeBearing (ridgePlanarVelocity (-π)) =
        EulerianCert.Corner.varthetaE) ∧
    (∀ θ ∈ Set.Icc (-π) π, HasSum (fun n : ℕ => A (n+1)*Real.cos ((n+1 : ℕ)*θ))
      (rE θ - A 0/2)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (A n = 2/π*(Si ((n:ℝ)*π+π/2)-Si ((n:ℝ)*π-π/2)) ∧
      |A n - (-1:ℝ)^(n+1)*(4/(π^3*(n:ℝ)^2))| ≤ 4/(3*π^3)*(1/(n:ℝ)^4)) :=
  ⟨ridgeJunctionJump, ridgeTangentAngle, fun _ h => EulerianCert.FourierSeries.fourier_series_rE h,
    fun n hn => ⟨ridgeSineCoefficients n hn, ridgeExplicitTail n hn⟩⟩
end Junction

section Guide
open Manuscript15.Sections9To12

-- M15v4|eq|1161|256|eq:sabin-agnesi|-|sabinEnvelope|Use X = sinh(z/b₀) and sech = 1/cosh. The identity holds for every argument.
theorem sabinEnvelope (z b : ℝ) :
    (1/Real.cosh (z/b))^2 = 1/(1+Real.sinh (z/b)^2) := by
  rw [div_pow, one_pow, show Real.cosh (z/b)^2 = 1+Real.sinh (z/b)^2 by
    linarith [Real.cosh_sq_sub_sinh_sq (z/b)]]

def ridgeRadius (a b : ℝ) := √(a^2+b^2)
def ridgeThroatDet (a b t : ℝ) :=
  (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - tensor 1 (-b) a).det
def ridgeGolden := (1+√5)/2

-- M15v4|eq|1170|258|eq:ridge-tensor-polynomial|-|ridgeThroatPolynomial|At the throat v = J y with y = (a,b), s = q = 1, h = 0. The characteristic polynomial is evaluated as a matrix determinant.
theorem ridgeThroatPolynomial (a b t : ℝ) :
    ridgeThroatDet a b t = (t-1)*(t^2-(2+ridgeRadius a b^2)*t+1) := by
  unfold ridgeThroatDet ridgeRadius
  rw [throat_characteristic, Real.sq_sqrt (by positivity)]
  ring

-- M15v4|eq|1172|258|eq:ridge-golden-spectrum|-|ridgeGoldenSpectrum|The real spectrum is expressed by the vanishing of det(tI−T). The iff includes all and only the three displayed values.
theorem ridgeGoldenSpectrum (a b : ℝ) (hr : ridgeRadius a b=1) (t : ℝ) :
    ridgeThroatDet a b t=0 ↔ t=1 ∨ t=ridgeGolden^2 ∨ t=1/ridgeGolden^2 := by
  have hg : ridgeGolden^2+1/ridgeGolden^2=3 ∧ ridgeGolden^2*(1/ridgeGolden^2)=1 :=
    golden_throat_roots
  have h : t^2-(2+(1:ℝ)^2)*t+1 = (t-ridgeGolden^2)*(t-1/ridgeGolden^2) := by
    linear_combination t * hg.1 - hg.2
  rw [ridgeThroatPolynomial, hr, h, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- In the orthonormal frame rotated by the throat angle, the longitudinal
    column of the displayed Jacobian is (J y,1) = (−b,a,1). -/
def ridgeAxialCosine (a b : ℝ) := 1/√((-b)^2+a^2+1^2)

theorem ridgeHalfCosine (a b : ℝ) (hr : ridgeRadius a b=1/2) :
    ridgeAxialCosine a b = 2/√5 := by
  have hs := congrArg (fun z : ℝ => z^2) hr
  change (√(a^2+b^2))^2 = ((1:ℝ)/2)^2 at hs
  rw [Real.sq_sqrt (by positivity)] at hs
  unfold ridgeAxialCosine
  rw [show (-b)^2+a^2+1^2 = (5:ℝ)/2^2 by nlinarith,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  field_simp [show (√5:ℝ) ≠ 0 by positivity] <;> ring

-- M15v4|result|14.3|257|prop:ridge-maxwell|-|ridgeTransformationTensor|Two inverse products, determinant, characteristic roots at all radii, golden spectrum, and axial cosine in the rotating orthonormal frame from the guide Jacobian.
theorem ridgeTransformationTensor (s u v a b : ℝ) (hs : 0 < s) :
    tensor s u v * inverseTensor s u v = 1 ∧ inverseTensor s u v * tensor s u v = 1 ∧
    (tensor s u v).det = s^2 ∧
    (∀ t, ridgeThroatDet a b t = (t-1)*(t^2-(2+ridgeRadius a b^2)*t+1)) ∧
    (∀ t, ridgeThroatDet a b t=0 ↔ t=1 ∨
      t=(2+ridgeRadius a b^2+ridgeRadius a b*√(ridgeRadius a b^2+4))/2 ∨
      t=(2+ridgeRadius a b^2-ridgeRadius a b*√(ridgeRadius a b^2+4))/2) ∧
    (ridgeRadius a b=1 → ∀ t, ridgeThroatDet a b t=0 ↔
      t=1 ∨ t=ridgeGolden^2 ∨ t=1/ridgeGolden^2) ∧
    (ridgeRadius a b=1/2 → ridgeAxialCosine a b = 2/√5) := by
  refine ⟨tensor_inverse_right s u v hs.ne', tensor_inverse_left s u v hs.ne',
    tensor_det s u v, ridgeThroatPolynomial a b, ?_, ridgeGoldenSpectrum a b, ridgeHalfCosine a b⟩
  intro t
  rw [ridgeThroatPolynomial, mul_eq_zero, sub_eq_zero, tensorQuadraticRoots]

-- M15v4|eq|1192|263|eq:m15-recovery-isometry|-|ridgeRecoveryIsometry|Use flux conservation on incident amplitudes, with the inclusion of U absorbed into the two channel maps.
theorem ridgeRecoveryIsometry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (T : E →ₗ[ℂ] F) (R : E →ₗ[ℂ] G)
    (h : ∀ w, ‖T w‖^2+‖R w‖^2=‖w‖^2) (u v : E) :
    ‖u-v‖^2 = ‖T (u-v)‖^2+‖R (u-v)‖^2 := by
  simpa only [map_sub] using Manuscript15.GeometryAnalysis20261126.flux_difference T R h u v

-- M15v4|eq|1217|270|eq:ridge-kernel-new|-|ridgeKernelIdentity|The intersection identity uses only the decomposition (1216) and Hermitian B in the Riesz realization. No PDE existence or physical trace theorem is inferred.
theorem ridgeKernelIdentity {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (B : E →L[ℂ] E) (C : E →L[ℂ] F) (hB : B.adjoint=B) :
    (B - Complex.I • C.adjoint.comp C).ker = B.ker ⊓ C.ker :=
  Manuscript15.MaxwellRadiativeKernel20261127.radiative_kernel_intersection B C hB

end Guide
end
end Manuscript15.ReviewV4

#print axioms Manuscript15.ReviewV4.kretschmannDeficit
#print axioms Manuscript15.ReviewV4.kretschmannStrict
#print axioms Manuscript15.ReviewV4.lipschitzDiscChain
#print axioms Manuscript15.ReviewV4.octagonBoundaryPair
#print axioms Manuscript15.ReviewV4.arcTransportGradient
#print axioms Manuscript15.ReviewV4.arcTransportConvex
#print axioms Manuscript15.ReviewV4.arcTransportJacobian
#print axioms Manuscript15.ReviewV4.ridgeJunctionJump
#print axioms Manuscript15.ReviewV4.ridgeSineCoefficients
#print axioms Manuscript15.ReviewV4.ridgeExplicitTail
#print axioms Manuscript15.ReviewV4.ridgeVelocityFormula
#print axioms Manuscript15.ReviewV4.ridgeTangentAngle
#print axioms Manuscript15.ReviewV4.ridgeJunctionAndTail
#print axioms Manuscript15.ReviewV4.sabinEnvelope
#print axioms Manuscript15.ReviewV4.ridgeThroatPolynomial
#print axioms Manuscript15.ReviewV4.ridgeGoldenSpectrum
#print axioms Manuscript15.ReviewV4.ridgeHalfCosine
#print axioms Manuscript15.ReviewV4.ridgeTransformationTensor
#print axioms Manuscript15.ReviewV4.ridgeRecoveryIsometry
#print axioms Manuscript15.ReviewV4.ridgeKernelIdentity

namespace Manuscript15.ReviewV4
open Real Filter Topology
open Manuscript15.CircuitActionReduction

-- M15v4|eq|1619|366|eq:ph-frame-return-radius|-|spinRadiusSingle|Single positive traversal. Solve the phase equation (1620) with the spin sign reversal for each nonnegative integral index, in both directions.
theorem spinRadiusSingle (r : ℝ) (m : ℕ) :
    π / 2 * (2 * Real.cosh r - 1) = (2 * (m:ℝ) + 1) * π ↔
    Real.cosh r = (4 * (m:ℝ) + 3) / 2 := by
  constructor
  · intro h
    have ht := spin_phase_radius 1 m (Real.cosh r) (by norm_num) (by linarith)
    linarith
  · intro h
    rw [h]
    ring

-- M15v4|eq|1686|388|eq:m15-action-radius|-|spinRadiusWinding|Invert the multiplied positive phase and characterize the admissible windings by strict excess of cosh over one.
theorem spinRadiusWinding (r : ℝ) (w m : ℕ) (hw : 0 < w)
    (h : (w:ℝ)*π*(2*Real.cosh r-1)/2=(2*(m:ℝ)+1)*π) :
    Real.cosh r = 1/2 + (2*(m:ℝ)+1)/(w:ℝ) ∧
    (1 < Real.cosh r ↔ (w:ℝ) < 4*(m:ℝ)+2) := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast hw
  have he := spin_phase_radius w m (Real.cosh r) hp h
  exact ⟨he, by rw [he]; exact admissible_radius_iff w m hp⟩

-- M15v4|eq|1693|388|eq:m15-action-factor-geometric|-|spinFactorGeometric|Use the spin phase, rather than assuming the geometric expression for Xi. The polynomial is exactly the one in (1687).
theorem spinFactorGeometric (r C : ℝ) (w m : ℕ) (hw : 0 < w)
    (h : (w:ℝ)*π*(2*Real.cosh r-1)/2=(2*(m:ℝ)+1)*π) :
    circuitXi w m C = 4*(w:ℝ)^2*(2*Real.cosh r^2-1)+C^2 := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast hw
  rw [(spinRadiusWinding r w m hw h).1]
  unfold circuitXi
  field_simp [ne_of_gt hp] <;> ring

-- M15v4|eq|1690|388|eq:m15-action-fixedflux|-|spinEliminateScale|For B equal to the positive radial scale, (1688) eliminates B from (1689). Nonnegativity of the radicand follows from the charge constraint.
theorem spinEliminateScale (B Q Ω C : ℝ) (w m : ℕ) (hB : 0 < B)
    (hQ : Q^2 = B^2*circuitXi w m C) :
    π*Ω*Q^2/B = π*Ω*|Q| * Real.sqrt (circuitXi w m C) := by
  have hX : 0 ≤ circuitXi w m C := by
    by_contra! hn
    have hn' := mul_neg_of_pos_of_neg (pow_pos hB 2) hn
    rw [← hQ] at hn'
    exact (not_lt_of_ge (sq_nonneg Q)) hn'
  exact fixed_flux_eliminate_scale B Q Ω (circuitXi w m C) hB hX hQ

-- M15v4|eq|1697|389|eq:m15-action-six-flux|-|spinFluxSix|Insert the minimizing indices in (1688), with B equal to four times the fourth power of the throat radius and the stated six-dimensional value of the square of C.
theorem spinFluxSix (a Q C : ℝ) (ha : 0 < a) (hC : C^2 = 5/2)
    (hQ : Q^2=(4*a^4)^2*circuitXi 1 0 C) : |Q|=2*Real.sqrt 66*a^4 := by
  apply six_dimensional_flux a Q ha
  rw [hQ, dim_factor_six]
  unfold circuitXi
  rw [hC]
  ring

-- M15v4|eq|1713|395|eq:ph-F-inertia|-|fermionInertiaUnique|Identify the unique inertia by matching the quadratic term of (1712) for all real velocities.
theorem fermionInertiaUnique (Irel Δ : ℝ) (hΔ : 0 < Δ) :
    (∀ w : ℝ, Irel*w^2/2=w^2/(8*Δ)) ↔ Irel = 1/(4*Δ) := by
  constructor
  · intro h
    have ht := h 1
    have hu := FermionicCostReduction.inertia_quadratic_term Δ 1 hΔ
    linarith
  · intro h
    rw [h]
    exact fun w => FermionicCostReduction.inertia_quadratic_term Δ w hΔ

-- M15v4|eq|1714|395|eq:ph-F-gap-inertia|-|fermionGapProduct|Deduce the invariant product with the two-level gap from the quadratic energy coefficient, for every positive Delta.
theorem fermionGapProduct (Irel Δ : ℝ) (hΔ : 0 < Δ)
    (h : ∀ w : ℝ, Irel*w^2/2=w^2/(8*Δ)) : Irel*(2*Δ)=1/2 := by
  rw [(fermionInertiaUnique Irel Δ hΔ).mp h]
  exact FermionicCostReduction.induced_inertia_gap Δ hΔ

-- M15v4|eq|1798|417|eq:cross-creaseSelf|-|creaseSelfRemainder|The self-dual geodesic primitive is evaluated at sinh u. The explicit sixth-order bound proves the stated local big-O estimate.
theorem creaseSelfRemainder (u : ℝ) (hu : |u| ≤ 1/8) :
    |OrbitCrease.D 1 u - u^4/6| ≤ (81920/3:ℝ)*|u|^6 :=
  OrbitCrease.actual_self_dual u hu

-- M15v4|eq|1799|417|eq:cross-creaseLim|-|creaseUniformScaled|For epsilon equal to M to the minus one quarter, the radicand becomes positive and the rescaled error tends uniformly to zero on each bounded box.
theorem creaseUniformScaled (V L : ℝ) (hV : 0 ≤ V) (hL : 0 ≤ L) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ l v : ℝ, |v| ≤ V → |l| ≤ L →
    0 < 1-80*l*OrbitCrease.eps m ^ 2 ∧
    |3*OrbitCrease.D (√(1-80*l*OrbitCrease.eps m ^ 2)) (OrbitCrease.eps m*v)/
      (20*OrbitCrease.eps m ^ 4)-(v^4/40+6*l*v^2)| < η :=
  OrbitCrease.tuned_uniform V L hV hL η hη

end Manuscript15.ReviewV4
#print axioms Manuscript15.ReviewV4.spinRadiusSingle
#print axioms Manuscript15.ReviewV4.spinRadiusWinding
#print axioms Manuscript15.ReviewV4.spinFactorGeometric
#print axioms Manuscript15.ReviewV4.spinEliminateScale
#print axioms Manuscript15.ReviewV4.spinFluxSix
#print axioms Manuscript15.ReviewV4.fermionInertiaUnique
#print axioms Manuscript15.ReviewV4.fermionGapProduct
#print axioms Manuscript15.ReviewV4.creaseSelfRemainder
#print axioms Manuscript15.ReviewV4.creaseUniformScaled

/-! Manual restatements for M15 v4 (15.tex SHA-256
8be5e698ac3ab7d17e134b993047950b11daf097c2c7d60f0762ab56b07d4a05).
Indices in the Rabotnov majorant start at zero, corresponding to n=2.
The complex transport estimates do not require reflection symmetry. -/

noncomputable section
namespace Manuscript15.ReviewV4
open Real MeasureTheory

-- M15v4|eq|135|36|eq:hierarchy|-|eq135|Reconstruct X with the Mth power of the Eulerian kernel. The probability claim in (134) is separate.
theorem eq135 (a : ℝ) (M : ℕ) (t : ℝ) :
    X a (fun x => eulerianKernel x ^ M) t = XConv a M t ∧
    XConv a M t = a * t * (1 - eulerianKernel (2*t) ^ M) := ⟨rfl, rfl⟩

-- M15v4|eq|136|36|eq:hierarchy-Y|-|eq136|The squared Mth power in the reconstruction has exponent 2M, including at a kernel zero.
theorem eq136 (a : ℝ) (M : ℕ) (t : ℝ) :
    Y a (fun x => eulerianKernel x ^ M) t = YConv a M t ∧
    YConv a M t = a * t^2 / 2 * eulerianKernel t ^ (2*M) := by
  refine ⟨?_, rfl⟩
  simp only [Y, YConv, Nat.mul_comm 2 M, pow_mul]
  <;> ring

-- M15v4|eq|140|36|eq:endpoint-derivatives|-|eq140|The actual endpoint and both components of its velocity, for every positive order.
theorem eq140 (a : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    (XConv a M (2*π), YConv a M (2*π)) = (2*π*a, 0) ∧
    (deriv (XConv a M) (2*π), deriv (YConv a M) (2*π)) =
      (if M = 1 then (0, 0) else (a, 0)) := by
  refine ⟨Prod.ext (convolution_endpoint_X a M hM) (convolution_endpoint_Y a M hM), ?_⟩
  rw [convolution_terminal_velocity_classification a M hM]
  split <;> rfl

section Transport
open Manuscript15.Section27.Primal

def transportX (a : ℝ) (μ : Measure ℝ) (t : ℝ) : ℂ :=
  ((a*t : ℝ) : ℂ) * (1 - charFun μ (2*t))
def transportY (a : ℝ) (μ : Measure ℝ) (t : ℝ) : ℂ :=
  ((a*t^2/2 : ℝ) : ℂ) * (charFun μ t)^2

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

-- M15v4|eq|355|79|eq:transport-coupling|-|eq355|Primal distance from an infimum over couplings, without an optimizer assumption.
theorem eq355 (hμ : Integrable (fun x : ℝ => x) μ)
    (hν : Integrable (fun x : ℝ => x) ν) (t : ℝ) :
    ‖charFun μ t - charFun ν t‖ ≤ |t| * wasserstein1 μ ν :=
  charFun_sub_le_wasserstein1 μ ν hμ hν t

-- M15v4|eq|353|79|eq:wasserstein|-|eq353|Full complex characteristic functions, including the symmetric case.
theorem eq353 (hμ : Integrable (fun x : ℝ => x) μ)
    (hν : Integrable (fun x : ℝ => x) ν) (a : ℝ) (ha : 0 < a) (t : ℝ) :
    ‖transportX a μ t - transportX a ν t‖ ≤ 2*a*t^2*wasserstein1 μ ν := by
  unfold transportX
  rw [← mul_sub, show (1 - charFun μ (2*t)) - (1 - charFun ν (2*t)) = charFun ν (2*t) - charFun μ (2*t) by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos ha, norm_sub_rev]
  calc
    _ ≤ a*|t| * (|2*t| * wasserstein1 μ ν) :=
      mul_le_mul_of_nonneg_left (eq355 μ ν hμ hν (2*t)) (by positivity)
    _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), ← sq_abs t]; ring

-- M15v4|eq|354|79|eq:wasserstein-Y|-|eq354|The factor of two from the square cancels the half in Y. No division by the characteristic function.
theorem eq354 (hμ : Integrable (fun x : ℝ => x) μ)
    (hν : Integrable (fun x : ℝ => x) ν) (a : ℝ) (ha : 0 < a) (t : ℝ) :
    ‖transportY a μ t - transportY a ν t‖ ≤ a*|t|^3*wasserstein1 μ ν := by
  have hp : ‖charFun μ t + charFun ν t‖ ≤ 2 := by
    exact (norm_add_le _ _).trans ((add_le_add (norm_charFun_le_one (μ := μ) t)
      (norm_charFun_le_one (μ := ν) t)).trans (by norm_num))
  unfold transportY
  rw [← mul_sub, sq_sub_sq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ a*t^2/2 by positivity)]
  calc
    _ ≤ (a*t^2/2) * (2*(|t| * wasserstein1 μ ν)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hp (eq355 μ ν hμ hν t) (norm_nonneg _) (by norm_num)) (by positivity)
    _ = _ := by rw [← sq_abs t]; ring

end Transport

open Manuscript15.Section27.Primal in
-- M15v4|result|7.18|79|thm:wasserstein|-|thm7_18|Both sharp pointwise estimates, continuity of each curve and one modulus uniform over all input laws on every bounded time interval.
theorem thm7_18 (a : ℝ) (ha : 0 < a) :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Continuous (transportX a μ) ∧ Continuous (transportY a μ)) ∧
    (∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => x) μ → Integrable (fun x : ℝ => x) ν → ∀ t : ℝ,
      ‖transportX a μ t - transportX a ν t‖ ≤ 2*a*t^2*wasserstein1 μ ν ∧
      ‖transportY a μ t - transportY a ν t‖ ≤ a*|t|^3*wasserstein1 μ ν) ∧
    (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => x) μ → Integrable (fun x : ℝ => x) ν →
      wasserstein1 μ ν < δ → ∀ t : ℝ, |t| ≤ R →
      max ‖transportX a μ t - transportX a ν t‖ ‖transportY a μ t - transportY a ν t‖ < ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ inst
    have hc : Continuous (charFun μ) := continuous_charFun (μ := μ)
    constructor
    · unfold transportX
      fun_prop
    · unfold transportY
      fun_prop
  · intro μ ν iμ iν hμ hν t
    exact ⟨eq353 μ ν hμ hν a ha t, eq354 μ ν hμ hν a ha t⟩
  · intro R hR ε hε
    let L := 2*a*R^2 + a*R^3
    have hL : 0 < L := by unfold L; positivity
    refine ⟨ε/L, div_pos hε hL, ?_⟩
    intro μ ν iμ iν hμ hν hw t ht
    have hW := wasserstein1_nonneg μ ν
    have hb : L * wasserstein1 μ ν < ε := (lt_div_iff₀' hL).mp hw
    have hx : 2*a*t^2 ≤ L := by
      rw [← sq_abs t]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2)
        (by positivity : 0 ≤ 2*a)).trans (le_add_of_nonneg_right (by positivity))
    have hy : a*|t|^3 ≤ L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 3) ha.le).trans
        (le_add_of_nonneg_left (by positivity))
    exact max_lt ((eq353 μ ν hμ hν a ha t).trans_lt
      ((mul_le_mul_of_nonneg_right hx hW).trans_lt hb))
      ((eq354 μ ν hμ hν a ha t).trans_lt ((mul_le_mul_of_nonneg_right hy hW).trans_lt hb))

section Rabotnov
open Manuscript15.ModularRabotnov20261129
open Manuscript15.GlobalRabotnovConvexity20261129
open M12.ModularImaginaryLength (z0 z1)

-- M15v4|eq|396|89|eq:mm-rabotnov-F|-|eq396|Every square root gives the same coefficient series, including at zero.
theorem eq396 (w t : ℂ) (ht : t^2 = w) :
    FE w = w * rE (Complex.I*t) ∧ FE w = 2*t*Complex.sinh (t/2) := by
  subst w
  exact ⟨FE_profile t, FE_square t⟩

-- M15v4|eq|397|90|eq:mm-rabotnov-half|-|eq397|The modular argument is z0 = i divided by sqrt 2.
theorem eq397 : FE (1/2) = rE z0/2 := FE_half

-- M15v4|eq|398|90|eq:mm-rabotnov-two|-|eq398|The second argument is z1 = i times sqrt 2.
theorem eq398 : FE 2 = 2*rE z1 := FE_two

-- M15v4|eq|399|90|eq:mm-rabotnov-dilation|-|eq399|The cosh multiplier is independent of the chosen square root.
theorem eq399 (w t : ℂ) (ht : t^2 = w) :
    FE (4*w) = 4*FE w*Complex.cosh (t/2) := by
  rw [FE_dilation, ← ht, CH_square]

-- M15v4|eq|400|90|eq:mm-rabotnov-ratio|-|eq400|Both quotients agree and their denominators are nonzero.
theorem eq400 :
    FE (1/2) ≠ 0 ∧ rE z0 ≠ 0 ∧
    FE 2/(4*FE (1/2)) = rE z1/rE z0 ∧
    rE z1/rE z0 = Complex.cosh (1/(Real.sqrt 8:ℂ)) := by
  refine ⟨FE_half_ne, ?_, modular_rabotnov_ratio.1.trans modular_rabotnov_ratio.2.symm,
    modular_rabotnov_ratio.2⟩
  intro h
  exact FE_half_ne (by rw [eq397, h, zero_div])

private theorem rabotnovAnalyticDisk : AnalyticOnNhd ℂ FE (Metric.ball (0:ℂ) 4) := by
  have hd : DifferentiableOn ℂ FE (Metric.ball (0:ℂ) 4) := by
    intro w hw
    exact (FE_deriv w (by simpa [Metric.mem_ball, dist_zero_right] using hw)).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd Metric.isOpen_ball

-- M15v4|result|7.30|89|prop:modular-rabotnov|-|prop7_30|The normalized series converges at every complex argument, is analytic at zero and satisfies both root-independent formulas, the evaluations, dilation, and ratio.
theorem prop7_30 :
    (∀ w : ℂ, HasSum (fun n => term n w) (FE w)) ∧
    FE 0 = 0 ∧ AnalyticAt ℂ FE 0 ∧
    (∀ w t : ℂ, t^2 = w →
      FE w = w * rE (Complex.I*t) ∧ FE w = 2*t*Complex.sinh (t/2) ∧
      FE (4*w) = 4*FE w*Complex.cosh (t/2)) ∧
    FE (1/2) = rE z0/2 ∧ FE 2 = 2*rE z1 ∧
    0 < (FE (1/2)).re ∧ rE z0 ≠ 0 ∧
    FE 2/(4*FE (1/2)) = rE z1/rE z0 ∧
    rE z1/rE z0 = Complex.cosh (1/(Real.sqrt 8:ℂ)) :=
  ⟨fun w => (FE_summable w).hasSum, FE_zero, rabotnovAnalyticDisk 0 (by simp),
    fun w t ht => ⟨(eq396 w t ht).1, (eq396 w t ht).2, eq399 w t ht⟩,
    eq397, eq398, FE_half_pos, eq400.2⟩

-- M15v4|eq|401|90|eq:mm-rabotnov-rescale|-|eq401|All positive real dilations, using the normalized series for kappa equal to one.
theorem eq401 (ρ : ℝ) (hρ : 0 < ρ) (w : ℂ) :
    FE (ρ*w)/ρ = Rone ((ρ:ℂ)/4) w :=
  FE_rescale ρ w (by exact_mod_cast hρ.ne')

-- M15v4|eq|403|90|eq:mm-rabotnov-coeff-ratio|-|eq403|Write n = k+2. The quotient includes both factorial factors and the sharp first ratio.
theorem eq403 (k : ℕ) :
    u (k+1)/u k = ((k:ℝ)+3)^2 / (((k:ℝ)+2)^2 * (2*k+4) * (2*k+5)) ∧
    u (k+1)/u k ≤ 9/80 := by
  have hu : 0 < u k := by unfold u; positivity
  refine ⟨?_, (div_le_iff₀ hu).mpr (u_ratio k)⟩
  unfold u
  rw [show 2*(k+1)+3 = (2*k+3)+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : ((2*k+3).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

-- M15v4|eq|404|91|eq:mm-rabotnov-geometric-bound|-|eq404|The reindexed infinite sum starts with 2 squared divided by 3 factorial.
theorem eq404 : Summable u ∧ (∑' k, u k) ≤ 160/213 ∧ (160:ℝ)/213 < 1 :=
  ⟨u_summable, u_sum_bound, by norm_num⟩

-- M15v4|eq|405|91|eq:mm-rabotnov-convexity|-|eq405|Includes nonvanishing of the first derivative on the entire open disk.
theorem eq405 (w : ℂ) (hw : ‖w‖ < 4) :
    deriv FE w ≠ 0 ∧ 0 < (1 + w*deriv (deriv FE) w / deriv FE w).re :=
  actual_convexity_criterion w hw

-- M15v4|result|7.31|90|prop:modular-rabotnov-convexity|-|prop7_31|Rescaling for all positive real parameters and actual image convexity and starlikeness, with both squared arguments inside the same open disk.
theorem prop7_31 :
    (∀ ρ : ℝ, 0 < ρ → ∀ w : ℂ, FE (ρ*w)/ρ = Rone ((ρ:ℂ)/4) w) ∧
    AnalyticOnNhd ℂ FE (Metric.ball (0:ℂ) 4) ∧
    Set.InjOn FE (Metric.ball (0:ℂ) 4) ∧
    Convex ℝ (FE '' Metric.ball (0:ℂ) 4) ∧
    StarConvex ℝ (0:ℂ) (FE '' Metric.ball (0:ℂ) 4) ∧
    (1/2:ℂ) ∈ Metric.ball (0:ℂ) 4 ∧ (2:ℂ) ∈ Metric.ball (0:ℂ) 4 := by
  refine ⟨eq401, rabotnovAnalyticDisk, univalent_disk, convex_global_image,
    starlike_global_image, ?_, ?_⟩ <;>
    norm_num [Metric.mem_ball, dist_zero_right, norm_div]

end Rabotnov

section Versiera

/-- The sign s = 1 is the centred graph, s = -1 the complementary graph. -/
def versiera (s x : ℝ) := s / (1+x^2) - s/2

-- M15v4|eq|406|91|eq:agnesi-centred-pair|-|eq406|The complementary ordinate uses the rational extension x^2/(1+x^2) at zero.
theorem eq406 (x : ℝ) :
    versiera 1 x = (1-x^2)/(2*(1+x^2)) ∧
    versiera (-1) x = -(1-x^2)/(2*(1+x^2)) ∧
    versiera (-1) x = x^2/(1+x^2) - 1/2 ∧
    (x ≠ 0 → versiera (-1) x = 1/(1+(1/x)^2) - 1/2) := by
  have h : 0 < 1+x^2 := by positivity
  unfold versiera
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp <;> ring
  · field_simp <;> ring
  · field_simp <;> ring
  · intro hx
    have hp : 0 < 1+(1/x)^2 := by positivity
    field_simp <;> ring

-- M15v4|eq|411|93|eq:agnesi-first-derivative|-|eq411|The same derivative formula holds for both signs, on the full real line.
theorem eq411 (s x : ℝ) :
    HasDerivAt (versiera s) ((-2*s)*x/(1+x^2)^2) x := by
  have h : 1+x^2 ≠ 0 := by positivity
  have dq : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add 1
  rw [show (-2*s)*x/(1+x^2)^2 = (0*(1+x^2) - s*(2*x))/(1+x^2)^2 by ring]
  exact ((hasDerivAt_const x s).div dq h).sub_const (s/2)

-- M15v4|eq|412|93|eq:agnesi-second-derivative|-|eq412|Differentiate the first derivative as a function, before evaluating at either endpoint.
theorem eq412 (s x : ℝ) :
    HasDerivAt (deriv (versiera s)) (2*s*(3*x^2-1)/(1+x^2)^3) x := by
  rw [show deriv (versiera s) = (fun z : ℝ => (-2*s)*z/(1+z^2)^2) from
    funext fun z => (eq411 s z).deriv]
  have hp : 0 < 1+x^2 := by positivity
  have hd := ((hasDerivAt_id' x).const_mul (-2*s)).div
    ((((hasDerivAt_id' x).pow 2).const_add 1).pow 2) (pow_ne_zero 2 hp.ne')
  convert hd using 1 <;> simp [Pi.div_apply, Pi.pow_apply] <;> field_simp <;> ring

/-- Unsigned curvature of the graph, with denominator (sqrt (1 + slope²))³. -/
def versieraCurvature (s x : ℝ) : ℝ :=
  |deriv (deriv (versiera s)) x| / Real.sqrt (1 + deriv (versiera s) x ^ 2) ^ 3

-- M15v4|eq|408|93|eq:agnesi-curvature|-|eq408|Endpoint curvature from both actual derivatives at both endpoints for either branch.
theorem eq408 (s x : ℝ) (hs : s = 1 ∨ s = -1) (hx : x = 1 ∨ x = -1) :
    versieraCurvature s x = 4/(5*Real.sqrt 5) := by
  have hd : (deriv (versiera s) x)^2 = 1/4 := by
    rw [(eq411 s x).deriv]
    rcases hs with rfl|rfl <;> rcases hx with rfl|rfl <;> norm_num
  have he : |deriv (deriv (versiera s)) x| = 1/2 := by
    rw [(eq412 s x).deriv]
    rcases hs with rfl|rfl <;> rcases hx with rfl|rfl <;> norm_num
  unfold versieraCurvature
  rw [hd, he, show (1:ℝ)+1/4=5/4 by norm_num,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 5)]
  have hp : Real.sqrt 4 = 2 := by norm_num
  rw [hp, div_pow, pow_succ (Real.sqrt 5) 2,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  field_simp <;> ring

-- M15v4|eq|409|93|eq:agnesi-radius|-|eq409|The radius is the reciprocal of graph curvature for both signs at x = plus or minus one.
theorem eq409 (s x : ℝ) (hs : s = 1 ∨ s = -1) (hx : x = 1 ∨ x = -1) :
    (versieraCurvature s x)⁻¹ = 5 * Real.sqrt 5 / 4 := by
  rw [eq408 s x hs hx, inv_div]

end Versiera

end Manuscript15.ReviewV4

#print axioms Manuscript15.ReviewV4.eq135
#print axioms Manuscript15.ReviewV4.eq136
#print axioms Manuscript15.ReviewV4.eq140
#print axioms Manuscript15.ReviewV4.eq355
#print axioms Manuscript15.ReviewV4.eq353
#print axioms Manuscript15.ReviewV4.eq354
#print axioms Manuscript15.ReviewV4.thm7_18
#print axioms Manuscript15.ReviewV4.eq396
#print axioms Manuscript15.ReviewV4.eq397
#print axioms Manuscript15.ReviewV4.eq398
#print axioms Manuscript15.ReviewV4.eq399
#print axioms Manuscript15.ReviewV4.eq400
#print axioms Manuscript15.ReviewV4.prop7_30
#print axioms Manuscript15.ReviewV4.eq401
#print axioms Manuscript15.ReviewV4.eq403
#print axioms Manuscript15.ReviewV4.eq404
#print axioms Manuscript15.ReviewV4.eq405
#print axioms Manuscript15.ReviewV4.prop7_31
#print axioms Manuscript15.ReviewV4.eq406
#print axioms Manuscript15.ReviewV4.eq411
#print axioms Manuscript15.ReviewV4.eq412
#print axioms Manuscript15.ReviewV4.eq408
#print axioms Manuscript15.ReviewV4.eq409

/-! M15 v4, §§9–10. 15.tex SHA-256
8be5e698ac3ab7d17e134b993047950b11daf097c2c7d60f0762ab56b07d4a05
 The physical full displacement is the stated AOP
normalization. The scalar Pitman–Stanley data below are the previously
derived closed forms. Neither use re-proves their geometric origin. -/
noncomputable section
namespace Manuscript15.ReviewV4
set_option maxHeartbeats 800000
open Real Filter Topology

section Dimension
open M12.ModularImaginaryLength

-- M15v4|eq|486|109|eq:modular-full-displacement|-|eq486|Specialize the full AOP displacement to six dimensions with C_M expanded.
theorem eq486 : ell = Complex.I * (π : ℂ) * (Real.sqrt (5/2) : ℂ) :=
  ell_six

-- M15v4|eq|487|109|eq:modular-displacement-square|-|eq487|Both equalities use the complex square, not the squared modulus.
theorem eq487 : (ell / (π : ℂ))^2 = z0^2 + z1^2 ∧ z0^2 + z1^2 = -(5/2 : ℂ) := by
  refine ⟨?_, modular_pair_square⟩
  rw [div_pow, ell_square]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]

def halfAOP (D : ℝ) : ℂ := aopLength D / ((2 : ℝ) : ℂ)

private theorem halfAOPNorm (D : ℝ) :
    ‖halfAOP D‖ = π * Real.sqrt (2*(D-1)/(D-2)) / 2 := by
  simp only [halfAOP, aopLength, norm_div, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    one_mul]

-- M15v4|eq|505|112|eq:ridge-flat-dimensional|-|eq505|Positive imaginary orientation and the half-length of the stated full displacement for every real D greater than two.
theorem eq505 (D : ℝ) (hD : 2 < D) :
    halfAOP D = Complex.I * (π : ℂ) *
      (Real.sqrt ((D-1)/(2*(D-2))) : ℂ) ∧ 0 < (halfAOP D).im := by
  have h1 : 0 < D-1 := by linarith
  have h2 : 0 < D-2 := by linarith
  have h : Real.sqrt ((D-1)/(2*(D-2))) = Real.sqrt (2*(D-1)/(D-2)) / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [h2.ne'] <;> ring
  have he : halfAOP D = Complex.I * (π : ℂ) *
      (Real.sqrt ((D-1)/(2*(D-2))) : ℂ) := by
    rw [h, Complex.ofReal_div, halfAOP, aopLength, mul_div_assoc]
  refine ⟨he, ?_⟩
  rw [he]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, zero_add,
    one_mul, add_zero, sub_zero]
  positivity

-- M15v4|eq|508|113|eq:ridge-flat-dimensional-gap|-|eq508|Exact squared norm before taking the dimensional infimum.
theorem eq508 (D : ℝ) (hD : 2 < D) :
    ‖halfAOP D‖^2 = π^2/2 + π^2/(2*(D-2)) := by
  have h1 : 0 < D-1 := by linarith
  have h2 : 0 < D-2 := by linarith
  rw [halfAOPNorm, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [h2.ne'] <;> ring

private theorem halfAOPStrict : StrictAntiOn (fun D => ‖halfAOP D‖) (Set.Ioi 2) := by
  intro D hD E _ hDE
  have hd : 2 < D := hD
  have hl := CircuitActionReduction.dim_factor_strict_decrease D E hd hDE
  have hp : 0 < CircuitActionReduction.dimFactor E :=
    lt_trans (by norm_num : (0:ℝ)<2)
      (CircuitActionReduction.dim_factor_above_two E (hd.trans hDE))
  have hs := Real.sqrt_lt_sqrt hp.le hl
  change ‖halfAOP E‖ < ‖halfAOP D‖
  rw [halfAOPNorm, halfAOPNorm]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs Real.pi_pos) (by norm_num)

private theorem halfAOPFloorSq : (π / Real.sqrt 2)^2 = π^2/2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem halfAOPAbove (D : ℝ) (hD : 2 < D) :
    π / Real.sqrt 2 < ‖halfAOP D‖ := by
  apply (sq_lt_sq₀ (by positivity : 0 ≤ π / Real.sqrt 2) (norm_nonneg _)).mp
  rw [halfAOPFloorSq, eq508 D hD]
  have h : 0 < D-2 := by linarith
  exact lt_add_of_pos_right _ (by positivity)

-- An integer witness also proves sharpness if only integral dimensions are allowed.
private theorem halfAOPApproach (y : ℝ) (hy : π / Real.sqrt 2 < y) :
    ∃ n : ℕ, 2 < (n : ℝ) ∧ ‖halfAOP n‖ < y := by
  have hy0 : 0 < y := lt_trans (by positivity) hy
  have hy2 := (sq_lt_sq₀ (by positivity : 0 ≤ π / Real.sqrt 2) hy0.le).mpr hy
  rw [halfAOPFloorSq] at hy2
  let δ := y^2 - π^2/2
  have hδ : 0 < δ := sub_pos.mpr hy2
  obtain ⟨n, hn⟩ := exists_nat_gt (2 + π^2/(2*δ))
  have h2 : 2 < (n:ℝ) := lt_trans (lt_add_of_pos_right _ (by positivity)) hn
  have h3 : 0 < (n:ℝ)-2 := by linarith
  have h4 : π^2/(2*δ) < (n:ℝ)-2 := by linarith
  have h5 : π^2/(2*((n:ℝ)-2)) < δ := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*((n:ℝ)-2))).2
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*δ)).mp h4]
  refine ⟨n,h2,(sq_lt_sq₀ (norm_nonneg _) hy0.le).mp ?_⟩
  rw [eq508 _ h2]
  dsimp [δ] at h5
  linarith

-- M15v4|eq|506|112|eq:ridge-flat-dimensional-infimum|-|eq506|The same greatest lower bound holds for real and integral dimensions. The final identity is in the complex plane.
theorem eq506 :
    IsGLB ((fun D => ‖halfAOP D‖) '' Set.Ioi 2) (π / Real.sqrt 2) ∧
    IsGLB ((fun n : ℕ => ‖halfAOP n‖) '' {n : ℕ | 2 < (n:ℝ)}) (π / Real.sqrt 2) ∧
    ((π / Real.sqrt 2 : ℝ) : ℂ) = -Complex.I * (π : ℂ) * z0 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact (halfAOPAbove D hD).le
  · intro y hy
    by_contra! h
    obtain ⟨n,hn,hl⟩ := halfAOPApproach y h
    exact hl.not_ge (hy ⟨(n:ℝ),hn,rfl⟩)
  · rintro _ ⟨n,hn,rfl⟩
    exact (halfAOPAbove n hn).le
  · intro y hy
    by_contra! h
    obtain ⟨n,hn,hl⟩ := halfAOPApproach y h
    exact hl.not_ge (hy ⟨n,hn,rfl⟩)
  · rw [Complex.ofReal_div, z0, ← mul_div_assoc]
    congr 1
    calc
      (π : ℂ) = -Complex.I^2 * (π : ℂ) := by rw [Complex.I_sq]; ring
      _ = -Complex.I * (π : ℂ) * Complex.I := by ring

-- M15v4|eq|507|113|eq:ridge-flat-dimensional-lipschitz|-|eq507|Insert the GLB from (506) and the positive radical values L₁ and L₀.
theorem eq507 : (π / Real.sqrt 2) / ‖halfAOP 6‖ = 2 / Real.sqrt 5 := by
  have h : (π / Real.sqrt 2 / ‖halfAOP 6‖)^2 = (2 / Real.sqrt 5)^2 := by
    rw [div_pow, halfAOPFloorSq, eq508 6 (by norm_num), div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    rw [show π^2/2 + π^2/(2*((6:ℝ)-2)) = (5/8)*π^2 by ring]
    have hp := Real.pi_ne_zero
    field_simp [hp] <;> ring
  have h0 : 0 ≤ π / Real.sqrt 2 / ‖halfAOP 6‖ := by positivity
  have h1 : 0 ≤ 2 / Real.sqrt 5 := by positivity
  exact (sq_eq_sq₀ h0 h1).mp h

-- M15v4|result|9.6|112|cor:ridge-flat-dimensional-infimum|-|dimensionalMinimum|Start from the full AOP length and z₀. Both strict monotonicity and nonattainment are proved. L₀ is expanded via the stated disk constant.
theorem dimensionalMinimum :
    (∀ D : ℝ, 2 < D → halfAOP D = Complex.I * (π : ℂ) *
      (Real.sqrt ((D-1)/(2*(D-2))) : ℂ) ∧ 0 < (halfAOP D).im) ∧
    StrictAntiOn (fun D => ‖halfAOP D‖) (Set.Ioi 2) ∧
    (∀ D : ℝ, 2 < D → π / Real.sqrt 2 < ‖halfAOP D‖) ∧
    IsGLB ((fun D => ‖halfAOP D‖) '' Set.Ioi 2) (π / Real.sqrt 2) ∧
    ((π / Real.sqrt 2 : ℝ) : ℂ) = -Complex.I * (π : ℂ) * z0 ∧
    (π / Real.sqrt 2) / ‖halfAOP 6‖ = 2 / Real.sqrt 5 :=
  ⟨eq505, halfAOPStrict, halfAOPAbove, eq506.1, eq506.2.2, eq507⟩

end Dimension

section Toroidal
open Manuscript15.ToroidalPhase

/-- In the real positive external frame, every external component carries
the same lifted phase from the determinant factor in (518). -/
def ksTotal (D : ℕ) {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  P Finset.univ θ + ∑ _i : Fin D, |-(S Finset.univ θ) / ((D:ℝ)-2)|

-- M15v4|eq|522|118|eq:ks-full-phase-domain|-|eq522|Expand the full lifted KS sum including all D repeated external phases from (518).
theorem eq522 (D : ℕ) (hD : 2 < D) {N : ℕ} (θ : Fin N → ℝ) :
    ksTotal D θ < π ↔
      P Finset.univ θ + (D:ℝ)/((D:ℝ)-2) * |S Finset.univ θ| < π := by
  have hd : (2:ℝ) < D := by exact_mod_cast hD
  have h : ksTotal D θ = fullPhase Finset.univ θ D := by
    unfold ksTotal fullPhase
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      abs_div, abs_neg, abs_of_pos (sub_pos.mpr hd)]
    ring
  rw [h] <;> rfl

-- M15v4|eq|523|118|eq:ks-full-distance-bound|-|eq523|Strict upper bound on the square root of (513) under the full external and internal phase condition.
theorem eq523 (D : ℕ) (hD : 2 < D) {N : ℕ} (θ : Fin N → ℝ)
    (h : ksTotal D θ < π) : Real.sqrt (distSq Finset.univ θ D) < π/2 :=
  strict_full_bound _ _ _ (by exact_mod_cast hD) ((eq522 D hD θ).mp h)

-- M15v4|eq|524|118|eq:ks-phase-square-bound|-|eq524|Finite lifted phases, with P the absolute sum and S the signed sum.
theorem eq524 {N : ℕ} (θ : Fin N → ℝ) :
    (∑ i, θ i ^ 2) ≤ ((P Finset.univ θ)^2 + (S Finset.univ θ)^2)/2 :=
  sign_square_bound _ θ

-- M15v4|eq|525|118|eq:ks-distance-square-bound|-|eq525|Insert the signed phase estimate in the real nonnegative squared displacement.
theorem eq525 (D : ℝ) (hD : 2 < D) {N : ℕ} (θ : Fin N → ℝ) :
    distSq Finset.univ θ D ≤
      ((P Finset.univ θ)^2 + D/(D-2) * (S Finset.univ θ)^2)/4 :=
  distance_square_bound _ θ D hD

private theorem ksSharpAt (D : ℕ) (hD : 2 < D) (n : ℕ) (b : ℝ) (hb : b < π/2) :
    ∃ θ : Fin (n+2) → ℝ, ksTotal D θ < π ∧ b < Real.sqrt (distSq Finset.univ θ D) := by
  obtain ⟨t,ht,ht'⟩ := ray_sharp D b hb
  rw [(opposite_ray D t).1] at ht
  rw [(opposite_ray D t).2] at ht'
  let θ : Fin (n+2) → ℝ := Fin.cons t (Fin.cons (-t) (fun _ : Fin n => (0:ℝ)))
  have hs : S Finset.univ θ = 0 := by
    simp [S,θ,Fin.sum_univ_succ]
  have hp : P Finset.univ θ = 2*|t| := by
    simp [P,θ,Fin.sum_univ_succ,abs_neg,two_mul]
  have hq : Q Finset.univ θ = t^2 + t^2 := by
    simp [Q,θ,Fin.sum_univ_succ]
  refine ⟨θ, (eq522 D hD θ).mpr ?_, ?_⟩
  · simpa only [hp,hs,abs_zero,mul_zero,add_zero] using ht
  · have hd : distSq Finset.univ θ D = t^2 := by
      unfold distSq
      rw [hq,hs]
      simp <;> ring
    rw [hd]
    exact ht'

-- M15v4|result|9.10|117|thm:ks-full-distance|-|sharpToroidalDistance|Diagonal lifted-phase model of (513),(518). The KS condition sums all external and internal phases. Opposite phases padded with zeros give sharpness in every N at least two.
theorem sharpToroidalDistance (D N : ℕ) (hD : 2 < D) (hN : 2 ≤ N) :
    (∀ θ : Fin N → ℝ, ksTotal D θ < π ↔ fullPhase Finset.univ θ D < π) ∧
    (∀ θ : Fin N → ℝ, ksTotal D θ < π → Real.sqrt (distSq Finset.univ θ D) < π/2) ∧
    (∀ b : ℝ, b < π/2 → ∃ θ : Fin N → ℝ,
      ksTotal D θ < π ∧ b < Real.sqrt (distSq Finset.univ θ D)) := by
  refine ⟨fun θ => eq522 D hD θ, fun θ => eq523 D hD θ, ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, N = n+2 := ⟨N-2, by omega⟩
  exact ksSharpAt D hD n

end Toroidal

section EB
open Manuscript15.EBJacobiCubical

def psLogCurvatureZero (l : ℕ) : ℝ :=
  -deriv (deriv (fun t => Real.log (reducedVolume (l+1) t))) 0 / (l:ℝ)

-- M15v4|eq|616|138|eq:eb-ps-curvature-link|-|eq616|Use invariant (595) and differentiate the analytic reduced volume of order l+1 twice at zero.
theorem eq616 (a m : ℝ) (l : ℕ) (hl : 1 ≤ l) :
    EBDilogarithm.invariant a m l = a^2 + m^2 * psLogCurvatureZero l := by
  have h : psLogCurvatureZero l = 1 / ((l:ℝ)+1)^2 := by
    simpa [psLogCurvatureZero] using log_curvature (l+1) (by omega) 0 (by norm_num)
  rw [h, EBDilogarithm.invariant, mul_one_div]

-- M15v4|eq|617|138|eq:eb-ps-volume-link|-|eq617|The volume polynomial used here is the explicit Pitman–Stanley specialization from section 6.
theorem eq617 (a m : ℝ) (l : ℕ) (hl : 1 ≤ l) :
    EBDilogarithm.invariant a m l =
      a^2 + m^2 * ((l.factorial:ℝ) * EBJacobiCubical.volume l 1 / ((l:ℝ)+1)^(l+1)) := by
  rw [volume_inverse_link l hl, EBDilogarithm.invariant, mul_one_div]

-- M15v4|eq|618|138|eq:eb-ps-variance-link|-|eq618|Use the exact earlier formula for Var(J_l), restricted to l at least two.
theorem eq618 (a m : ℝ) (l : ℕ) (hl : 2 ≤ l) :
    EBDilogarithm.invariant a m l =
      a^2 + m^2 * (EBJacobiCubical.variance l / ((l:ℝ)*((l:ℝ)-1))) := by
  rw [variance_inverse_link l (by exact_mod_cast hl), EBDilogarithm.invariant, mul_one_div]

-- M15v4|result|9.22|138|cor:eb-ps-representation|-|inverseVolumeIdentities|The three simultaneous scalar representations substitute (595) and the explicit earlier volume and parking variance formulas. No claim about the derivations of these inputs.
theorem inverseVolumeIdentities (a m : ℝ) (l : ℕ) (hl : 1 ≤ l) :
    EBDilogarithm.invariant a m l = a^2 + m^2 * psLogCurvatureZero l ∧
    EBDilogarithm.invariant a m l =
      a^2 + m^2 * ((l.factorial:ℝ) * EBJacobiCubical.volume l 1 / ((l:ℝ)+1)^(l+1)) ∧
    (2 ≤ l → EBDilogarithm.invariant a m l =
      a^2 + m^2 * (EBJacobiCubical.variance l / ((l:ℝ)*((l:ℝ)-1)))) :=
  ⟨eq616 a m l hl, eq617 a m l hl, eq618 a m l⟩

-- M15v4|eq|622|139|eq:eb-inverse-atom|-|eq622|Real one-sided Abel limit of the actual moment power series from (621).
theorem eq622 (a m : ℝ) :
    Tendsto (fun z => (1-z) * EBDilogarithm.resolvent a m z)
      (𝓝[<] (1:ℝ)) (𝓝 (a^2)) :=
  EBDilogarithm.atom_limit a m

-- M15v4|eq|623|139|eq:eb-inverse-continuous|-|eq623|Remove the pole and apply the exact Basel normalization to recover the squared mass.
theorem eq623 (a m : ℝ) :
    Tendsto (fun z => 6/(π^2-6) * (EBDilogarithm.resolvent a m z - a^2/(1-z)))
      (𝓝[<] (1:ℝ)) (𝓝 (m^2)) :=
  EBDilogarithm.mass_recovery_limit a m

-- M15v4|eq|625|139|eq:eb-hankel-split|-|eq625|Equality of full (N+1)-square matrices from (595),(624). Positive definiteness and inversion are separate.
theorem eq625 (a m : ℝ) (N : ℕ) :
    (fun i j : Fin (N+1) => EBDilogarithm.invariant a m (i.val+j.val+1)) =
    (fun i j : Fin (N+1) => a^2 * (1:ℝ) * 1 +
      m^2 * (1 / ((i.val:ℝ)+(j.val:ℝ)+2)^2)) := by
  funext i j
  simp only [EBDilogarithm.invariant,Nat.cast_add,Nat.cast_one,mul_one,mul_one_div]
  rw [show (i.val:ℝ) + j.val + 1 + 1 = (i.val:ℝ) + j.val + 2 by ring]

-- M15v4|eq|644|144|eq:eb-complex-ks-strip|-|eq644|The strict KS strip is equivalent to a uniform positive margin over the whole lifted radial coordinate.
theorem eq644 (μ : ℂ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ x, 4 * |μ.im| * EBPhaseStrip.psi x ≤ π-ε) ↔ |μ.im| < 1/8 :=
  EBPhaseStrip.ks_strip μ.im

-- M15v4|eq|645|145|eq:eb-complex-maxwell-strip|-|eq645|The corresponding Maxwell phase margin has twice the KS width.
theorem eq645 (μ : ℂ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ x, 2 * |μ.im| * EBPhaseStrip.psi x ≤ π-ε) ↔ |μ.im| < 1/4 :=
  EBPhaseStrip.maxwell_strip μ.im

end EB

section Profiles

-- M15v4|eq|677|157|eq:ew-h1|-|eq677|First Eulerian member with the continuous value W(0)=1.
theorem eq677 (u : ℝ) : EWGlobalGeometry.h 1 u = Real.cosh u :=
  EWGlobalGeometry.first_profile u

-- M15v4|eq|678|157|eq:ew-h2|-|eq678|The formula is given away from zero together with its actual throat value.
theorem eq678 (u : ℝ) :
    EWGlobalGeometry.h 2 u =
      if u = 0 then 1 else 1 + 8*(Real.sinh (u/2))^4/u^2 := by
  by_cases h : u = 0
  · subst u
    simp [EWGlobalGeometry.throat]
  · rw [if_neg h, EWGlobalGeometry.h, EWGlobalGeometry.weight, if_neg h,
      show (2 : ℕ) * 2 = 4 by rfl, div_pow]
    field_simp [h] <;> ring

-- M15v4|eq|679|157|eq:ew-h3|-|eq679|Third profile including its removable value at zero.
theorem eq679 (u : ℝ) :
    EWGlobalGeometry.h 3 u =
      if u = 0 then 1 else 1 + 32*(Real.sinh (u/2))^6/u^4 := by
  by_cases h : u = 0
  · subst u
    simp [EWGlobalGeometry.throat]
  · rw [if_neg h, EWGlobalGeometry.h, EWGlobalGeometry.weight, if_neg h,
      show (2 : ℕ) * 3 = 6 by rfl, div_pow]
    field_simp [h] <;> ring

-- M15v4|eq|696|159|eq:ew-curv-a|-|eq696|Substitute (672),(683) with positive profile and strictly positive second axial derivative.
theorem eq696 (a h p q : ℝ) (ha : 0 < a) (hh : 0 < h) (hq : 0 < q) :
    0 < (q / (a*(1+p^2)^2)) / (a*h) :=
  EWRadialDifferential.radial_potential_pos a h p q ha hh hq

-- M15v4|eq|697|159|eq:ew-curv-b|-|eq697|Strict angular curvature positivity using the exact proper slope in (682).
theorem eq697 (a h p : ℝ) (ha : 0 < a) (hh : 0 < h) :
    0 < (1 - EWGlobalGeometry.properSlope p ^ 2) / (a*h)^2 := by
  rw [EWGlobalGeometry.slope_square]
  positivity

-- M15v4|eq|731|166|eq:ew-inverse-c|-|eq731|Angular curvature from the proper slope, valid also for the inverse-law profile.
theorem eq731 (a h p : ℝ) :
    (1 - EWGlobalGeometry.properSlope p ^ 2) / (a*h)^2 =
      1 / (a^2*h^2*(1+p^2)) := by
  rw [EWGlobalGeometry.slope_square, div_div, mul_pow, mul_comm (1+p^2)]

-- M15v4|eq|700|160|eq:ew-angular-ricci|-|eq700|Subtract the radial term in the same proper coordinate with p=h' and q=h''.
theorem eq700 (a h p q : ℝ) (ha : 0 < a) (hh : 0 < h) :
    (1 - EWGlobalGeometry.properSlope p ^ 2)/(a*h)^2 -
      q/(a*(1+p^2)^2)/(a*h) = (1+p^2-h*q)/(a^2*h^2*(1+p^2)^2) := by
  rw [eq731]
  simpa only [mul_pow] using EWRadialDifferential.curvature_quotient a h p q ha hh

-- M15v4|eq|701|160|eq:ew-invariant-a|-|eq701|Use the explicit scalar curvature at the throat from (707).
theorem eq701 (a : ℝ) (ha : 0 < a) :
    a = Real.sqrt (-2 / EWIntrinsicJets.scalar0 a) :=
  (EWIntrinsicJets.scale_recovery a ha).symm

-- M15v4|eq|702|160|eq:ew-invariant-j|-|eq702|Use the two explicit throat jets (707),(708) to recover every order.
theorem eq702 (a n : ℝ) (ha : 0 < a) :
    n = 3 - EWIntrinsicJets.box0 a n / (EWIntrinsicJets.scalar0 a)^2 :=
  (EWIntrinsicJets.order_recovery a n ha).symm

-- M15v4|eq|729|166|eq:ew-inverse-variance|-|eq729|The scalar jet for the general law uses order 12v, with v its variance.
theorem eq729 (a v : ℝ) (ha : 0 < a) :
    v = (3 - EWIntrinsicJets.box0 a (12*v) / (EWIntrinsicJets.scalar0 a)^2)/12 :=
  (EWIntrinsicJets.variance_recovery a v ha).symm

-- M15v4|eq|734|167|eq:ew-inverse-mgf|-|eq734|Write R(l(u)) as a times (728). The MGF is nonnegative on the stated real axis and the formula is for nonzero u.
theorem eq734 (a u F : ℝ) (ha : 0 < a) (hu : u ≠ 0) (hF : 0 ≤ F) :
    F = Real.sqrt (2*(a*EWInverseLaw.profile u F-a)/(a*u^2)) := by
  have he : 2*(a*EWInverseLaw.profile u F-a)/(a*u^2) =
      2*(EWInverseLaw.profile u F-1)/u^2 := by
    field_simp [ha.ne',hu] <;> ring
  rw [he, EWInverseLaw.recover_generator u F hu hF]

private theorem firstAngularDerivative (L : ℝ) (R p : ℝ → ℝ)
    (hR : ∀ x, HasDerivAt R (p x) x) (hpos : ∀ x, 0 < R x) (x : ℝ) :
    HasDerivAt (fun y => L / (R y)^2) ((-2*L)*p x/(R x)^3) x := by
  have hh := (hasDerivAt_const x L).div ((hR x).pow 2) (pow_ne_zero 2 (hpos x).ne')
  convert hh using 1 <;> norm_num <;> field_simp [(hpos x).ne'] <;> ring

-- M15v4|eq|799|181|eq:ew-maxwell-curvature|-|eq799|Differentiate the actual Maxwell potential twice with R(0),R'(0),R''(0) from (705). The result also holds for the zero angular coefficient.
theorem eq799 (a L : ℝ) (ha : 0 < a) (R p : ℝ → ℝ)
    (hR : ∀ x, HasDerivAt R (p x) x) (hpos : ∀ x, 0 < R x)
    (h0 : R 0 = a) (h1 : p 0 = 0) (h2 : HasDerivAt p (1/a) 0) :
    HasDerivAt (deriv (fun y => L / (R y)^2)) (-2*L/a^4) 0 := by
  have he : deriv (fun y => L / (R y)^2) = fun x => (-2*L)*p x/(R x)^3 :=
    funext fun x => (firstAngularDerivative L R p hR hpos x).deriv
  rw [he]
  have hh := (h2.const_mul (-2*L)).div ((hR 0).pow 3) (pow_ne_zero 3 (hpos 0).ne')
  convert hh using 1 <;> norm_num [h0,h1] <;> field_simp [ha.ne'] <;> ring

-- M15v4|eq|798|181|eq:ew-angular-transition|-|eq798|Combine the radius jet (705) with the radial potential curvature (738), using n=12v. L denotes l(l+1).
theorem eq798 (a n L : ℝ) (ha : 0 < a) (R p V : ℝ → ℝ)
    (hR : ∀ x, HasDerivAt R (p x) x) (hpos : ∀ x, 0 < R x)
    (h0 : R 0 = a) (h1 : p 0 = 0) (h2 : HasDerivAt p (1/a) 0)
    (hV : Differentiable ℝ V) (hV2 : HasDerivAt (deriv V) ((n-5)/a^4) 0) :
    deriv (deriv (fun y => L / (R y)^2 + V y)) 0 = (n-5-2*L)/a^4 := by
  have he : deriv (fun y => L / (R y)^2 + V y) =
      fun x => deriv (fun y => L / (R y)^2) x + deriv V x := by
    funext x
    exact deriv_add (firstAngularDerivative L R p hR hpos x).differentiableAt (hV x)
  rw [he]
  exact ((eq799 a L ha R p hR hpos h0 h1 h2).add hV2).deriv.trans (by ring)

-- M15v4|eq|818|186|eq:ew-st-K|-|eq818|Radial equation solved for the Jordan kinetic coefficient at a positive scale.
theorem eq818 (a F V F₂ K : ℝ) (ha : 0 < a)
    (hrad : -2*F*V = K/a^2 + F₂) :
    K = -a^2*(2*F*V + F₂) := by
  field_simp [ha.ne'] at hrad
  linarith

-- M15v4|eq|819|186|eq:ew-st-U|-|eq819|Recover the unique potential from the radial, angular and time equations. r denotes R'/R.
theorem eq819 (a F V K r F₁ F₂ kin pot : ℝ) (ha : 0 < a)
    (hang : F*(K-V)=r*F₁) (hrad : -2*F*V=kin/a^2+F₂)
    (htime : F*(K-2*V)=kin/(2*a^2)+pot+F₂+2*r*F₁) :
    pot = -(F₂+2*r*F₁)/2 :=
  (EWScalarTensor.reconstruction_unique a F V K r F₁ F₂ kin pot ha.ne' hang hrad htime).2

-- M15v4|eq|823|187|eq:ew-st-time|-|eq823|For the reconstructed coefficients (818),(819) the angular equation implies the time equation, with the radial box expanded.
theorem eq823 (a F V K r F₁ F₂ : ℝ) (ha : 0 < a)
    (hang : F*(K-V)=r*F₁) :
    F*(K-2*V) = (-a^2*(2*F*V+F₂))/(2*a^2) + (-(F₂+2*r*F₁)/2) + F₂ + 2*r*F₁ :=
  (EWScalarTensor.reconstruction_equations a F V K r F₁ F₂ ha.ne' hang).2

-- M15v4|eq|826|188|eq:ew-st-E-D|-|eq826|Expand the normalized kinetic term using F'=DF and F''=(D'+D²)F with F positive as in (817).
theorem eq826 (a F V D D₁ : ℝ) (hF : 0 < F) :
    (-a^2*(2*F*V+(D₁+D^2)*F))/F + 3/2*(a*D)^2 = a^2*(-2*V-D₁+D^2/2) :=
  EWScalarTensor.einstein_kinetic a F V D D₁ hF.ne'

-- M15v4|eq|824|187|eq:ew-st-threshold|-|eq824|Insert (822) into (826) at zero and use the l=0 value of (798) for the second derivative of the radial potential.
theorem eq824 (a n : ℝ) (ha : 0 < a) :
    a^2*(-2*(1/a^2)- (-(n-1)/(2*a^2))) = a^4/2*EWIntrinsicJets.radial2 a n ∧
    a^4/2*EWIntrinsicJets.radial2 a n = (n-5)/2 := by
  have h := EWScalarTensor.throat_threshold a n ha.ne'
  exact ⟨h, h.symm.trans (EWScalarTensor.threshold_value a n ha.ne')⟩

end Profiles
end Manuscript15.ReviewV4
end

#print axioms Manuscript15.ReviewV4.eq486
#print axioms Manuscript15.ReviewV4.eq487
#print axioms Manuscript15.ReviewV4.eq505
#print axioms Manuscript15.ReviewV4.eq508
#print axioms Manuscript15.ReviewV4.eq506
#print axioms Manuscript15.ReviewV4.eq507
#print axioms Manuscript15.ReviewV4.dimensionalMinimum
#print axioms Manuscript15.ReviewV4.eq522
#print axioms Manuscript15.ReviewV4.eq523
#print axioms Manuscript15.ReviewV4.eq524
#print axioms Manuscript15.ReviewV4.eq525
#print axioms Manuscript15.ReviewV4.sharpToroidalDistance
#print axioms Manuscript15.ReviewV4.eq616
#print axioms Manuscript15.ReviewV4.eq617
#print axioms Manuscript15.ReviewV4.eq618
#print axioms Manuscript15.ReviewV4.inverseVolumeIdentities
#print axioms Manuscript15.ReviewV4.eq622
#print axioms Manuscript15.ReviewV4.eq623
#print axioms Manuscript15.ReviewV4.eq625
#print axioms Manuscript15.ReviewV4.eq644
#print axioms Manuscript15.ReviewV4.eq645
#print axioms Manuscript15.ReviewV4.eq677
#print axioms Manuscript15.ReviewV4.eq678
#print axioms Manuscript15.ReviewV4.eq679
#print axioms Manuscript15.ReviewV4.eq696
#print axioms Manuscript15.ReviewV4.eq697
#print axioms Manuscript15.ReviewV4.eq731
#print axioms Manuscript15.ReviewV4.eq700
#print axioms Manuscript15.ReviewV4.eq701
#print axioms Manuscript15.ReviewV4.eq702
#print axioms Manuscript15.ReviewV4.eq729
#print axioms Manuscript15.ReviewV4.eq734
#print axioms Manuscript15.ReviewV4.eq799
#print axioms Manuscript15.ReviewV4.eq798
#print axioms Manuscript15.ReviewV4.eq818
#print axioms Manuscript15.ReviewV4.eq819
#print axioms Manuscript15.ReviewV4.eq823
#print axioms Manuscript15.ReviewV4.eq826
#print axioms Manuscript15.ReviewV4.eq824


/- Order-uniform analytic implication for a fixed truncation.
   The bound C in the hypothesis is unchanged in the conclusion.
   For each n we can use the periodic inverse with its scale parameter
   C * n^20 / n^K. No convergence of an infinite formal series is used. -/
namespace Manuscript15.ReviewV4.Residual
open Finset Multiplier
set_option maxHeartbeats 2000000

theorem residualAnyOrder (K : ℕ) (T n C : ℝ) (P E V : ℝ → ℝ)
    (hT : 0 < T) (hn : 0 < n) (hC : 0 ≤ C) (hlarge : 8*C ≤ n^(K+2))
    (hP : Continuous P) (hE : Continuous E) (hper : P 0 = P T)
    (hlo : ∀ t ∈ Set.Icc 0 T, n/2 ≤ P t)
    (hres : ∀ t ∈ Set.Icc 0 T, |E t| ≤ C/n^K)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (V t - P t ^ 2 + E t) t) :
    ∃ (M : Module.End ℝ (ℝ × ℝ)) (μ b : ℝ),
      Propagates V T M ∧ (∀ N, Propagates V T N → N = M) ∧
      Module.End.HasEigenvector M μ (1,b) ∧
      1 < μ ∧ |Real.log μ - ∫ t in (0:ℝ)..T, P t| ≤ 2*C*T/n^(K+1) := by
  let B := C * n^20 / n^K
  have hb : 0 ≤ B := by unfold B; positivity
  have hl : 8*B ≤ n^22 := by
    unfold B
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hn K), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hlarge (pow_nonneg hn.le 20)).trans_eq ?_
    rw [pow_add n K 2]
    ring
  have hr : B/n^20 = C/n^K := by
    unfold B
    field_simp <;> ring
  have he : 2*B*T/n^21 = 2*C*T/n^(K+1) := by
    unfold B
    rw [pow_succ n K]
    field_simp <;> ring
  rw [← he]
  exact residualToFloquet T n B P E V hT hn hb hl hP hE hper hlo
    (fun t ht => by rw [hr]; exact hres t ht) hd

theorem recurrenceAnyOrder (K : ℕ) (T n B R : ℝ) (p d v : ℝ → ℕ → ℝ) (V : ℝ → ℝ)
    (hT : 0 < T) (hn : 1 ≤ n) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hlarge : 8*(B+R) ≤ n^(K+2))
    (hp : ∀ i, Continuous (fun t => p t i)) (hd : ∀ i, Continuous (fun t => d t i))
    (hc : Continuous V) (hper : p 0 = p T)
    (hD : ∀ t ∈ Set.Icc 0 T, ∀ i, HasDerivAt (fun s => p s i) (d t i) t)
    (hv : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ range K, v t k = coeff K (p t) (d t) k)
    (hsize : ∀ t ∈ Set.Icc 0 T, 2*size K (p t) ≤ n^2)
    (hsum : ∀ t ∈ Set.Icc 0 T, size K (d t) + (size K (p t))^2 ≤ B)
    (hV : ∀ t ∈ Set.Icc 0 T, |n^2 + series K (v t) (1/n) - V t| ≤ R/n^K) :
    ∃ (M : Module.End ℝ (ℝ × ℝ)) (μ b : ℝ),
      Propagates V T M ∧ (∀ N, Propagates V T N → N = M) ∧
      Module.End.HasEigenvector M μ (1,b) ∧ 1 < μ ∧
      |Real.log μ - ∫ t in (0:ℝ)..T, n + (1/n)*series K (p t) (1/n)| ≤
        2*(B+R)*T/n^(K+1) := by
  let P := fun t => n + (1/n)*series K (p t) (1/n)
  let E := fun t => (1/n)*series K (d t) (1/n) + P t ^ 2 - V t
  have hP : Continuous P :=
    continuous_const.add (continuous_const.mul (series_cont K p (1/n) hp))
  have hP2 : Continuous (fun t => P t^2) := by fun_prop
  have hE : Continuous E := ((continuous_const.mul
    (series_cont K d (1/n) hd)).add hP2).sub hc
  refine residualAnyOrder K T n (B+R) P E V hT (by linarith) (add_nonneg hB hR)
    hlarge hP hE (by unfold P; rw [hper]) ?_ ?_ ?_
  · exact fun t ht => lower K n (p t) hn (hsize t ht)
  · exact fun t ht => physicalEstimate K n B R (V t) (p t) (d t) (v t) hn
      (hv t ht) (hsum t ht) (hV t ht)
  · intro t ht
    rw [show V t - P t^2 + E t = (1/n)*series K (d t) (1/n) by unfold E; ring]
    exact ((series_deriv K p d (1/n) t (hD t ht)).const_mul (1/n)).const_add n

end Manuscript15.ReviewV4.Residual
#print axioms Manuscript15.ReviewV4.Residual.residualAnyOrder
#print axioms Manuscript15.ReviewV4.Residual.recurrenceAnyOrder


/- The analytic recurrence starts at index zero. An index 2j represents
p_(2j+1), while 2j+1 represents p_(2j+2), including the factor H. -/
noncomputable section
namespace Manuscript15.ReviewV4.Joined
open MeasureTheory Manuscript15.PeriodicIntegralV4
open Manuscript15.ReviewV4.Multiplier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def p (o : Orbit) (t : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then alongOrbit o (riccatiTerms (i+1)) t
  else o.H t * alongOrbit o (riccatiTerms (i+1)) t

theorem pContinuous (o : Orbit) (i : ℕ) : Continuous (fun t => p o t i) := by
  have hh : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hc := orbitContinuous o (riccatiTerms (i+1))
  by_cases hi : i % 2 = 0
  · simp only [p, if_pos hi]
    exact hc
  · simp only [p, if_neg hi]
    exact hh.mul hc

theorem alongEndpoints (o : Orbit) (l : OrbitTerms) : alongOrbit o l 0 = alongOrbit o l o.T := by
  induction l with
  | nil => rfl
  | cons tr l ih =>
    obtain ⟨c,a,b⟩ := tr
    simp only [alongOrbit, mon, o.px, o.pz, ih]

theorem pEndpoints (o : Orbit) : p o 0 = p o o.T := by
  funext i
  unfold p
  rw [o.ph, alongEndpoints o (riccatiTerms (i+1))]

theorem pEvenIndex (o : Orbit) (t : ℝ) (j : ℕ) :
    p o t (2*j) = alongOrbit o (riccatiTerms (2*j+1)) t := by
  unfold p
  rw [if_pos (by omega : (2*j)%2 = 0)]

theorem pOddIndex (o : Orbit) (t : ℝ) (j : ℕ) :
    p o t (2*j+1) = o.H t * alongOrbit o (riccatiTerms (2*(j+1))) t := by
  unfold p
  rw [if_neg (by omega : (2*j+1)%2 ≠ 0), show 2*j+1+1 = 2*(j+1) by omega]

/-- Group the original finite sum two terms at a time before integration. -/
theorem seriesPairs (o : Orbit) (n : ℝ) (m : ℕ) (t : ℝ) :
    n + (1/n) * Residual.series (2*m) (p o t) (1/n) = partialRiccati o n m t := by
  have hs (k : ℕ) : Residual.series (k+1) (p o t) (1/n) =
      Residual.series k (p o t) (1/n) + p o t k * (1/n)^k :=
    Finset.sum_range_succ _ _
  have scale (k : ℕ) (c : ℝ) :
      (1/n) * (c * (1/n)^k) = (1/n^(k+1))*c := by
    rw [show 1/n^(k+1) = (1/n : ℝ)^(k+1) by rw [div_pow, one_pow], pow_succ]
    ring
  induction m with
  | zero => simp [Residual.series, partialRiccati]
  | succ j ih =>
    calc
      _ = n + (1/n) * Residual.series (2*j) (p o t) (1/n) +
          ((1/n) * (p o t (2*j) * (1/n)^(2*j)) +
           (1/n) * (p o t (2*j+1) * (1/n)^(2*j+1))) := by
        rw [show 2 * (j+1) = 2*j+1+1 by omega, hs (2*j+1), hs (2*j)]
        ring
      _ = partialRiccati o n (j+1) t := by
        rw [ih, scale (2*j), scale (2*j+1), pEvenIndex, pOddIndex,
          show 2*j+1+1 = 2*(j+1) by omega] <;> rfl

theorem seriesIntegral (o : Orbit) (n : ℝ) (m : ℕ)
    (hx : ∀ s ∈ Set.uIcc (0:ℝ) o.T, 0 < o.x s) :
    (∫ t in (0:ℝ)..o.T, n + (1/n)*Residual.series (2*m) (p o t) (1/n)) =
      n * o.T + ∑ j ∈ Finset.range m,
        (1 / n^(2*j+1)) * onMoments o (riccatiTerms (2*j+1)) := by
  have h : (fun t => n + (1/n)*Residual.series (2*m) (p o t) (1/n)) =
      partialRiccati o n m := funext (seriesPairs o n m)
  rw [h]
  exact partialIntegral o n m hx

/-- The ten odd coefficients are the actual moment rows of the orbit.
The derivative equations, coefficient recurrence and uniform bounds on
the potential and coefficients are explicit hypotheses. -/
theorem orbitFloquet20 (o : Orbit) (n B R : ℝ) (d v : ℝ → ℕ → ℝ) (V : ℝ → ℝ)
    (hx : ∀ s ∈ Set.uIcc (0:ℝ) o.T, 0 < o.x s)
    (hT : 0 < o.T) (hn : 1 ≤ n) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hlarge : 8*(B+R) ≤ n^22)
    (hd : ∀ i, Continuous (fun t => d t i)) (hc : Continuous V)
    (hD : ∀ t ∈ Set.Icc 0 o.T, ∀ i, HasDerivAt (fun s => p o s i) (d t i) t)
    (hv : ∀ t ∈ Set.Icc 0 o.T, ∀ k ∈ Finset.range 20,
      v t k = Residual.coeff 20 (p o t) (d t) k)
    (hsize : ∀ t ∈ Set.Icc 0 o.T, 2*Residual.size 20 (p o t) ≤ n^2)
    (hsum : ∀ t ∈ Set.Icc 0 o.T,
      Residual.size 20 (d t) + (Residual.size 20 (p o t))^2 ≤ B)
    (hV : ∀ t ∈ Set.Icc 0 o.T, |n^2 + Residual.series 20 (v t) (1/n) - V t| ≤ R/n^20) :
    ∃ (M : Module.End ℝ (ℝ × ℝ)) (μ b : ℝ),
      Propagates V o.T M ∧ (∀ N, Propagates V o.T N → N = M) ∧
      Module.End.HasEigenvector M μ (1,b) ∧ 1 < μ ∧
      |Real.log μ - (n * o.T + ∑ j ∈ Finset.range 10,
        (1 / n^(2*j+1)) * onMoments o (riccatiTerms (2*j+1)))| ≤
        2*(B+R)*o.T/n^21 := by
  obtain ⟨M, μ, b, hprop, huniq, heig, hμ, herr⟩ :=
    Residual.recurrenceToFloquet o.T n B R (p o) d v V hT hn hB hR hlarge
      (pContinuous o) hd hc (pEndpoints o) hD hv hsize hsum hV
  refine ⟨M, μ, b, hprop, huniq, heig, hμ, ?_⟩
  rw [← seriesIntegral o n 10 hx]
  exact herr

end Manuscript15.ReviewV4.Joined
end

#print axioms Manuscript15.ReviewV4.Joined.pContinuous
#print axioms Manuscript15.ReviewV4.Joined.alongEndpoints
#print axioms Manuscript15.ReviewV4.Joined.pEndpoints
#print axioms Manuscript15.ReviewV4.Joined.pEvenIndex
#print axioms Manuscript15.ReviewV4.Joined.pOddIndex
#print axioms Manuscript15.ReviewV4.Joined.seriesPairs
#print axioms Manuscript15.ReviewV4.Joined.seriesIntegral
#print axioms Manuscript15.ReviewV4.Joined.orbitFloquet20
