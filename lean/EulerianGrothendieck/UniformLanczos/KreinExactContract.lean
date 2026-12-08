import UniformLanczos.ActualComplexWeightedHilbert20261201
import EulerianGrothendieck.KreinBilateralJacobi20261127
import EulerianGrothendieck.KreinEditorialAlgebra

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open scoped InnerProductSpace
open Set Filter
open M12BilateralJacobi
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
namespace UniformLanczos.KreinExactContract

def exponential (A : Op) (t : ℝ) : Op :=
  NormedSpace.exp ℂ ((t : ℂ) • A)
def symmetry (u : Bonds) (t : ℝ) : Op := exponential (J u) (2*t)*S0
def metric (u : Bonds) (t : ℝ) : Op := S0*symmetry u t
def tangent (A : Op) : Op := 2*A*S0
def comm := @M12KreinEditorial.comm Op _
def radius (T : Op) : ℝ := sSup (norm '' spectrum ℂ T)
def realInterval (l r : ℝ) : Set ℂ := Complex.ofReal '' Icc l r
def eulerianMetric (M : ℕ) (t : ℝ) : ℝ :=
  (if t = 0 then 1 else Real.sinh (t/(M:ℝ))/(t/(M:ℝ)))^M

/-- Exact geometric and transvection identities on the bilateral Hilbert space. -/
def GeodesicStatement : Prop :=
  ∀ (u : Bonds) (t v : ℝ),
    S0*J u*S0 = -J u ∧
    symmetry u t*symmetry u t = 1 ∧
    S0*star (symmetry u t)*S0 = symmetry u t ∧
    metric u t = exponential (J u) (-2*t) ∧
    IsUnit (metric u t) ∧
    (∀ x : H, x ≠ 0 → 0 < (⟪x, metric u t x⟫_ℂ).re) ∧
    exponential (J u) t*S0*exponential (J u) (-t) = symmetry u t ∧
    HasDerivAt (symmetry u) (2*J u*symmetry u t) t ∧
    HasDerivAt (fun w : ℝ => 2*J u*symmetry u w)
      (4*J u*J u*symmetry u t) t ∧
    (2*J u*symmetry u t)*(2*J u*symmetry u t) = -4*J u*J u ∧
    symmetry u t*symmetry u v = exponential (J u) (2*(t-v)) ∧
    exponential (J u) (t-v)*exponential (J u) (t-v) =
      symmetry u t*symmetry u v ∧
    spectrum ℂ (exponential (J u) (t-v)) =
      (fun z : ℂ => z⁻¹) '' spectrum ℂ (exponential (J u) (t-v)) ∧
    ‖exponential (J u) (t-v)‖ = Real.exp (|t-v| * ‖J u‖)

/-- Even and odd projections on the original bilateral Hilbert space.
The off-diagonal block is represented by its zero extension to H. -/
def evenProjection : Op := ( (1/2 : ℂ) • (1+S0) )
def oddProjection : Op := ( (1/2 : ℂ) • (1-S0) )
def block (u : Bonds) : Op := oddProjection*J u*evenProjection

/-- Zero-extended polar decomposition, with the initial-space isometry
and the kernel condition stated explicitly. -/
def PolarBlock (u : Bonds) (D V : Op) : Prop :=
  IsSelfAdjoint D ∧ (∀ x : H, 0 ≤ (⟪x,D x⟫_ℂ).re) ∧
  D*D = star (block u)*block u ∧ block u = V*D ∧
  (∀ x : H, ‖V (D x)‖ = ‖D x‖) ∧
  (∀ x : H, D x = 0 → V x = 0) ∧
  V = oddProjection*V*evenProjection

/-- The graph operator P = V tanh(tD). The invertible cosh factor
is expressed without selecting an inverse convention. -/
def AngularStatement (u : Bonds) : Prop :=
  ∃ D V : Op, PolarBlock u D V ∧ ∀ t : ℝ, ∃ P : Op,
    P = oddProjection*P*evenProjection ∧
    IsUnit (exponential D t + exponential D (-t)) ∧
    P*(exponential D t + exponential D (-t)) =
      V*(exponential D t - exponential D (-t)) ∧
    (∀ x : H, symmetry u t x = x ↔
      ∃ y : H, S0 y = y ∧ x = y + P y) ∧
    ‖P‖ = Real.tanh (|t|/2) ∧
    radius (symmetry u t*S0) = (1+‖P‖)/(1-‖P‖) ∧
    radius (symmetry u t*S0) = Real.exp |t|

/-- Actual recurrence, not a free constant-bond model. -/
def EulerianStatement : Prop :=
  ∀ M : ℕ, 0 < M → ∃ u : Bonds,
    (∀ k : ℤ, u.1 k = actualBond M k) ∧
    spectrum ℂ (J u) = realInterval (-1/2) (1/2) ∧
    ‖J u‖ = 1/2 ∧
    (∀ t : ℝ, entry (metric u t) 0 0 = (eulerianMetric M t : ℂ)) ∧
    (∀ t v : ℝ, spectrum ℂ (symmetry u t*symmetry u v) =
       realInterval (Real.exp (-|t-v|)) (Real.exp |t-v|)) ∧
    AngularStatement u

def GaussianStatement : Prop :=
  (∀ (M : ℕ), 0 < M → ∀ t : ℝ,
    eulerianMetric M ((M:ℝ)*t) / eulerianMetric M (2*(M:ℝ)*t) =
      (1/Real.cosh t)^M) ∧
  ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 < K ∧ ∃ M0 : ℕ, 0 < M0 ∧
    ∀ M : ℕ, M0 ≤ M → ∀ tau : ℝ, |tau| ≤ T →
      |Real.log (eulerianMetric M (Real.sqrt (M:ℝ)*tau)) -
        (tau^2/6-tau^4/(180*(M:ℝ))+tau^6/(2835*(M:ℝ)^2))| ≤ K/(M:ℝ)^3

def curvature (A X C : Op) : Op :=
  (1/4:ℂ) • comm (comm (tangent A) (tangent X)) (tangent C)
def singleBond (k : ℤ) : Bonds :=
  ⟨fun m => if m=k then 1/2 else 0, by
    intro m
    change 0 ≤ (if m = k then (1/2:ℝ) else 0) ∧ (if m = k then (1/2:ℝ) else 0) ≤ 1/2
    by_cases h : m = k <;> simp [h] <;> norm_num⟩

def CurvatureStatement : Prop :=
  (∀ u v w : Bonds,
    curvature (J u) (J v) (J w) =
      -2*comm (comm (J u) (J v)) (J w)*S0) ∧
  curvature (J (singleBond 0)) (J (singleBond 1)) (J (singleBond 1)) =
    (-1/4:ℂ) • tangent (J (singleBond 0)) ∧
  tangent (J (singleBond 0)) ≠ 0

def FinalStatement : Prop :=
  GeodesicStatement ∧ EulerianStatement ∧ GaussianStatement ∧ CurvatureStatement

/-- Specialize the existing ring-level curvature identity to the
actual three bilateral Jacobi operators. -/
theorem actual_curvature_fourfold (u v w : Bonds) :
    comm (comm (tangent (J u)) (tangent (J v))) (tangent (J w)) =
      -8*comm (comm (J u) (J v)) (J w)*S0 := by
  exact M12KreinEditorial.curvature_fourfold S0 (J u) (J v) (J w)
    S0_square (parity_anticomm u) (parity_anticomm v)

theorem actual_parity_conjugation (u : Bonds) :
    S0*J u*S0 = -J u := by
  rw [parity_anticomm, neg_mul, mul_assoc, S0_square, mul_one]

end UniformLanczos.KreinExactContract
#print axioms UniformLanczos.KreinExactContract.actual_curvature_fourfold
#print axioms UniformLanczos.KreinExactContract.actual_parity_conjugation
