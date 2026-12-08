import UniformLanczos.Theorem516Contract20261205
import UniformLanczos.Theorem516WalkCoefficientTransfer20261208

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.Theorem516ExplicitWalksContract

/-- Phi_q in the explicit-coefficient remark after Theorem 5.16. -/
def phi (q : ℕ) (x : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ u in (0:ℝ)..(Real.pi/2),
    x*Real.sin u*canonicalF q (x*Real.sin u)

/-- Actual frozen Fourier response A_f0, not a formal coefficient. -/
def frozenResponse (b : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
    canonicalF 0 (2*b*Real.cos u)*Real.cos u

def eulerDerivative (F : ℝ → ℝ) (b : ℝ) : ℝ := b*deriv F b

def spatialSecond (b : Profiles) (a : ℝ) : ℝ :=
  let x := b 0 a
  let A := frozenResponse
  let E := eulerDerivative
  iteratedDeriv 2 (b 0) a/12 * (E (E A) x - A x) +
    (deriv (b 0) a)^2/(24*x) *
      (E (E (E A)) x - E (E A) x - E A x + A x)

def numeratorTwo (b : Profiles) (a : ℝ) : ℝ :=
  2*iteratedDeriv 2 UniformLanczos.Profile.H (2*b 0 a)*(b 1 a)^2 +
    2*deriv (phi 1) (2*b 0 a)*b 1 a + phi 2 (2*b 0 a) +
    spatialSecond b a

/-- The exact two analytic transport identities that are still required.
They concern the actual recursive contour coefficient, not an arbitrary
functional selected to agree with the displayed formula. -/
def ContourIdentification (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) : Prop :=
  ∀ a > 0,
    b 0 a * actualG f γ (withoutTop b 1) a 1 = phi 1 (2*b 0 a) ∧
    b 0 a * actualG f γ (withoutTop b 2) a 2 +
      b 1 a * actualG f γ b a 1 = numeratorTwo b a

def ExplicitFormulae (b : Profiles) : Prop :=
  ∀ a > 0,
    b 1 a = -(phi 1 (2*b 0 a))/(2*deriv UniformLanczos.Profile.H (2*b 0 a)) ∧
    b 2 a = -(numeratorTwo b a)/(2*deriv UniformLanczos.Profile.H (2*b 0 a))

/-- Once the analytic walk-to-contour identities are established,
the literal recursion gives the two displayed coefficients.
This does not assert the analytic identities themselves. -/
theorem recursion_to_explicit (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (hc : ContourIdentification b f γ) : ExplicitFormulae b := by
  intro a ha
  obtain ⟨h1,h2⟩ := hc a ha
  have hr := hp.2.2.2.2.2.2
  have hfirst := (hr a ha 0 (by omega)).2
  have hsecond := (hr a ha 1 (by omega)).2
  constructor
  · simp only [zero_add, Finset.range_zero, Finset.sum_empty, add_zero] at hfirst
    rw [h1] at hfirst
    exact hfirst
  · norm_num [Finset.sum_range_succ] at hsecond
    calc
      b 2 a = _ := hsecond
      _ = -(numeratorTwo b a)/(2*deriv UniformLanczos.Profile.H (2*b 0 a)) := by
        rw [← h2]
        congr 1 <;> ring

/-- First-order spatial cancellation in the literal Freud product with
the top profile removed. This is the actual open-walk coefficient, not
an assumed contour identification. -/
theorem freud_open_first_withoutTop {n : ℕ}
    [Nonempty (UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1)]
    (hn : 0 < n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    b 0 a * UniformLanczos.Theorem516ActualWalkAverages20261206.average
      (fun w : UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1 =>
        (UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncatedWalk
          (withoutTop b 1) a (-1) 1 w).coeff 1) = 0 := by
  have h0 : withoutTop b 1 0 a ≠ 0 := by simpa [withoutTop] using hb
  rw [UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_first
    hn (withoutTop b 1) a h0]
  simp [withoutTop]

/-- The second-order Freud coefficient of a single open-walk monomial.
The external first-order bond is included, so the constant-bond
quadratic weight is n(n+1)/2, rather than n(n-1)/2. The top profile
is removed only in the second-order coefficient. -/
theorem freud_open_second_withoutTop {n : ℕ}
    [Nonempty (UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1)]
    (hn : 1 < n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    b 0 a * UniformLanczos.Theorem516ActualWalkAverages20261206.average
      (fun w : UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1 =>
        (UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncatedWalk
          (withoutTop b 2) a (-1) 2 w).coeff 2) +
    b 1 a * UniformLanczos.Theorem516ActualWalkAverages20261206.average
      (fun w : UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1 =>
        (UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncatedWalk
          b a (-1) 1 w).coeff 1) =
      (b 0 a)^n *
        (((n:ℝ)*((n:ℝ)+1)/2)*(b 1 a)^2/(b 0 a) +
          iteratedDeriv 2 (b 0) a/12*((n:ℝ)^2-1) +
          (deriv (b 0) a)^2/(24*b 0 a)*((n:ℝ)-1)*((n:ℝ)^2-1)) := by
  have h0 : withoutTop b 2 0 a ≠ 0 := by simpa [withoutTop] using hb
  rw [UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_second
    hn (withoutTop b 2) a h0,
    UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_first
      (show 0 < n by omega) b a hb]
  norm_num [withoutTop]
  field_simp [hb] <;> ring

/-- The literal frozen kernel depends only on the difference of its
lattice indices. This is an identity of the defining Fourier integrals. -/
theorem walks_frozen_difference (x : ℝ) (z : ℂ) (i j k l : ℤ)
    (h : i-j = k-l) :
    frozenKernel x z i j = frozenKernel x z k l := by
  unfold frozenKernel
  rw [h]

/-- The two spatial terms of the first resolvent insertion, indexed
by the two choices of a nearest-neighbor bond. -/
def walksSpatialTerm (x : ℝ) (z : ℂ) (e m : ℤ) : ℂ :=
  frozenKernel x z 0 m * ((((m+e:ℤ):ℝ):ℂ) *
    frozenKernel x z (m+2*e-1) (-1))

theorem walks_spatial_reflection (x : ℝ) (z : ℂ) (e m : ℤ) :
    walksSpatialTerm x z e (-m-2*e) = -walksSpatialTerm x z e m := by
  unfold walksSpatialTerm
  rw [walks_frozen_difference x z 0 (-m-2*e) (m+2*e-1) (-1) (by omega),
    walks_frozen_difference x z (-m-2*e+2*e-1) (-1) 0 m (by omega)]
  push_cast
  ring

/-- Cancellation on the whole lattice, by the reflection of each
individual summand. This uses the actual kernel and not a polynomial
approximation or a finite-dimensional Jacobi operator. -/
theorem walks_spatial_tsum_zero (x : ℝ) (z : ℂ) (e : ℤ) :
    (∑' m : ℤ, walksSpatialTerm x z e m) = 0 := by
  let R : ℤ ≃ ℤ :=
    ⟨fun m => -m-2*e, fun m => -m-2*e,
      by intro m; dsimp; omega, by intro m; dsimp; omega⟩
  have he := R.tsum_eq (walksSpatialTerm x z e)
  change (∑' m : ℤ, walksSpatialTerm x z e (-m-2*e)) =
    ∑' m : ℤ, walksSpatialTerm x z e m at he
  simp_rw [walks_spatial_reflection] at he
  rw [tsum_neg] at he
  have hh : (2:ℂ)*(∑' m : ℤ, walksSpatialTerm x z e m) = 0 := by
    linear_combination -he
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

/-- Full gate retains the analytic transport itself as a conclusion,
in addition to the explicit formulas of the revised manuscript.
The recurrence hypotheses are explicit; no coefficient identity is
included as an input to this gate. -/
def FinalStatement : Prop :=
  ∀ (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
    ProfileConditions b f γ 3 →
    ContourIdentification b f γ ∧ ExplicitFormulae b

end UniformLanczos.Theorem516ExplicitWalksContract
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.recursion_to_explicit

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.freud_open_first_withoutTop
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.freud_open_second_withoutTop

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_frozen_difference
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_spatial_reflection
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_spatial_tsum_zero
