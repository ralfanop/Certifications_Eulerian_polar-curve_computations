import PetersSphereRotation
import BorsukUlamTwo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
Peters et al. (2024), pp. 798–800, Lemmas 4.8, 5.2.
Specify the free round unit-sphere model (V=0, mass fixed). This is the
explicit solution of the constrained kinetic equation x''=-|v|² x,
including zero initial velocity. Do not infer continuity from a dense
parameter set. The initial velocity field is chosen explicitly as the
tangential projection of e₂, so the domain is the article's R² × S².
The article does not uniquely specify a dynamical initial velocity.
-/
namespace Peters2024
noncomputable section
open Metric

def roundFreePosition (x : Sphere 2) (v : RoundAmbient) (t : ℝ) : RoundAmbient :=
  Real.cos (t * ‖v‖) • x.val + (t * Real.sinc (t * ‖v‖)) • v

def roundFreeVelocity (x : Sphere 2) (v : RoundAmbient) (t : ℝ) : RoundAmbient :=
  (-‖v‖ * Real.sin (t * ‖v‖)) • x.val + Real.cos (t * ‖v‖) • v

private theorem time_mul_sinc_eq_sin_div (t r : ℝ) (hr : r ≠ 0) :
    t * Real.sinc (t * r) = Real.sin (t * r) / r := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hr)]
    field_simp

/-- The free position remains on the sphere when v is initially tangent.
Uses the previously available orthonormal-plane norm identity. -/
theorem roundFreePosition_mem (x : Sphere 2) (v : RoundAmbient)
    (hv : inner ℝ x.val v = 0) (t : ℝ) :
    roundFreePosition x v t ∈ sphere (0 : RoundAmbient) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  by_cases h : v = 0
  · simpa [roundFreePosition, h] using mem_sphere_zero_iff_norm.mp x.property
  · have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hw : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hr]
    have hw' : inner ℝ x.val (‖v‖⁻¹ • v) = 0 := by
      rw [real_inner_smul_right, hv, mul_zero]
    unfold roundFreePosition
    rw [time_mul_sinc_eq_sin_div t ‖v‖ hr, div_eq_mul_inv, mul_smul]
    exact norm_cos_smul_add_sin_smul (mem_sphere_zero_iff_norm.mp x.property)
      hw hw' (t * ‖v‖)

/-- Direct verification of the initial conditions of the specified dynamics. -/
theorem roundFree_initial (x : Sphere 2) (v : RoundAmbient) :
    roundFreePosition x v 0 = x.val ∧ roundFreeVelocity x v 0 = v := by
  simp [roundFreePosition, roundFreeVelocity]

/-- Differentiate the actual explicit position, including the zero velocity case. -/
theorem roundFree_hasDerivAt_position (x : Sphere 2) (v : RoundAmbient) (t : ℝ) :
    HasDerivAt (roundFreePosition x v) (roundFreeVelocity x v t) t := by
  by_cases h : v = 0
  · subst v
    have he : roundFreePosition x 0 = fun _ => x.val := by
      funext u
      simp [roundFreePosition]
    rw [he]
    simpa [roundFreeVelocity] using (hasDerivAt_const t x.val)
  · have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hc : HasDerivAt (fun s : ℝ => Real.cos (s * ‖v‖))
        (-Real.sin (t * ‖v‖) * ‖v‖) t :=
      (hasDerivAt_mul_const (x := t) ‖v‖).cos
    have hs : HasDerivAt (fun s : ℝ => Real.sin (s * ‖v‖))
        (Real.cos (t * ‖v‖) * ‖v‖) t :=
      (hasDerivAt_mul_const (x := t) ‖v‖).sin
    have he : roundFreePosition x v =
        fun s => Real.cos (s * ‖v‖) • x.val + (Real.sin (s * ‖v‖) / ‖v‖) • v := by
      funext s
      rw [roundFreePosition, time_mul_sinc_eq_sin_div s ‖v‖ hr]
    rw [he]
    have hd := (hc.smul_const x.val).add ((hs.div_const ‖v‖).smul_const v)
    have hcoef : Real.cos (t * ‖v‖) * ‖v‖ / ‖v‖ = Real.cos (t * ‖v‖) := by
      field_simp
    rw [hcoef] at hd
    unfold roundFreeVelocity
    rw [show -Real.sin (t * ‖v‖) * ‖v‖ = -‖v‖ * Real.sin (t * ‖v‖) by ring] at hd
    exact hd

/-- The acceleration is radial, i.e. covariant acceleration on the round
sphere is zero; this verifies the free constrained dynamics for this model. -/
theorem roundFree_hasDerivAt_velocity (x : Sphere 2) (v : RoundAmbient) (t : ℝ) :
    HasDerivAt (roundFreeVelocity x v)
      (-(‖v‖ ^ 2) • roundFreePosition x v t) t := by
  by_cases h : v = 0
  · subst v
    have he : roundFreeVelocity x 0 = fun _ => (0 : RoundAmbient) := by
      funext u
      simp [roundFreeVelocity]
    rw [he]
    simpa using (hasDerivAt_const t (0 : RoundAmbient))
  · have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hc : HasDerivAt (fun s : ℝ => Real.cos (s * ‖v‖))
        (-Real.sin (t * ‖v‖) * ‖v‖) t :=
      (hasDerivAt_mul_const (x := t) ‖v‖).cos
    have hs : HasDerivAt (fun s : ℝ => Real.sin (s * ‖v‖))
        (Real.cos (t * ‖v‖) * ‖v‖) t :=
      (hasDerivAt_mul_const (x := t) ‖v‖).sin
    have hd := ((hs.const_mul (-‖v‖)).smul_const x.val).add (hc.smul_const v)
    have he : -(‖v‖ ^ 2) * (Real.sin (t * ‖v‖) / ‖v‖) =
        -Real.sin (t * ‖v‖) * ‖v‖ := by field_simp <;> ring
    have he' : -(‖v‖ ^ 2) * Real.cos (t * ‖v‖) =
        -‖v‖ * (Real.cos (t * ‖v‖) * ‖v‖) := by ring
    unfold roundFreePosition
    rw [time_mul_sinc_eq_sin_div t ‖v‖ hr, smul_add, smul_smul, smul_smul, he, he']
    exact hd

/-- Lemma 4.8 for every free solution with specified tangent initial data,
as obtained from its differentiable explicit dynamical solution. -/
theorem lemma_4_8_round_free (x : Sphere 2) (v : RoundAmbient)
    (hv : inner ℝ x.val v = 0) :
    Continuous (fun t : ℝ => (⟨roundFreePosition x v t, roundFreePosition_mem x v hv t⟩ :
      Sphere 2)) :=
  Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun t =>
      (roundFree_hasDerivAt_position x v t).continuousAt)
    (roundFreePosition_mem x v hv)

/-- The actual dynamics depend continuously on the full initial data,
including v=0. The sinc form avoids any singular division at the poles. -/
theorem continuous_roundFreePosition :
    Continuous (fun p : (Sphere 2 × RoundAmbient) × ℝ =>
      roundFreePosition p.1.1 p.1.2 p.2) := by
  have hx : Continuous (fun p : (Sphere 2 × RoundAmbient) × ℝ => p.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hv : Continuous (fun p : (Sphere 2 × RoundAmbient) × ℝ => p.1.2) :=
    continuous_snd.comp continuous_fst
  have ht : Continuous (fun p : (Sphere 2 × RoundAmbient) × ℝ => p.2) := continuous_snd
  have ha := ht.mul hv.norm
  exact ((Real.continuous_cos.comp ha).smul hx).add
    ((ht.mul (Real.continuous_sinc.comp ha)).smul hv)

def roundInitialVelocity (x : Sphere 2) : RoundAmbient :=
  roundBasis 2 - inner ℝ x.val (roundBasis 2) • x.val

theorem roundInitialVelocity_tangent (x : Sphere 2) :
    inner ℝ x.val (roundInitialVelocity x) = 0 := by
  unfold roundInitialVelocity
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp x.property]
  ring

theorem continuous_roundInitialVelocity : Continuous roundInitialVelocity := by
  unfold roundInitialVelocity
  exact continuous_const.sub
    ((continuous_subtype_val.inner continuous_const).smul continuous_subtype_val)

/-- The same two-time domain as Definition 5.1, with the explicitly chosen
tangent initial velocity. It solves the free equation for every x. -/
def roundFreeH (p : (ℝ × ℝ) × Sphere 2) : Sphere 2 :=
  ⟨roundFreePosition p.2 (roundInitialVelocity p.2) (p.1.2-p.1.1),
    roundFreePosition_mem p.2 _ (roundInitialVelocity_tangent p.2) _⟩

theorem lemma_5_2_round_free : Continuous roundFreeH := by
  have hf : Continuous (fun p : (ℝ × ℝ) × Sphere 2 =>
      ((p.2, roundInitialVelocity p.2), p.1.2-p.1.1)) :=
    (continuous_snd.prodMk (continuous_roundInitialVelocity.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst))
  exact Continuous.subtype_mk (continuous_roundFreePosition.comp hf)
    (fun p => roundFreePosition_mem p.2 _ (roundInitialVelocity_tangent p.2) _)

/-- The explicit non-antipodal endpoints of §5.6 reach the common
intermediate point in the same positive time under the specified flow. -/
theorem roundFreeH_two_endpoints :
    roundFreeH ((0, Real.pi/2), roundAxis 0) = roundAxis 2 ∧
    roundFreeH ((0, Real.pi/2), roundAxis 1) = roundAxis 2 := by
  have h (i : Fin 3) (hi : i ≠ 2) :
      roundFreeH ((0, Real.pi/2), roundAxis i) = roundAxis 2 := by
    have hv : roundInitialVelocity (roundAxis i) = roundBasis 2 := by
      change roundBasis 2 - inner ℝ (roundBasis i) (roundBasis 2) • roundBasis i = _
      rw [roundBasis.orthonormal.2 hi, zero_smul, sub_zero]
    apply Subtype.ext
    change roundFreePosition (roundAxis i) (roundInitialVelocity (roundAxis i))
      (Real.pi/2-0) = roundBasis 2
    rw [hv, sub_zero, roundFreePosition, roundBasis.orthonormal.1 2, mul_one,
      Real.cos_pi_div_two, zero_smul, zero_add]
    have hs : Real.pi/2 * Real.sinc (Real.pi/2 * 1) = 1 := by
      rw [time_mul_sinc_eq_sin_div _ _ (by norm_num), mul_one,
        Real.sin_pi_div_two, div_one]
    rw [show Real.pi/2 * Real.sinc (Real.pi/2) = 1 by simpa only [mul_one] using hs,
      one_smul]
  exact ⟨h 0 (by decide), h 1 (by decide)⟩

/-- The two actual initial positions used in §5.6 are distinct and
non-antipodal, not merely abstract points supplied by Borsuk–Ulam. -/
theorem roundFree_initial_endpoints_nonantipodal :
    roundAxis 0 ≠ roundAxis 1 ∧ roundAxis 0 ≠ -roundAxis 1 := by
  have ho : inner ℝ (roundBasis 0) (roundBasis 1) = 0 :=
    roundBasis.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
  constructor
  · intro h
    have he := congrArg Subtype.val h
    change roundBasis 0 = roundBasis 1 at he
    rw [he, real_inner_self_eq_norm_sq, roundBasis.orthonormal.1 1] at ho
    norm_num at ho
  · intro h
    have he := congrArg Subtype.val h
    change roundBasis 0 = -roundBasis 1 at he
    rw [he, inner_neg_left, real_inner_self_eq_norm_sq, roundBasis.orthonormal.1 1] at ho
    norm_num at ho

end
end Peters2024

#print axioms Peters2024.roundFreePosition_mem
#print axioms Peters2024.roundFree_initial
#print axioms Peters2024.roundFree_hasDerivAt_position
#print axioms Peters2024.roundFree_hasDerivAt_velocity
#print axioms Peters2024.lemma_4_8_round_free
#print axioms Peters2024.continuous_roundFreePosition
#print axioms Peters2024.roundInitialVelocity_tangent
#print axioms Peters2024.continuous_roundInitialVelocity
#print axioms Peters2024.lemma_5_2_round_free
#print axioms Peters2024.roundFreeH_two_endpoints
#print axioms Peters2024.roundFree_initial_endpoints_nonantipodal
