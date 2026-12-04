import FreeKernelAntipodal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Article-specific obligations, Filomat 38 (2024), pp. 800–801.
No new proof of a classical theorem. The round-sphere kernel representation
is explicit input, not a proof of existence of a pointwise real-time kernel.
The Woodhouse counterexample uses the actual angular contour integral,
with the printed normalization, rather than an abstract cumulative curve. -/
namespace Peters2024
noncomputable section
open Metric MeasureTheory Complex
open scoped Real

/-- §5.6: distinct, non-antipodal initial points with equal values for a
round-sphere kernel depending only on the endpoint inner product.
The radial representation must be justified separately for the chosen
Hamiltonian, time, and kernel. -/
theorem thm_5_6_round_radial_nonantipodal
    (K : Sphere 2 → Sphere 2 → ℂ) (F : ℝ → ℂ)
    (hK : ∀ b a, K b a = F (inner ℝ (b.val) (a.val))) :
    ∃ a a' b : Sphere 2, a ≠ a' ∧ a ≠ -a' ∧
      a ≠ b ∧ a' ≠ b ∧ K b a = K b a' ∧
      Nonempty (Path a b) ∧ Nonempty (Path b a') := by
  let e := EuclideanSpace.basisFun (Fin (2 + 1)) ℝ
  have hb := e.orthonormal
  let a : Sphere 2 := ⟨e 0, mem_sphere_zero_iff_norm.mpr (hb.1 0)⟩
  let a' : Sphere 2 := ⟨e 1, mem_sphere_zero_iff_norm.mpr (hb.1 1)⟩
  let b : Sphere 2 := ⟨e 2, mem_sphere_zero_iff_norm.mpr (hb.1 2)⟩
  have hne (i j : Fin (2 + 1)) (hij : i ≠ j) :
      e i ≠ e j := by
    intro h
    have ho := hb.2 hij
    rw [← h, real_inner_self_eq_norm_sq, hb.1 i] at ho
    norm_num at ho
  have hanti : e 0 ≠ -e 1 := by
    intro h
    have ho := hb.2 (show (0 : Fin (2 + 1)) ≠ 1 by decide)
    have hs : inner ℝ (e 0) (e 0) = 0 := by
      conv_lhs => rw [h]
      rw [real_inner_neg_left, hb.2 (show (1 : Fin (2 + 1)) ≠ 0 by decide), neg_zero]
    rw [real_inner_self_eq_norm_sq, hb.1 0] at hs
    norm_num at hs
  letI := sphere_pathConnected 2 (by decide)
  refine ⟨a, a', b, ?_, ?_, ?_, ?_, ?_, PathConnectedSpace.joined a b,
    PathConnectedSpace.joined b a'⟩
  · intro h
    exact hne 0 1 (by decide) (congrArg Subtype.val h)
  · intro h
    exact hanti (congrArg Subtype.val h)
  · intro h
    exact hne 0 2 (by decide) (congrArg Subtype.val h)
  · intro h
    exact hne 1 2 (by decide) (congrArg Subtype.val h)
  · rw [hK, hK]
    change F (inner ℝ (e 2) (e 0)) = F (inner ℝ (e 2) (e 1))
    rw [hb.2 (show (2 : Fin (2 + 1)) ≠ 0 by decide),
        hb.2 (show (2 : Fin (2 + 1)) ≠ 1 by decide)]

/-- The actual restriction of the printed Woodhouse contour integral to an
angular subarc. On the unit circle dz/z = i dθ, as already certified. -/
def woodhouseAngularSubarc {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (p : X) (a b : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    (∫ θ in a..b, Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ))

/-- The smooth Woodhouse integrand f(w,wbar,z)=z gives dz on each subarc.
Use Mathlib's fundamental theorem of calculus, without re-proving it. -/
theorem woodhouseAngularSubarc_third {X : Type*}
    (ξ τ : X → ℂ) (p : X) (a b : ℝ) :
    woodhouseAngularSubarc ξ τ (fun q => q.2.2) p a b =
      (2 * (Real.pi : ℂ))⁻¹ * (circleMap 0 1 b - circleMap 0 1 a) := by
  have hi : (∫ θ in a..b, circleMap 0 1 θ * Complex.I) =
      circleMap 0 1 b - circleMap 0 1 a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun θ _ => hasDerivAt_circleMap 0 1 θ
    · exact ((continuous_circleMap 0 1).mul continuous_const).intervalIntegrable _ _
  unfold woodhouseAngularSubarc
  simp only [woodhouseIntegrand]
  rw [show (fun θ : ℝ => Complex.I * circleMap 0 1 θ) =
      (fun θ : ℝ => circleMap 0 1 θ * Complex.I) from funext (fun θ => mul_comm _ _)]
  rw [hi]

/-- §6.5: an exact obstruction on the actual normalized integral.
An arc whose endpoints are 1 and i cannot be divided into equal
complex integrals for the smooth third-coordinate integrand.
The endpoint conditions select the quarter-circle (or any winding).
The parameter of the proposed split need not be restricted to that arc. -/
theorem thm_6_5_actual_woodhouse_no_split {X : Type*}
    (ξ τ : X → ℂ) (p : X) (a b : ℝ)
    (ha : circleMap 0 1 a = 1) (hb : circleMap 0 1 b = Complex.I) :
    ¬ ∃ s : ℝ,
      woodhouseAngularSubarc ξ τ (fun q => q.2.2) p a s =
      woodhouseAngularSubarc ξ τ (fun q => q.2.2) p s b := by
  rintro ⟨s, hs⟩
  rw [woodhouseAngularSubarc_third, woodhouseAngularSubarc_third, ha, hb] at hs
  have hc : (2 * (Real.pi : ℂ))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have h := mul_left_cancel₀ hc hs
  let z := circleMap 0 1 s
  have hz : ‖z‖ = 1 := by simp [z]
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hh := Complex.normSq_eq_norm_sq z
    rw [hz] at hh
    simpa [Complex.normSq_apply, pow_two] using hh
  have hr : z.re - 1 = -z.re := by
    simpa [z] using congrArg Complex.re h
  have hi : z.im = 1 - z.im := by
    simpa [z] using congrArg Complex.im h
  exact unit_circle_contour_no_equal_split
    ⟨z.re, z.im, hnorm, Prod.ext hr hi⟩

/-- An explicit quarter-circle instance, independent of the chosen
Woodhouse coordinates, including coordinates arising from twistors. -/
theorem thm_6_5_actual_woodhouse_quarter_circle {X : Type*}
    (ξ τ : X → ℂ) (p : X) :
    ¬ ∃ s : ℝ,
      woodhouseAngularSubarc ξ τ (fun q => q.2.2) p 0 s =
      woodhouseAngularSubarc ξ τ (fun q => q.2.2) p s (Real.pi / 2) := by
  apply thm_6_5_actual_woodhouse_no_split
  · simp [circleMap]
  · simp [circleMap, Complex.exp_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]

end
end Peters2024

#print axioms Peters2024.thm_5_6_round_radial_nonantipodal
#print axioms Peters2024.woodhouseAngularSubarc_third
#print axioms Peters2024.thm_6_5_actual_woodhouse_no_split
#print axioms Peters2024.thm_6_5_actual_woodhouse_quarter_circle
