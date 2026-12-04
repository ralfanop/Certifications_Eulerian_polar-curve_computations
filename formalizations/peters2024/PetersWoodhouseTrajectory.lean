import PetersApplicationsDim2
import WoodhouseIncidence
import Mathlib

/-!
Peters et al. (2024), pp. 799–801. Specific applications, not independent
proofs of classical theorems. The article does not prescribe a global map
from S² into Woodhouse's affine event space. We provide a concrete choice
with nondegenerate incidence circles, and distinguish it from an
identification of the two twistor carriers. For §6.5 reflection of the
actual angular integrand suffices. For §§4.8/5.2 a quantitative bound on
the sampled physical positions supplies continuity independently of density.
-/
namespace Peters2024
noncomputable section
open Metric MeasureTheory Set
open scoped NNReal

/-- A particular global affine event assignment for the spherical
parameter in §6: xi = x + i y, tau = 2 + z. This is an explicit choice
of continuous coordinates, not a claim that the article uniquely fixes it. -/
def petersWoodhouseXi (p : Sphere 2) : ℂ :=
  (p.val 0 : ℂ) + (p.val 1 : ℂ) * Complex.I

def petersWoodhouseTau (p : Sphere 2) : ℂ :=
  ((2 + p.val 2 : ℝ) : ℂ)

theorem continuous_petersWoodhouseXi : Continuous petersWoodhouseXi := by
  exact (Complex.continuous_ofReal.comp ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) (0 : Fin 3)).comp
    continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) (1 : Fin 3)).comp
      continuous_subtype_val)).mul continuous_const)

theorem continuous_petersWoodhouseTau : Continuous petersWoodhouseTau := by
  exact Complex.continuous_ofReal.comp (continuous_const.add
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) (2 : Fin 3)).comp continuous_subtype_val))

/-- The specific choice gives positive radius at every spherical point. -/
theorem petersWoodhouse_radius_ge_one (p : Sphere 2) :
    1 ≤ ‖petersWoodhouseTau p‖ := by
  have hnorm : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hz : |p.val 2| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le p.val (2 : Fin 3)
  have hl := (abs_le.mp hz).1
  rw [petersWoodhouseTau, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 2 + p.val 2)]
  linarith

/-- The actual initial-plane circle is the Woodhouse incidence circle,
not the spherical parameter space itself. Reuse the prior exact theorem. -/
theorem petersWoodhouse_initial_circle (p : Sphere 2) (w : ℂ) :
    (∃ z : ℂ, ‖z‖ = 1 ∧
      petersWoodhouseXi p + star z * petersWoodhouseTau p = w) ↔
    ‖w - petersWoodhouseXi p‖ = ‖petersWoodhouseTau p‖ :=
  Woodhouse.initial_plane_circle (petersWoodhouseXi p, petersWoodhouseTau p) w

theorem thm_6_2_petersWoodhouseCoordinates
    (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f) :
    ∃ p : Sphere 2,
      woodhouseIntegral petersWoodhouseXi petersWoodhouseTau f p =
        woodhouseIntegral petersWoodhouseXi petersWoodhouseTau f (-p) :=
  thm_6_2_woodhouse_dim2 _ _ f continuous_petersWoodhouseXi
    continuous_petersWoodhouseTau hf

theorem cor_6_3_petersWoodhouseCoordinates
    (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f) :
    ∃ p : Sphere 2,
      woodhouseIntegral petersWoodhouseXi petersWoodhouseTau f p =
        woodhouseIntegral petersWoodhouseXi petersWoodhouseTau f (-p) ∧
      ∃ d : DiscreteArc p (-p),
      ∃ k : DiscreteArc
        (complexCoordinates (woodhouseIntegral petersWoodhouseXi petersWoodhouseTau f p))
        (complexCoordinates (woodhouseIntegral petersWoodhouseXi petersWoodhouseTau f p)),
      (∀ t : unitInterval, k.path t =
        complexCoordinates (woodhouseIntegral petersWoodhouseXi petersWoodhouseTau f (d.path t))) ∧
      k.path.Homotopic (Path.refl _) :=
  cor_6_3_woodhouse_dim2 _ _ f continuous_petersWoodhouseXi
    continuous_petersWoodhouseTau hf

/-- §6.5: reflection symmetry of the pulled-back actual Woodhouse
integrand, on the prescribed contour with midpoint (a+b)/2.
This is a sufficient condition on the two subarcs, not on arbitrary
complex contour integrals. Use Mathlib's existing substitution theorem.
The common printed normalization 1/(2π) is retained. -/
theorem thm_6_5_woodhouse_reflected_subarcs {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (p : X) (a b : ℝ)
    (hsym : ∀ θ : ℝ,
      woodhouseIntegrand ξ τ f p (circleMap 0 1 (a + b - θ)) =
        woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)) :
    (2 * (Real.pi : ℂ))⁻¹ *
      (∫ θ in a..(a+b)/2, Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)) =
    (2 * (Real.pi : ℂ))⁻¹ *
      (∫ θ in (a+b)/2..b, Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)) := by
  let g : ℝ → ℂ := fun θ => Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)
  have hg : ∀ θ, g (a + b - θ) = g θ := fun θ => congrArg (fun z : ℂ => Complex.I * z) (hsym θ)
  have he : (∫ θ in a..(a+b)/2, g (a+b-θ)) =
      ∫ θ in a+b-(a+b)/2..a+b-a, g θ :=
    intervalIntegral.integral_comp_sub_left g (a+b)
  rw [show a+b-(a+b)/2 = (a+b)/2 by ring, show a+b-a=b by ring] at he
  simp only [hg] at he
  exact congrArg (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z) he

/-- A genuine midpoint between ordered, distinct angles, with equal
normalized contour contributions under the preceding reflection condition. -/
theorem thm_6_5_woodhouse_reflected_exists {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (p : X) (a b : ℝ)
    (hab : a < b)
    (hsym : ∀ θ : ℝ,
      woodhouseIntegrand ξ τ f p (circleMap 0 1 (a+b-θ)) =
        woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)) :
    ∃ s : ℝ, a < s ∧ s < b ∧
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ θ in a..s, Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)) =
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ θ in s..b, Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)) :=
  ⟨(a+b)/2, by linarith, by linarith,
    thm_6_5_woodhouse_reflected_subarcs ξ τ f p a b hsym⟩

/-- §4.8: a finite speed bound for the actual parameterized spherical
positions gives continuity without assuming a dense domain is enough. -/
theorem lemma_4_8_spherical_speed_bound
    (γ : unitInterval → Sphere 2) (M : ℝ≥0)
    (hspeed : ∀ s t, dist (γ s) (γ t) ≤ (M : ℝ) * dist s t) :
    Continuous γ :=
  (LipschitzWith.of_dist_le_mul hspeed : LipschitzWith M γ).continuous

/-- The time-position trajectory of §4.8 with independently controlled
time and spherical position, rather than a pre-assumed continuous path. -/
theorem lemma_4_8_time_position_bound
    (T : unitInterval → ℝ) (γ : unitInterval → Sphere 2) (M N : ℝ≥0)
    (ht : ∀ s t, dist (T s) (T t) ≤ (M : ℝ) * dist s t)
    (hx : ∀ s t, dist (γ s) (γ t) ≤ (N : ℝ) * dist s t) :
    Continuous (fun t => (T t, γ t)) :=
  ((LipschitzWith.of_dist_le_mul ht : LipschitzWith M T).continuous).prodMk
    (lemma_4_8_spherical_speed_bound γ N hx)

/-- §5.2 on the actual article's parameter space R² × S²:
a uniform bound on the complete time-position family supplies the
continuity needed by the already proved projection result. This is
stronger than continuity of each individual trajectory. -/
theorem lemma_5_2_feynman_family_bound
    (h : (ℝ × ℝ) × Sphere 2 → ℝ × Sphere 2) (M : ℝ≥0)
    (hbound : ∀ s t, dist (h s) (h t) ≤ (M : ℝ) * dist s t) :
    Continuous (Prod.snd ∘ h) :=
  continuous_snd.comp
    (LipschitzWith.of_dist_le_mul hbound : LipschitzWith M h).continuous

end
end Peters2024

#print axioms Peters2024.continuous_petersWoodhouseXi
#print axioms Peters2024.continuous_petersWoodhouseTau
#print axioms Peters2024.petersWoodhouse_radius_ge_one
#print axioms Peters2024.petersWoodhouse_initial_circle
#print axioms Peters2024.thm_6_2_petersWoodhouseCoordinates
#print axioms Peters2024.cor_6_3_petersWoodhouseCoordinates
#print axioms Peters2024.thm_6_5_woodhouse_reflected_subarcs
#print axioms Peters2024.thm_6_5_woodhouse_reflected_exists
#print axioms Peters2024.lemma_4_8_spherical_speed_bound
#print axioms Peters2024.lemma_4_8_time_position_bound
#print axioms Peters2024.lemma_5_2_feynman_family_bound
