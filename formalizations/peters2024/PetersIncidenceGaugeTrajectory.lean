import PetersSpecificEndpoints
import PetersWoodhouseTrajectory
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Further article-specific refinements for Peters et al. (2024), pp. 799–801.
Woodhouse, Proc. R. Soc. Lond. A 438 (1992), 197–206, p. 198 Eq. (5)
and p. 199 Eq. (9): the initial-plane intersections at orientations
+1 and -1 recover the affine event, and the addition of z is an allowed
change of representative (h_+ = 1, h_- = 0). Closed contours do not detect
this change, but the subarc bisection in §6.5 does. The trajectory
statements use Mathlib's classical primitive continuity results, not
a second proof of them or an asserted physical equation of motion.
-/
namespace Peters2024
noncomputable section
open Metric MeasureTheory Set Complex

/-- Two actual initial-plane intersections recover both event coordinates.
Thus continuity need only be checked for these geometric intersections. -/
theorem woodhouse_continuous_iff_two_incidence
    {X : Type*} [TopologicalSpace X] (ξ τ : X → ℂ) :
    (Continuous ξ ∧ Continuous τ) ↔
      (Continuous (fun p => Woodhouse.incidence 1 (ξ p, τ p)) ∧
       Continuous (fun p => Woodhouse.incidence (-1) (ξ p, τ p))) := by
  constructor
  · rintro ⟨hξ, hτ⟩
    constructor
    · simpa [Woodhouse.incidence] using hξ.add hτ
    · simpa [Woodhouse.incidence, sub_eq_add_neg] using hξ.sub hτ
  · rintro ⟨hplus, hminus⟩
    have hp : Continuous (fun p => ξ p + τ p) := by
      simpa [Woodhouse.incidence] using hplus
    have hm : Continuous (fun p => ξ p - τ p) := by
      simpa [Woodhouse.incidence, sub_eq_add_neg] using hminus
    have heξ : ξ = fun p => ((ξ p + τ p) + (ξ p - τ p)) / 2 := by
      funext p
      ring
    have heτ : τ = fun p => ((ξ p + τ p) - (ξ p - τ p)) / 2 := by
      funext p
      ring
    exact ⟨by rw [heξ]; exact (hp.add hm).div_const 2,
      by rw [heτ]; exact (hp.sub hm).div_const 2⟩

/-- The original §6.2 application, using continuity of the two
geometric initial-plane intersections, not of an arbitrary substitute. -/
theorem thm_6_2_woodhouse_two_incidence
    (ξ τ : Sphere 2 → ℂ) (f : ℂ × ℂ × ℂ → ℂ)
    (hplus : Continuous (fun p => Woodhouse.incidence 1 (ξ p, τ p)))
    (hminus : Continuous (fun p => Woodhouse.incidence (-1) (ξ p, τ p)))
    (hf : Continuous f) :
    ∃ p, woodhouseIntegral ξ τ f p = woodhouseIntegral ξ τ f (-p) := by
  obtain ⟨hx, ht⟩ := (woodhouse_continuous_iff_two_incidence ξ τ).mpr ⟨hplus, hminus⟩
  exact thm_6_2_woodhouse_dim2 ξ τ f hx ht hf

theorem cor_6_3_woodhouse_two_incidence
    (ξ τ : Sphere 2 → ℂ) (f : ℂ × ℂ × ℂ → ℂ)
    (hplus : Continuous (fun p => Woodhouse.incidence 1 (ξ p, τ p)))
    (hminus : Continuous (fun p => Woodhouse.incidence (-1) (ξ p, τ p)))
    (hf : Continuous f) :
    ∃ p : Sphere 2, woodhouseIntegral ξ τ f p = woodhouseIntegral ξ τ f (-p) ∧
      ∃ d : DiscreteArc p (-p),
      ∃ k : DiscreteArc (complexCoordinates (woodhouseIntegral ξ τ f p))
          (complexCoordinates (woodhouseIntegral ξ τ f p)),
      (∀ t : unitInterval, k.path t = complexCoordinates (woodhouseIntegral ξ τ f (d.path t))) ∧
      k.path.Homotopic (Path.refl _) := by
  obtain ⟨hx, ht⟩ := (woodhouse_continuous_iff_two_incidence ξ τ).mpr ⟨hplus, hminus⟩
  exact cor_6_3_woodhouse_dim2 ξ τ f hx ht hf

/-- Eq. (9) of Woodhouse: z is a pure change of representative with
h_+=1, h_-=0. Its full contour contribution is exactly zero. -/
theorem woodhouse_gauge_z_closed_zero {X : Type*}
    (ξ τ : X → ℂ) (p : X) :
    woodhouseIntegral ξ τ (fun q => q.2.2) p = 0 := by
  rw [woodhouse_parameterization, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change woodhouseAngularSubarc ξ τ (fun q => q.2.2) p 0 (2 * Real.pi) = 0
  rw [woodhouseAngularSubarc_third]
  have hp : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by
    simpa only [zero_add] using periodic_circleMap 0 1 0
  rw [hp, sub_self, mul_zero]

/-- A valid change of representative of the zero field can destroy
every equal-value split of the specific quarter-circle. This is stronger
than an obstruction for an unspecified smooth integrand: the field
itself does not determine the existence of an equal subarc split. -/
theorem thm_6_5_woodhouse_gauge_obstruction {X : Type*}
    (ξ τ : X → ℂ) (p : X) :
    woodhouseIntegral ξ τ (fun _ => 0) p =
      woodhouseIntegral ξ τ (fun q => q.2.2) p ∧
    (∃ s : ℝ, 0 < s ∧ s < Real.pi / 2 ∧
      woodhouseAngularSubarc ξ τ (fun _ => 0) p 0 s =
      woodhouseAngularSubarc ξ τ (fun _ => 0) p s (Real.pi / 2)) ∧
    (¬ ∃ s : ℝ, woodhouseAngularSubarc ξ τ (fun q => q.2.2) p 0 s =
      woodhouseAngularSubarc ξ τ (fun q => q.2.2) p s (Real.pi / 2)) := by
  refine ⟨?_, ?_, thm_6_5_actual_woodhouse_quarter_circle ξ τ p⟩
  · rw [woodhouse_gauge_z_closed_zero, woodhouse_parameterization]
    simp [woodhouseIntegrand]
  · refine ⟨Real.pi / 4, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
    simp [woodhouseAngularSubarc, woodhouseIntegrand]

/-- A fixed complex direction for the actual pulled-back contour density
is sufficient, even without reflection symmetry. Apply the real IVT
to its scalar primitive; no classical result is re-proved. -/
theorem thm_6_5_woodhouse_fixed_phase
    {X : Type*} (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (p : X)
    (a b : ℝ) (hab : a ≤ b) (c : ℂ) (r : ℝ → ℝ) (hr : Continuous r)
    (hphase : ∀ θ, Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ) =
      c * (r θ : ℂ)) :
    ∃ s ∈ Icc a b, woodhouseAngularSubarc ξ τ f p a s =
      woodhouseAngularSubarc ξ τ f p s b := by
  let A : ℝ → ℝ := fun t => ∫ θ in a..t, r θ
  have hc : Continuous A := intervalIntegral.continuous_primitive (hr.intervalIntegrable) a
  have hmid : (A a + A b) / 2 ∈ uIcc (A a) (A b) := by
    rcases le_total (A a) (A b) with h | h
    · rw [uIcc_of_le h]
      exact ⟨by linarith, by linarith⟩
    · rw [uIcc_of_ge h]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_uIcc hc.continuousOn hmid
  rw [uIcc_of_le hab] at hs
  have hAa : A a = 0 := by simp [A]
  have hhe : A s = (A a + A b) / 2 := he
  have hadd : A s + (∫ θ in s..b, r θ) = A b :=
    intervalIntegral.integral_add_adjacent_intervals (hr.intervalIntegrable a s)
      (hr.intervalIntegrable s b)
  have hscalar : (∫ θ in a..s, r θ) = ∫ θ in s..b, r θ := by
    change A s = _
    linarith
  have hform (u v : ℝ) : woodhouseAngularSubarc ξ τ f p u v =
      (2 * (Real.pi : ℂ))⁻¹ * (c * ((∫ θ in u..v, r θ : ℝ) : ℂ)) := by
    unfold woodhouseAngularSubarc
    rw [show (fun θ : ℝ => Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)) =
      (fun θ : ℝ => c * (r θ : ℂ)) from funext hphase,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  refine ⟨s, hs, ?_⟩
  rw [hform, hform, hscalar]

abbrev PetersAmbient := EuclideanSpace ℝ (Fin 3)

/-- §4.8 with a genuine integral position law and integrable velocity
on the article's unit interval. No bounded-speed assumption is needed. -/
theorem lemma_4_8_integrable_velocity
    (γ : unitInterval → Sphere 2) (v : ℝ → PetersAmbient)
    (hv : IntervalIntegrable v volume 0 1)
    (htraj : ∀ t : unitInterval, (γ t).val =
      (γ 0).val + ∫ u in (0 : ℝ)..(t : ℝ), v u) :
    Continuous γ := by
  have hc : ContinuousOn (fun t : ℝ => ∫ u in (0 : ℝ)..t, v u) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hv
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
  have hC : Continuous (fun t : unitInterval => (γ 0).val +
      ∫ u in (0 : ℝ)..(t : ℝ), v u) :=
    continuous_const.add hc.restrict
  apply continuous_induced_rng.2
  change Continuous (fun t : unitInterval => (γ t).val)
  rw [show (fun t : unitInterval => (γ t).val) =
      (fun t : unitInterval => (γ 0).val +
        ∫ u in (0 : ℝ)..(t : ℝ), v u) from funext htraj]
  exact hC

/-- §5.2 with both initial and final time parameters and the actual
initial spherical position. A jointly continuous velocity family and
its integral position law imply joint continuity of the position map.
The sphere constraint and integral law are explicit model inputs. -/
theorem lemma_5_2_integral_velocity_family
    (H : (ℝ × ℝ) × Sphere 2 → Sphere 2)
    (v : Sphere 2 → ℝ → PetersAmbient)
    (hv : Continuous (fun p : Sphere 2 × ℝ => v p.1 p.2))
    (htraj : ∀ p : (ℝ × ℝ) × Sphere 2, (H p).val =
      p.2.val + ∫ t in p.1.1..p.1.2, v p.2 t) :
    Continuous H := by
  have hp : Continuous (fun p : Sphere 2 × ℝ =>
      ∫ t in (0 : ℝ)..p.2, v p.1 t) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (f := v) hv
  have hf := hp.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst) :
    Continuous (fun p : (ℝ × ℝ) × Sphere 2 => (p.2, p.1.2)))
  have hi := hp.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst) :
    Continuous (fun p : (ℝ × ℝ) × Sphere 2 => (p.2, p.1.1)))
  have hx : Continuous (fun p : (ℝ × ℝ) × Sphere 2 => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have he (p : (ℝ × ℝ) × Sphere 2) :
      (∫ t in (0 : ℝ)..p.1.2, v p.2 t) -
        (∫ t in (0 : ℝ)..p.1.1, v p.2 t) =
        ∫ t in p.1.1..p.1.2, v p.2 t := by
    have h : Continuous (v p.2) :=
      hv.comp (continuous_const.prodMk continuous_id :
        Continuous (fun t : ℝ => (p.2, t)))
    exact intervalIntegral.integral_interval_sub_left
      (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)
  apply continuous_induced_rng.2
  change Continuous (fun p : (ℝ × ℝ) × Sphere 2 => (H p).val)
  have heq : (fun p : (ℝ × ℝ) × Sphere 2 => (H p).val) =
      (fun p => p.2.val + ((∫ t in (0 : ℝ)..p.1.2, v p.2 t) -
        (∫ t in (0 : ℝ)..p.1.1, v p.2 t))) := by
    funext p
    rw [htraj p, he p]
  rw [heq]
  exact hx.add (hf.sub hi)

end
end Peters2024

#print axioms Peters2024.woodhouse_continuous_iff_two_incidence
#print axioms Peters2024.thm_6_2_woodhouse_two_incidence
#print axioms Peters2024.cor_6_3_woodhouse_two_incidence
#print axioms Peters2024.woodhouse_gauge_z_closed_zero
#print axioms Peters2024.thm_6_5_woodhouse_gauge_obstruction
#print axioms Peters2024.thm_6_5_woodhouse_fixed_phase
#print axioms Peters2024.lemma_4_8_integrable_velocity
#print axioms Peters2024.lemma_5_2_integral_velocity_family
