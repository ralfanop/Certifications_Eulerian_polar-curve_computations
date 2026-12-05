import PetersIncidenceGaugeTrajectory
import Mathlib

/-!
Article-specific existential repair of §6.5 / Remark 6.6.
Woodhouse (1992), p.199 Eq.(9) permits f -> f + c z (h_+=c constant).
For each prescribed proper arc with distinct endpoints, the unique coefficient
c in this one-dimensional gauge family can enforce bisection at any chosen
strictly intermediate angular parameter. The complete field is unchanged
at every event. This does NOT produce one universal representative that
bisects every arc, or prove the fixed-representative statement.
-/
namespace Peters2024
noncomputable section
set_option maxHeartbeats 1000000
open Metric MeasureTheory Set Complex

def woodhouseGaugeAdd (f : ℂ × ℂ × ℂ → ℂ) (c : ℂ) :
    ℂ × ℂ × ℂ → ℂ := fun q => f q + c * q.2.2

private theorem continuous_fixed_woodhouse_density {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (p : X) (hf : Continuous f) :
    Continuous (fun θ : ℝ =>
      Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)) := by
  have h := continuous_woodhouse_angular (X := Unit)
    (fun _ => ξ p) (fun _ => τ p) f continuous_const continuous_const hf
  have hc := h.comp (continuous_const.prodMk continuous_id :
    Continuous (fun θ : ℝ => ((), θ)))
  change Continuous (fun θ : ℝ => Complex.I *
    woodhouseIntegrand (fun _ : Unit => ξ p) (fun _ : Unit => τ p) f () (circleMap 0 1 θ)) at hc
  simpa only [woodhouseIntegrand] using hc

/-- Actual angular contour integral is affine in the permitted gauge. -/
theorem woodhouseAngularSubarc_gaugeAdd {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f)
    (c : ℂ) (p : X) (a b : ℝ) :
    woodhouseAngularSubarc ξ τ (woodhouseGaugeAdd f c) p a b =
      woodhouseAngularSubarc ξ τ f p a b +
        c * woodhouseAngularSubarc ξ τ (fun q => q.2.2) p a b := by
  let g : ℝ → ℂ := fun θ =>
    Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)
  let h : ℝ → ℂ := fun θ =>
    Complex.I * woodhouseIntegrand ξ τ (fun q => q.2.2) p (circleMap 0 1 θ)
  have hg : Continuous g := continuous_fixed_woodhouse_density ξ τ f p hf
  have hh : Continuous h := continuous_fixed_woodhouse_density ξ τ _ p
    (continuous_snd.comp continuous_snd)
  have he : (fun θ : ℝ => Complex.I *
      woodhouseIntegrand ξ τ (woodhouseGaugeAdd f c) p (circleMap 0 1 θ)) =
        fun θ => g θ + c * h θ := by
    funext θ
    simp only [woodhouseIntegrand, woodhouseGaugeAdd, g, h]
    ring
  unfold woodhouseAngularSubarc
  have hch : Continuous (fun θ : ℝ => c * h θ) := continuous_const.mul hh
  have hi : (∫ θ in a..b, g θ + c * h θ) =
      (∫ θ in a..b, g θ) + (∫ θ in a..b, c * h θ) :=
    intervalIntegral.integral_add (hg.intervalIntegrable a b) (hch.intervalIntegrable a b)
  have hmul : (∫ θ in a..b, c * h θ) = c * (∫ θ in a..b, h θ) :=
    intervalIntegral.integral_const_mul c h
  rw [he, hi, hmul]
  change (2 * (Real.pi : ℂ))⁻¹ *
      ((∫ θ in a..b, g θ) + c * (∫ θ in a..b, h θ)) =
    (2 * (Real.pi : ℂ))⁻¹ * (∫ θ in a..b, g θ) +
      c * ((2 * (Real.pi : ℂ))⁻¹ * (∫ θ in a..b, h θ))
  ring

/-- The gauge preserves the original field at every event, not only
at the event whose subarc is being bisected. -/
theorem woodhouseIntegral_gaugeAdd {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f)
    (c : ℂ) (p : X) :
    woodhouseIntegral ξ τ (woodhouseGaugeAdd f c) p =
      woodhouseIntegral ξ τ f p := by
  have h (F : ℂ × ℂ × ℂ → ℂ) :
      woodhouseIntegral ξ τ F p =
        woodhouseAngularSubarc ξ τ F p 0 (2 * Real.pi) := by
    rw [woodhouse_parameterization, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rfl
  rw [h, h, woodhouseAngularSubarc_gaugeAdd ξ τ f hf c p]
  rw [← h (fun q => q.2.2), woodhouse_gauge_z_closed_zero, mul_zero, add_zero]

def woodhouseSubarcDefect {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (p : X) (a s b : ℝ) : ℂ :=
  woodhouseAngularSubarc ξ τ f p a s - woodhouseAngularSubarc ξ τ f p s b

theorem woodhouseSubarcDefect_gaugeAdd {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f)
    (c : ℂ) (p : X) (a s b : ℝ) :
    woodhouseSubarcDefect ξ τ (woodhouseGaugeAdd f c) p a s b =
      woodhouseSubarcDefect ξ τ f p a s b +
      c * woodhouseSubarcDefect ξ τ (fun q => q.2.2) p a s b := by
  unfold woodhouseSubarcDefect
  rw [woodhouseAngularSubarc_gaugeAdd ξ τ f hf c p,
    woodhouseAngularSubarc_gaugeAdd ξ τ f hf c p]
  ring

/-- The gauge has a nonzero bisection defect at every candidate split
when the endpoints on the circle are distinct. The midpoint of the
chord of distinct unit vectors is strictly inside the unit disk. -/
theorem woodhouse_gauge_defect_ne_zero {X : Type*}
    (ξ τ : X → ℂ) (p : X) (a s b : ℝ)
    (hab : circleMap 0 1 a ≠ circleMap 0 1 b) :
    woodhouseSubarcDefect ξ τ (fun q => q.2.2) p a s b ≠ 0 := by
  let A := circleMap 0 1 a
  let M := circleMap 0 1 s
  let C := circleMap 0 1 b
  have hA : ‖A‖ = 1 := by simp [A]
  have hM : ‖M‖ = 1 := by simp [M]
  have hC : ‖C‖ = 1 := by simp [C]
  have hN : (2 * (Real.pi : ℂ))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  intro h
  unfold woodhouseSubarcDefect at h
  rw [woodhouseAngularSubarc_third, woodhouseAngularSubarc_third] at h
  have he := mul_left_cancel₀ hN (sub_eq_zero.mp h)
  change M - A = C - M at he
  have hm : (2 : ℂ) * M = A + C := by linear_combination he
  have hn : ‖A + C‖ = 2 := by rw [← hm, norm_mul, hM]; norm_num
  have ha := norm_add_sq_real A C
  have hs := norm_sub_sq_real A C
  rw [hn, hA, hC] at ha
  rw [hA, hC] at hs
  have hz : ‖A - C‖ = 0 := by nlinarith [norm_nonneg (A-C)]
  exact hab (sub_eq_zero.mp (norm_eq_zero.mp hz))

/-- Unique coefficient in the linear family c*z for a prescribed
split. This is constructive and independent of an IVT in the complex
plane. Its value may depend on the event and arc. -/
theorem thm_6_5_woodhouse_gauge_unique {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f)
    (p : X) (a s b : ℝ)
    (hab : circleMap 0 1 a ≠ circleMap 0 1 b) :
    ∃! c : ℂ,
      woodhouseAngularSubarc ξ τ (woodhouseGaugeAdd f c) p a s =
        woodhouseAngularSubarc ξ τ (woodhouseGaugeAdd f c) p s b := by
  let D := woodhouseSubarcDefect ξ τ f p a s b
  let G := woodhouseSubarcDefect ξ τ (fun q => q.2.2) p a s b
  have hG : G ≠ 0 := woodhouse_gauge_defect_ne_zero ξ τ p a s b hab
  let c : ℂ := -D/G
  have hsolve : ∀ d : ℂ,
      woodhouseSubarcDefect ξ τ (woodhouseGaugeAdd f d) p a s b =
        D + d*G := fun d => woodhouseSubarcDefect_gaugeAdd ξ τ f hf d p a s b
  have hc : D+c*G = 0 := by
    dsimp [c]
    rw [div_mul_cancel₀ _ hG]
    ring
  refine ⟨c, ?_, ?_⟩
  · apply sub_eq_zero.mp
    change woodhouseSubarcDefect ξ τ (woodhouseGaugeAdd f c) p a s b = 0
    rw [hsolve, hc]
  · intro d hd
    have hd' : woodhouseSubarcDefect ξ τ (woodhouseGaugeAdd f d) p a s b = 0 :=
      sub_eq_zero.mpr hd
    rw [hsolve] at hd'
    apply (mul_right_cancel₀ hG)
    linear_combination hd' - hc

/-- Existential reading of §6.5: the same Woodhouse field admits a
representative for which the two angular subarcs have equal integrals.
The representative is selected for this particular arc. -/
theorem thm_6_5_woodhouse_gauge_midpoint {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f)
    (p : X) (a b : ℝ) (hab : a < b)
    (hne : circleMap 0 1 a ≠ circleMap 0 1 b) :
    ∃ (c : ℂ) (s : ℝ), a < s ∧ s < b ∧
      (∀ q : X, woodhouseIntegral ξ τ (woodhouseGaugeAdd f c) q =
        woodhouseIntegral ξ τ f q) ∧
      woodhouseAngularSubarc ξ τ (woodhouseGaugeAdd f c) p a s =
        woodhouseAngularSubarc ξ τ (woodhouseGaugeAdd f c) p s b := by
  obtain ⟨c, hc, _⟩ := thm_6_5_woodhouse_gauge_unique ξ τ f hf p a ((a+b)/2) b hne
  exact ⟨c, (a+b)/2, by linarith, by linarith,
    woodhouseIntegral_gaugeAdd ξ τ f hf c, hc⟩

/-- The fixed-representative reading of §6.5, for a real-valued
twistor function, with nonzero total integral on the prescribed arc.
No change of gauge is made. Nonvanishing rules out the endpoint-only
solutions allowed by the closed-interval fixed-phase theorem.
Woodhouse (1992), p.199, §3 includes real-valued conjugate-pair
twistor functions. The real-valued and nonvanishing hypotheses
cannot be silently dropped from this corrected statement. -/
theorem thm_6_5_woodhouse_real_fixed_strict {X : Type*}
    (ξ τ : X → ℂ) (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f)
    (hreal : ∀ q : ℂ × ℂ × ℂ, (f q).im = 0)
    (p : X) (a b : ℝ) (hab : a < b)
    (htotal : woodhouseAngularSubarc ξ τ f p a b ≠ 0) :
    ∃ s : ℝ, a < s ∧ s < b ∧
      woodhouseAngularSubarc ξ τ f p a s =
        woodhouseAngularSubarc ξ τ f p s b := by
  let r : ℝ → ℝ := fun θ =>
    (Complex.I * woodhouseIntegrand ξ τ f p (circleMap 0 1 θ)).im
  have hr : Continuous r := Complex.continuous_im.comp
    (continuous_fixed_woodhouse_density ξ τ f p hf)
  have hphase (θ : ℝ) : Complex.I *
      woodhouseIntegrand ξ τ f p (circleMap 0 1 θ) =
      Complex.I * (r θ : ℂ) := by
    apply Complex.ext
    · simp [r, Complex.mul_re, Complex.mul_im, woodhouseIntegrand, hreal]
    · simp [r, Complex.mul_re, Complex.mul_im]
  obtain ⟨s, hs, he⟩ := thm_6_5_woodhouse_fixed_phase ξ τ f p
    a b hab.le Complex.I r hr hphase
  have hz (u : ℝ) : woodhouseAngularSubarc ξ τ f p u u = 0 := by
    simp [woodhouseAngularSubarc]
  have has : a < s := by
    apply lt_of_le_of_ne hs.1
    intro h
    rw [← h, hz] at he
    exact htotal he.symm
  have hsb : s < b := by
    apply lt_of_le_of_ne hs.2
    intro h
    rw [h, hz] at he
    exact htotal he
  exact ⟨s, has, hsb, he⟩

end
end Peters2024

#print axioms Peters2024.woodhouseAngularSubarc_gaugeAdd
#print axioms Peters2024.woodhouseIntegral_gaugeAdd
#print axioms Peters2024.woodhouseSubarcDefect_gaugeAdd
#print axioms Peters2024.woodhouse_gauge_defect_ne_zero
#print axioms Peters2024.thm_6_5_woodhouse_gauge_unique
#print axioms Peters2024.thm_6_5_woodhouse_gauge_midpoint
#print axioms Peters2024.thm_6_5_woodhouse_real_fixed_strict
