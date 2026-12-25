import M15_V574C_StaticEntire
import M15_V574C_StaticPaths

/-! The actual static Volterra series, globally convergent for every complex
coupling, and its integral equation on the Eulerian half-line. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology BigOperators
open scoped ENNReal
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator)
local notation "ω" => gen.staticMassMeasure

def staticOrderedReal (n : ℕ) : ℝ :=
  ∫ a in strictChamber (Equiv.refl (Fin (n+1))), (gen.staticMinor a).re ∂productMeasure (n+1) ω

theorem staticOrderedReal_nonneg (n : ℕ) : 0 ≤ gen.staticOrderedReal n :=
  integral_nonneg (fun a => (gen.staticMinor_real_nonneg n a).2)

theorem staticCoeff_eq_real (n : ℕ) : gen.staticCoeff n = (gen.staticOrderedReal n:ℂ) := by
  rw [gen.staticCoeff_ordered,staticOrderedReal]
  calc
    _ = ∫ a in strictChamber (Equiv.refl (Fin (n+1))), ((gen.staticMinor a).re:ℂ) ∂productMeasure (n+1) ω :=
      integral_congr_ae (ae_of_all _ fun a => (gen.staticMinor_real_nonneg n a).1)
    _ = _ := integral_complex_ofReal

theorem staticOrderedReal_bound (n : ℕ) :
    gen.staticOrderedReal n ≤ gen.staticTraceMass^(n+1)/((n+1).factorial:ℝ) := by
  have h := gen.staticCoeff_norm_bound n
  rw [gen.staticCoeff_eq_real,Complex.norm_real,Real.norm_of_nonneg (gen.staticOrderedReal_nonneg n)] at h
  exact h

theorem staticPath_ordered_integral (n : ℕ) (x : ℝ) :
    ∫ a, gen.staticPath (n+1) x a ∂productMeasure (n+1) ω =
      ∫ a in strictChamber (Equiv.refl (Fin (n+1))), gen.staticPath (n+1) x a ∂productMeasure (n+1) ω := by
  rw [← integral_indicator (strictChamber_measurable _)]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    by_cases ha : a ∈ strictChamber (Equiv.refl (Fin (n+1)))
    · rw [indicator_of_mem ha]
    · rw [indicator_of_not_mem ha]
      exact gen.staticPath_zero_nonordered n x a (by simpa [strictChamber] using ha)

theorem staticIter_bound_coeff (n : ℕ) (x : ℝ) : gen.staticIter (n+1) x ≤ gen.staticOrderedReal n := by
  rw [gen.staticIter_integral,gen.staticPath_ordered_integral,staticOrderedReal]
  apply integral_mono (gen.staticPath_integrable _ _).integrableOn
    ((Complex.reCLM.integrable_comp (gen.staticMinor_integrable n)).integrableOn)
  exact gen.staticPath_bound_minor n x

theorem staticIter_factorial_bound (n : ℕ) (x : ℝ) :
    gen.staticIter n x ≤ gen.staticTraceMass^n/(n.factorial:ℝ) := by
  cases n with
  | zero => simp [staticIter]
  | succ n => exact (gen.staticIter_bound_coeff n x).trans (gen.staticOrderedReal_bound n)

def staticY (ξ : ℂ) (x : ℝ) : ℂ := ∑' n : ℕ, (-ξ)^n*(gen.staticIter n x:ℂ)

theorem staticY_term_bound (ξ : ℂ) (n : ℕ) (x : ℝ) :
    ‖(-ξ)^n*(gen.staticIter n x:ℂ)‖ ≤ (‖ξ‖*gen.staticTraceMass)^n/(n.factorial:ℝ) := by
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_of_nonneg (gen.staticIter_nonneg n x),mul_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (gen.staticIter_factorial_bound n x) (pow_nonneg (norm_nonneg _) _)

theorem staticY_summable (ξ : ℂ) (x : ℝ) :
    Summable (fun n : ℕ => ‖(-ξ)^n*(gen.staticIter n x:ℂ)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => gen.staticY_term_bound ξ n x)
    (Real.summable_pow_div_factorial (‖ξ‖*gen.staticTraceMass))

theorem staticY_integral_tsum (ξ : ℂ) (x : ℝ) :
    ∫ y, (gen.staticGap x y:ℂ)*gen.staticY ξ y ∂ω =
      ∑' n : ℕ, (-ξ)^n*(gen.staticIter (n+1) x:ℂ) := by
  let a : ℕ → ℝ := fun n => (‖ξ‖*gen.staticTraceMass)^n/(n.factorial:ℝ)
  have ha : Summable a := Real.summable_pow_div_factorial _
  let f : ℕ → ℝ → ℂ := fun n y => (gen.staticGap x y:ℂ)*((-ξ)^n*(gen.staticIter n y:ℂ))
  have hm (n : ℕ) : StronglyMeasurable (f n) :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable
      ((gen.staticGap_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable)).mul
      (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable (gen.staticIter_meas n)))
  have hb (n : ℕ) (y : ℝ) : ‖f n y‖ ≤ gen.staticJ y*a n := by
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.staticGap_nonneg x y)]
    exact mul_le_mul (gen.staticGap_le x y) (gen.staticY_term_bound ξ n y) (norm_nonneg _) (gen.staticJ_nonneg _)
  have hi (n : ℕ) : Integrable (f n) ω :=
    (gen.staticDiagonal_integrable.mul_const (a n)).mono' (hm n).aestronglyMeasurable (ae_of_all _ (hb n))
  have hs : Summable (fun n => ∫ y, ‖f n y‖ ∂ω) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ (ha.mul_left gen.staticTraceMass)
    intro n
    calc
      _ ≤ ∫ y, gen.staticJ y*a n ∂ω := integral_mono (hi n).norm (gen.staticDiagonal_integrable.mul_const _) (hb n)
      _ = gen.staticTraceMass*a n := integral_mul_const _ _
  have he (n : ℕ) : (∫ y, f n y ∂ω) = (-ξ)^n*(gen.staticIter (n+1) x:ℂ) := by
    unfold f
    simp_rw [show ∀ y, (gen.staticGap x y:ℂ)*((-ξ)^n*(gen.staticIter n y:ℂ)) =
      (-ξ)^n*((gen.staticGap x y*gen.staticIter n y:ℝ):ℂ) from fun y => by push_cast; ring]
    rw [integral_const_mul,integral_complex_ofReal,staticIter]
  simp_rw [← he]
  calc
    _ = ∫ y, ∑' n : ℕ, f n y ∂ω := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (gen.staticGap x y:ℂ)*(∑' n : ℕ, (-ξ)^n*(gen.staticIter n y:ℂ)) =
          ∑' n : ℕ, (gen.staticGap x y:ℂ)*((-ξ)^n*(gen.staticIter n y:ℂ))
        exact tsum_mul_left.symm
    _ = _ := (integral_tsum_of_summable_integral_norm hi hs).symm

theorem staticY_equation (ξ : ℂ) (x : ℝ) :
    gen.staticY ξ x = 1-ξ*(∫ y, (gen.staticGap x y:ℂ)*gen.staticY ξ y ∂ω) := by
  rw [gen.staticY_integral_tsum]
  unfold staticY
  rw [(gen.staticY_summable ξ x).of_norm.tsum_eq_zero_add]
  simp only [pow_zero,staticIter,Complex.ofReal_one,mul_one]
  rw [sub_eq_add_neg,← neg_mul,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ']
  ring

theorem staticMass_ae_nonneg : ∀ᵐ y ∂ω, 0 ≤ y := by
  exact (withDensity_absolutelyContinuous (volume.restrict (Ici 0)) _).ae_le
    (ae_restrict_mem measurableSet_Ici)

theorem staticY_halfline_equation (ξ : ℂ) (x : ℝ) :
    gen.staticY ξ x = 1-ξ*(∫ y in Icc 0 x, ((gen.staticJ y:ℂ)-(gen.staticJ x:ℂ))*gen.staticY ξ y ∂ω) := by
  rw [gen.staticY_equation]
  congr 2
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [gen.staticMass_ae_nonneg] with y hy
  by_cases h : y ≤ x
  · rw [indicator_of_mem (show y ∈ Icc 0 x from ⟨hy,h⟩),gen.staticGap_above h]
    push_cast
    rfl
  · rw [indicator_of_not_mem (show y ∉ Icc 0 x from fun hm => h hm.2),gen.staticGap_zero (le_of_not_ge h),Complex.ofReal_zero,zero_mul]

end M15.Normalized.Generator
