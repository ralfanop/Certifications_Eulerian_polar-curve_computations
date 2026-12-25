import M15_V574C_StaticSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The entire static minor series, including the exact ordered-chamber
reduction with respect to the actual sigma-finite static mass measure. -/
noncomputable section
set_option maxHeartbeats 1700000
open MeasureTheory Set Filter Topology Matrix BigOperators
open scoped ENNReal
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator)
local notation "ω" => gen.staticMassMeasure

theorem static_minor_term_entire (n : ℕ) :
    Differentiable ℂ (fun ξ : ℂ => (-ξ)^(n+1)*gen.staticCoeff n) :=
  ((differentiable_id.neg).pow _).mul (differentiable_const _)

theorem staticMinorDet_entire : Differentiable ℂ gen.staticMinorDet := by
  intro z
  let R := ‖z‖+1
  let a : ℕ → ℝ := fun n => (R*gen.staticTraceMass)^(n+1)/((n+1).factorial:ℝ)
  have ha : Summable a :=
    (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (R*gen.staticTraceMass))
  have hm (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) R) :
      ‖(-w)^(n+1)*gen.staticCoeff n‖ ≤ a n := by
    have hn : ‖w‖ ≤ R := (by simpa [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < R).le
    rw [norm_mul,norm_pow,norm_neg]
    unfold a
    rw [mul_pow,mul_div_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn _) (gen.staticCoeff_norm_bound n)
      (norm_nonneg _) (pow_nonneg (by positivity : 0 ≤ R) _)
  have hd := Complex.differentiableOn_tsum_of_summable_norm ha
    (fun n => (gen.static_minor_term_entire n).differentiableOn) Metric.isOpen_ball hm
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [R,Metric.mem_ball,dist_zero_right]
  exact (differentiableAt_const (1:ℂ)).add (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz))

theorem static_permute_preserving {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (permuteTuple p) (productMeasure n ω) (productMeasure n ω) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => ω) p.symm

theorem static_chamber_integral {n : ℕ} (p : Equiv.Perm (Fin n)) (f : TupleSpace n → ℂ)
    (hs : ∀ q : Equiv.Perm (Fin n), ∀ x, f (x ∘ q) = f x) :
    ∫ x in strictChamber p, f x ∂productMeasure n ω =
    ∫ x in strictChamber (Equiv.refl (Fin n)), f x ∂productMeasure n ω := by
  rw [← integral_indicator (strictChamber_measurable p),
    ← integral_indicator (strictChamber_measurable (Equiv.refl (Fin n)))]
  rw [← (gen.static_permute_preserving p).integral_comp'
    ((strictChamber (Equiv.refl (Fin n))).indicator f)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← strictChamber_preimage p]
  by_cases hx : permuteTuple p x ∈ strictChamber (Equiv.refl (Fin n))
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (permuteTuple p) ⁻¹'
      strictChamber (Equiv.refl (Fin n)) from hx), permuteTuple_apply, hs]
  · rw [indicator_of_not_mem hx, indicator_of_not_mem (show x ∉ (permuteTuple p) ⁻¹'
      strictChamber (Equiv.refl (Fin n)) from hx)]

theorem static_symmetric_integral_factorial {n : ℕ} (f : TupleSpace n → ℂ)
    (hf : Integrable f (productMeasure n ω))
    (hs : ∀ q : Equiv.Perm (Fin n), ∀ x, f (x ∘ q) = f x)
    (hz : ∀ x, ¬ Function.Injective x → f x = 0) :
    ∫ x, f x ∂productMeasure n ω =
      (n.factorial : ℂ) * ∫ x in strictChamber (Equiv.refl (Fin n)), f x ∂productMeasure n ω := by
  let s := ⋃ p : Equiv.Perm (Fin n), strictChamber p
  have hm : MeasurableSet s := MeasurableSet.iUnion strictChamber_measurable
  have hzero : ∫ x in sᶜ, f x ∂productMeasure n ω = 0 := by
    rw [← integral_zero (α := TupleSpace n) (μ := (productMeasure n ω).restrict sᶜ) (G := ℂ)]
    apply setIntegral_congr_fun hm.compl
    intro x hx
    apply hz
    intro hi
    exact hx (by change x ∈ ⋃ p : Equiv.Perm (Fin n), strictChamber p
                 rw [strictChamber_union]; exact hi)
  have h := integral_add_compl hm hf
  rw [hzero,add_zero] at h
  rw [← h]
  change (∫ x in ⋃ p : Equiv.Perm (Fin n), strictChamber p, f x ∂productMeasure n ω) = _
  rw [integral_fintype_iUnion strictChamber_measurable (strictChamber_disjoint n) (fun _ => hf.integrableOn)]
  simp only [gen.static_chamber_integral _ f hs,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem staticCoeff_ordered (n : ℕ) :
    gen.staticCoeff n = ∫ x in strictChamber (Equiv.refl (Fin (n+1))),
      gen.staticMinor x ∂productMeasure (n+1) ω := by
  rw [staticCoeff,gen.static_symmetric_integral_factorial gen.staticMinor (gen.staticMinor_integrable n)
    (fun p x => gen.staticMinor_perm p x) (fun x hx => gen.staticMinor_collision x hx)]
  exact (mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero (n+1)))

-- This is the complete integrand in the static Volterra expansion on its ordered chamber.
theorem staticCoeff_ordered_gaps (n : ℕ) :
    gen.staticCoeff n = ∫ x in strictChamber (Equiv.refl (Fin (n+1))),
      (gen.staticJ (x (Fin.last n)):ℂ) * ∏ j : Fin n,
      ((gen.staticJ (x j.castSucc):ℂ)-(gen.staticJ (x j.succ):ℂ)) ∂productMeasure (n+1) ω := by
  rw [gen.staticCoeff_ordered]
  apply setIntegral_congr_fun (strictChamber_measurable _)
  intro x hx
  exact static_ordered_minor gen.staticJ n x (show StrictMono x from hx).monotone

end M15.Normalized.Generator
