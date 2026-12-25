import M15_V574B_StaticGeneral
import M15_Jost540_StaticMinors
import M15_Jost522_PermutationChambers
import Mathlib.MeasureTheory.Integral.Pi

/-! Absolute convergence of the complete static minor series of the
actual positive kernel, with a factorial trace majorant. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology Matrix BigOperators
open scoped ENNReal
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator)

local notation "ω" => gen.staticMassMeasure

def staticMinor {n : ℕ} (x : TupleSpace n) : ℂ :=
  (staticMaxMatrix gen.staticJ x).det

theorem staticMinor_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (x : TupleSpace n) :
    gen.staticMinor (x ∘ p) = gen.staticMinor x := by
  unfold staticMinor
  have h : staticMaxMatrix gen.staticJ (x ∘ p) = (staticMaxMatrix gen.staticJ x).submatrix p p := rfl
  rw [h,Matrix.det_submatrix_equiv_self]

theorem staticMinor_collision {n : ℕ} (x : TupleSpace n) (hx : ¬ Function.Injective x) :
    gen.staticMinor x = 0 := by
  classical
  unfold Function.Injective at hx
  push_neg at hx
  obtain ⟨i,j,he,hne⟩ := hx
  apply Matrix.det_zero_of_row_eq hne
  funext k
  change (gen.staticJ (max (x i) (x k)):ℂ) = (gen.staticJ (max (x j) (x k)):ℂ)
  rw [he]

theorem staticMinor_real_nonneg (n : ℕ) (x : TupleSpace (n+1)) :
    gen.staticMinor x = ((gen.staticMinor x).re:ℂ) ∧ 0 ≤ (gen.staticMinor x).re := by
  let p := Tuple.sort x
  have hm : Monotone (x ∘ p) := Tuple.monotone_sort x
  rw [← gen.staticMinor_perm p x]
  constructor
  · unfold staticMinor
    rw [static_ordered_minor gen.staticJ n (x ∘ p) hm]
    have he : (gen.staticJ ((x ∘ p) (Fin.last n)):ℂ) *
        ∏ j : Fin n, ((gen.staticJ ((x ∘ p) j.castSucc):ℂ)-(gen.staticJ ((x ∘ p) j.succ):ℂ)) =
        ((gen.staticJ ((x ∘ p) (Fin.last n))*∏ j : Fin n,
          (gen.staticJ ((x ∘ p) j.castSucc)-gen.staticJ ((x ∘ p) j.succ)):ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.ofReal_re]
  · exact static_ordered_minor_nonneg gen.staticJ gen.staticJ_nonneg gen.staticJ_antitone n (x ∘ p) hm

theorem staticMinor_norm_bound (n : ℕ) (x : TupleSpace (n+1)) :
    ‖gen.staticMinor x‖ ≤ ∏ i : Fin (n+1), gen.staticJ (x i) := by
  let p := Tuple.sort x
  have hm : Monotone (x ∘ p) := Tuple.monotone_sort x
  rw [(gen.staticMinor_real_nonneg n x).1,Complex.norm_real,
    Real.norm_of_nonneg (gen.staticMinor_real_nonneg n x).2,← gen.staticMinor_perm p x]
  calc
    _ ≤ ∏ i : Fin (n+1), gen.staticJ ((x ∘ p) i) := static_ordered_minor_diag_bound gen.staticJ gen.staticJ_nonneg gen.staticJ_antitone n (x ∘ p) hm
    _ = _ := Equiv.prod_comp p (fun i => gen.staticJ (x i))

theorem staticMinor_meas (n : ℕ) : Measurable (gen.staticMinor : TupleSpace n → ℂ) := by
  unfold staticMinor
  simp only [Matrix.det_apply']
  apply Finset.measurable_sum
  intro p hp
  apply Measurable.const_mul
  apply Finset.measurable_prod
  intro i hi
  exact Complex.continuous_ofReal.measurable.comp (gen.staticJ_meas.comp ((measurable_pi_apply (p i)).max (measurable_pi_apply i)))

theorem staticDiagonal_product_integrable (n : ℕ) :
    Integrable (fun x : TupleSpace n => ∏ i, gen.staticJ (x i)) (productMeasure n ω) := by
  letI : MeasureSpace ℝ := { toMeasurableSpace := inferInstance, volume := ω }
  haveI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite ω)
  have h := Integrable.fintype_prod (ι := Fin n) (f := fun _ => gen.staticJ) (fun _ => gen.staticDiagonal_integrable)
  simpa only [volume_pi,productMeasure] using h

theorem staticDiagonal_product_integral (n : ℕ) :
    (∫ x : TupleSpace n, ∏ i, gen.staticJ (x i) ∂productMeasure n ω) =
      (∫ x, gen.staticJ x ∂ω)^n := by
  letI : MeasureSpace ℝ := { toMeasurableSpace := inferInstance, volume := ω }
  haveI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite ω)
  have h := integral_fintype_prod_eq_pow (Fin n) gen.staticJ
  simpa only [volume_pi,Fintype.card_fin,productMeasure] using h

theorem staticMinor_integrable (n : ℕ) :
    Integrable (gen.staticMinor : TupleSpace (n+1) → ℂ) (productMeasure (n+1) ω) :=
  (gen.staticDiagonal_product_integrable (n+1)).mono' (gen.staticMinor_meas (n+1)).aestronglyMeasurable
    (ae_of_all _ (gen.staticMinor_norm_bound n))

def staticCoeff (n : ℕ) : ℂ :=
  (∫ x : TupleSpace (n+1), gen.staticMinor x ∂productMeasure (n+1) ω) / ((n+1).factorial:ℂ)

def staticTraceMass : ℝ := ∫ x, gen.staticJ x ∂ω

theorem staticTraceMass_nonneg : 0 ≤ gen.staticTraceMass :=
  integral_nonneg gen.staticJ_nonneg

theorem staticCoeff_norm_bound (n : ℕ) :
    ‖gen.staticCoeff n‖ ≤ gen.staticTraceMass^(n+1)/((n+1).factorial:ℝ) := by
  rw [staticCoeff,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∫ x : TupleSpace (n+1), ‖gen.staticMinor x‖ ∂productMeasure (n+1) ω :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : TupleSpace (n+1), ∏ i, gen.staticJ (x i) ∂productMeasure (n+1) ω :=
      integral_mono (gen.staticMinor_integrable n).norm (gen.staticDiagonal_product_integrable (n+1))
        (gen.staticMinor_norm_bound n)
    _ = _ := gen.staticDiagonal_product_integral (n+1)

theorem static_series_norm_summable (ξ : ℂ) :
    Summable (fun n : ℕ => ‖(-ξ)^(n+1)*gen.staticCoeff n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (‖ξ‖*gen.staticTraceMass)))
  intro n
  rw [norm_mul,norm_pow,norm_neg,mul_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (gen.staticCoeff_norm_bound n) (pow_nonneg (norm_nonneg _) _)

def staticMinorDet (ξ : ℂ) : ℂ := 1+∑' n : ℕ, (-ξ)^(n+1)*gen.staticCoeff n

theorem staticMinorDet_zero : gen.staticMinorDet 0 = 1 := by
  simp [staticMinorDet,zero_pow (Nat.succ_ne_zero _)]

end M15.Normalized.Generator
