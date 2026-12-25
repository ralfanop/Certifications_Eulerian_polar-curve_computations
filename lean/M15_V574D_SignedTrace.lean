import M15_V574D_SignedOperator
import M15_V574D_Pencil

noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General
open M15.Fredholm
variable (base : Profile)
local notation "H" => Ltwo base.measure
local notation "Op" => H →L[ℂ] H
local notation "J" => lpConjugation base

def lpConjugateOp (B : Op) : Op where
  toFun f := J (B (J f))
  map_add' f g := by simp only [map_add]
  map_smul' c f := by
    simp only [RingHom.id_apply,lpConjugation_smul,map_smul,starRingEnd_apply,star_star]
  cont := (J).continuous.comp (B.continuous.comp (J).continuous)

theorem lpConjugateOp_apply (B : Op) (f : H) : lpConjugateOp base B f = J (B (J f)) := rfl

theorem lpConjugateOp_involutive (B : Op) : lpConjugateOp base (lpConjugateOp base B) = B := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [lpConjugateOp_apply,lpConjugation_involutive]

theorem lpConjugateOp_mul (B C : Op) :
    lpConjugateOp base (B*C) = lpConjugateOp base B * lpConjugateOp base C := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [lpConjugateOp_apply,mul_apply,lpConjugation_involutive]

theorem lpConjugateOp_add (B C : Op) :
    lpConjugateOp base (B+C) = lpConjugateOp base B + lpConjugateOp base C := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [lpConjugateOp_apply,add_apply,map_add]

theorem lpConjugateOp_smul (c : ℂ) (B : Op) :
    lpConjugateOp base (c • B) = conj c • lpConjugateOp base B := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [lpConjugateOp_apply,smul_apply,lpConjugation_smul]

theorem lpConjugateOp_one : lpConjugateOp base (1:Op) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [lpConjugateOp_apply,one_apply,lpConjugation_involutive]

theorem lpConjugateOp_power (B : Op) (n : ℕ) :
    lpConjugateOp base (B^n) = (lpConjugateOp base B)^n := by
  induction n with
  | zero => simp only [pow_zero,lpConjugateOp_one]
  | succ n ih => rw [pow_succ,lpConjugateOp_mul,ih,pow_succ]

theorem lpConjugateOp_presentation (B : Op) (u v : ℕ → H)
    (hs : ∀ f, HasSum (fun j => ⟪v j,f⟫_ℂ • u j) (B f)) (f : H) :
    HasSum (fun j => ⟪J (v j),f⟫_ℂ • J (u j)) (lpConjugateOp base B f) := by
  have he := (hs (J f)).mapL J
  have h_inner (j : ℕ) : conj ⟪v j,J f⟫_ℂ = ⟪J (v j),f⟫_ℂ := by
    rw [← lpConjugation_inner,lpConjugation_involutive]
  simpa only [lpConjugateOp_apply,lpConjugation_smul,h_inner] using he

theorem lpConjugateOp_trace {ι : Type*} (e : HilbertBasis ι ℂ H) (B : Op) (hB : Nuclear B) :
    tr e (lpConjugateOp base B) = conj (tr e B) := by
  obtain ⟨u,v,hu,hv,hs⟩ := hB
  have hu' : Summable (fun j => ‖J (u j)‖^2) := by simpa only [lpConjugation_norm] using hu
  have hv' : Summable (fun j => ‖J (v j)‖^2) := by simpa only [lpConjugation_norm] using hv
  rw [show tr e (lpConjugateOp base B) = ∑' j, ⟪J (v j),J (u j)⟫_ℂ from
    (trace_formula e hu' hv' (lpConjugateOp_presentation base B u v hs)).tsum_eq,
    show tr e B = ∑' j, ⟪v j,u j⟫_ℂ from (trace_formula e hu hv hs).tsum_eq,
    Complex.conj_tsum]
  simp_rw [lpConjugation_inner]

theorem lpConjugateOp_absoluteDet {ι : Type*} (e : HilbertBasis ι ℂ H) (B : Op) (hB : Nuclear B) :
    absoluteDet e (lpConjugateOp base B) = conj (absoluteDet e B) := by
  unfold absoluteDet absoluteLog
  rw [← Complex.exp_conj,Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro n
  unfold absoluteLogTerm
  rw [← lpConjugateOp_power,lpConjugateOp_trace base e _ (hB.power n)]
  simp only [map_div₀,map_neg,map_natCast]

theorem signedPhysicalOperator_neg_eq (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) :
    signedPhysicalOperator base (-q) (neg_ne_zero.mpr hq) σ z =
      lpConjugateOp base (signedPhysicalOperator base q hq σ (conj z)) := by
  apply ContinuousLinearMap.ext
  intro f
  have h := signedPhysicalOperator_conj base q hq σ z (J f)
  rw [lpConjugation_involutive] at h
  exact h

theorem signedPhysical_trace_log_neg {ι : Type*} (e : HilbertBasis ι ℂ H)
    (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z t : ℂ) :
    absoluteDet e (-(t • signedPhysicalOperator base (-q) (neg_ne_zero.mpr hq) σ z)) =
      conj (absoluteDet e (-((conj t) • signedPhysicalOperator base q hq σ (conj z)))) := by
  rw [signedPhysicalOperator_neg_eq]
  have he : -(t • lpConjugateOp base (signedPhysicalOperator base q hq σ (conj z))) =
      lpConjugateOp base (-((conj t) • signedPhysicalOperator base q hq σ (conj z))) := by
    rw [← neg_smul,← neg_smul,lpConjugateOp_smul]
    simp
  rw [he,lpConjugateOp_absoluteDet base e _]
  rw [← neg_smul]
  exact nuc_smul _ (signedPhysicalOperator_nuclear base q hq σ (conj z)) _

theorem lpConjugateOp_unit_iff (B : Op) : IsUnit (lpConjugateOp base B) ↔ IsUnit B := by
  have aux (A : Op) (h : IsUnit A) : IsUnit (lpConjugateOp base A) := by
    obtain ⟨C,h1,h2⟩ := isUnit_iff_exists.mp h
    refine isUnit_iff_exists.mpr ⟨lpConjugateOp base C,?_,?_⟩
    · rw [← lpConjugateOp_mul,h1,lpConjugateOp_one]
    · rw [← lpConjugateOp_mul,h2,lpConjugateOp_one]
  exact ⟨fun h => by simpa only [lpConjugateOp_involutive] using aux _ h,aux B⟩

theorem signedPhysicalPencil_unit_iff_det (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) :
    IsUnit (1+signedPhysicalOperator base q hq σ z) ↔ signedDet base q hq σ z ≠ 0 := by
  by_cases hp : 0 < q
  · rw [signedPhysicalOperator_pos base q hp,signedDet,dif_pos hp]
    exact generalPhysicalPencil_unit_iff_det base q hp σ z
  · have hn := neg_frequency_pos q hq hp
    have h : signedPhysicalOperator base q hq σ z =
        lpConjugateOp base (signedPhysicalOperator base (-q) hn.ne' σ (conj z)) := by
      simpa only [neg_neg] using signedPhysicalOperator_neg_eq base (-q) hn.ne' σ z
    rw [h,← lpConjugateOp_one base,← lpConjugateOp_add,lpConjugateOp_unit_iff,
      signedPhysicalOperator_pos base (-q) hn,signedDet,dif_neg hp,map_ne_zero]
    exact generalPhysicalPencil_unit_iff_det base (-q) hn σ (conj z)

theorem signedPhysicalPencil_unit_iff_wronskian (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) (x : ℝ) :
    IsUnit (1+signedPhysicalOperator base q hq σ z) ↔ signedWronskian base q hq σ z x ≠ 0 := by
  rw [signedPhysicalPencil_unit_iff_det,signedWronskian_identity]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  simp [mul_ne_zero,Complex.I_ne_zero,hn]

theorem signedPhysicalPencil_real_unit (q : ℝ) (hq : q ≠ 0) (σ d : ℝ) :
    IsUnit (1+signedPhysicalOperator base q hq σ (d:ℂ)) :=
  (signedPhysicalPencil_unit_iff_det base q hq σ d).mpr (signedDet_real_nonzero base q hq σ d)

end M15.Jost522.Fredholm.Parametric.General
