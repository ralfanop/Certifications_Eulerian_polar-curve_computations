import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! General spectral threshold of a positive operator, and sharp
quadratic-form and resolvent consequences.  This supplies the spectral
step in M15 Proposition 11.12, not a claim about a self-consistent
gravitational source. -/

noncomputable section
set_option maxHeartbeats 1000000
open ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.StaticSpectral

section Algebra
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Real nonzero coupling: equivalence of the pencil and the ordinary resolvent. -/
theorem pencil_unit_iff (K : A) (t : ℝ) (ht : t ≠ 0) :
    IsUnit (1 - t • K) ↔ t⁻¹ ∉ spectrum ℝ K := by
  rw [spectrum.not_mem_iff]
  have hti : t⁻¹ ≠ 0 := inv_ne_zero ht
  have hu : IsUnit (algebraMap ℝ A t) :=
    (isUnit_iff_ne_zero.mpr ht).map (algebraMap ℝ A)
  have hui : IsUnit (algebraMap ℝ A t⁻¹) :=
    (isUnit_iff_ne_zero.mpr hti).map (algebraMap ℝ A)
  constructor
  · intro h
    have he : algebraMap ℝ A t⁻¹ * (1 - t • K) = algebraMap ℝ A t⁻¹ - K := by
      rw [mul_sub, mul_one, Algebra.smul_def, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ ht, map_one, one_mul]
    rw [← he]
    exact hui.mul h
  · intro h
    have he : algebraMap ℝ A t * (algebraMap ℝ A t⁻¹ - K) = 1 - t • K := by
      rw [mul_sub, ← map_mul, mul_inv_cancel₀ ht, map_one, ← Algebra.smul_def]
    rw [← he]
    exact hu.mul h
end Algebra

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

def critical (K : Op) : ℝ := ‖K‖⁻¹
def pencil (K : Op) (t : ℝ) : Op := 1 - (t : ℂ) • K

omit [CompleteSpace H] in
theorem pencil_real_smul (K : Op) (t : ℝ) :
    pencil K t = 1 - t • K := by
  unfold pencil
  rw [← algebraMap_smul ℂ t K]
  rfl

omit [CompleteSpace H] in
theorem critical_pos (K : Op) (hK : K ≠ 0) : 0 < critical K :=
  inv_pos.mpr (norm_pos_iff.mpr hK)

omit [CompleteSpace H] in
theorem critical_mul_norm (K : Op) (hK : K ≠ 0) :
    critical K * ‖K‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hK)

theorem critical_spectrum (K : Op) (hK : K ≠ 0) (hpos : K.IsPositive) :
    ‖K‖ ∈ spectrum ℝ K := by
  letI : Nontrivial Op := nontrivial_of_ne K 0 hK
  exact CStarAlgebra.norm_mem_spectrum_of_nonneg ((nonneg_iff_isPositive K).2 hpos)

theorem pencil_critical_not_unit (K : Op) (hK : K ≠ 0) (hpos : K.IsPositive) :
    ¬ IsUnit (pencil K (critical K)) := by
  rw [pencil_real_smul, pencil_unit_iff K _ (critical_pos K hK).ne']
  simpa [critical] using critical_spectrum K hK hpos

theorem pencil_complex_unit_below (K : Op) (z : ℂ) (h : ‖z‖ * ‖K‖ < 1) :
    IsUnit (1 - z • K) := by
  apply isUnit_one_sub_of_norm_lt_one
  simpa only [norm_smul] using h

theorem pencil_unit_below (K : Op) (hK : K ≠ 0) (t : ℝ)
    (ht : 0 ≤ t) (hlt : t < critical K) : IsUnit (pencil K t) := by
  apply pencil_complex_unit_below
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  exact (lt_div_iff₀ (norm_pos_iff.mpr hK)).1 (by simpa [critical, one_div] using hlt)

theorem real_spectrum_nonnegative (K : Op) (hpos : K.IsPositive) (x : ℝ)
    (hx : x ∈ spectrum ℝ K) : 0 ≤ x :=
  (SpectrumRestricts.nnreal_iff.mp hpos.spectrumRestricts) x hx

theorem pencil_unit_nonpositive (K : Op) (hpos : K.IsPositive) (t : ℝ)
    (ht : t ≤ 0) : IsUnit (pencil K t) := by
  rcases lt_or_eq_of_le ht with ht' | rfl
  · rw [pencil_real_smul, pencil_unit_iff K t ht'.ne]
    intro h
    exact (not_le_of_gt (inv_lt_zero.mpr ht')) (real_spectrum_nonnegative K hpos _ h)
  · simp [pencil]

theorem pencil_unit_lt_critical (K : Op) (hK : K ≠ 0) (hpos : K.IsPositive)
    (t : ℝ) (ht : t < critical K) : IsUnit (pencil K t) := by
  rcases le_total t 0 with hn | hp
  · exact pencil_unit_nonpositive K hpos t hn
  · exact pencil_unit_below K hK t hp ht

theorem pencil_first_singular (K : Op) (hK : K ≠ 0) (hpos : K.IsPositive) :
    IsLeast {t : ℝ | ¬ IsUnit (pencil K t)} (critical K) := by
  refine ⟨pencil_critical_not_unit K hK hpos, ?_⟩
  intro t ht
  by_contra h
  exact ht (pencil_unit_lt_critical K hK hpos t (lt_of_not_ge h))

/-- Apply to the *already proved* determinant/unit equivalence, not to
an assumed equation about the first zero. -/
theorem determinant_first_zero (K : Op) (hK : K ≠ 0) (hpos : K.IsPositive)
    (S : ℂ → ℂ) (hdet : ∀ z, IsUnit (1 - z • K) ↔ S z ≠ 0) :
    IsLeast {t : ℝ | S (t : ℂ) = 0} (critical K) := by
  have h := pencil_first_singular K hK hpos
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact h.1 ((hdet _).2 hn)
  · intro t ht
    apply h.2
    intro hu
    exact (hdet _).1 hu ht

omit [CompleteSpace H] in
theorem form_upper (K : Op) (x : H) :
    K.reApplyInnerSelf x ≤ ‖K‖ * ‖x‖ ^ 2 := by
  rw [reApplyInnerSelf_apply]
  change (⟪K x, x⟫_ℂ).re ≤ _
  calc
    _ ≤ ‖⟪K x, x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖K x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖K‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (K.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace H] in
theorem form_pencil (K : Op) (t : ℝ) (x : H) :
    (pencil K t).reApplyInnerSelf x =
      ‖x‖ ^ 2 - t * K.reApplyInnerSelf x := by
  simp only [pencil, reApplyInnerSelf_apply, sub_apply, one_apply, smul_apply,
    inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  change (⟪x, x⟫_ℂ - (t : ℂ) * ⟪K x, x⟫_ℂ).re = _
  rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  change RCLike.re ⟪x, x⟫_ℂ - t * RCLike.re ⟪K x, x⟫_ℂ = _
  rw [inner_self_eq_norm_sq]

omit [CompleteSpace H] in
theorem form_pencil_lower_of_nonnegative (K : Op) (t : ℝ) (ht : 0 ≤ t) (x : H) :
    (1 - t * ‖K‖) * ‖x‖ ^ 2 ≤ (pencil K t).reApplyInnerSelf x := by
  rw [form_pencil]
  have h := mul_le_mul_of_nonneg_left (form_upper K x) ht
  linarith only [h, show (1 - t * ‖K‖) * ‖x‖ ^ 2 =
    ‖x‖ ^ 2 - t * (‖K‖ * ‖x‖ ^ 2) by ring]

theorem form_pencil_lower_of_nonpositive (K : Op) (hpos : K.IsPositive) (t : ℝ)
    (ht : t ≤ 0) (x : H) :
    ‖x‖ ^ 2 ≤ (pencil K t).reApplyInnerSelf x := by
  rw [form_pencil]
  have h := mul_nonpos_of_nonpos_of_nonneg ht (hpos.2 x)
  linarith

theorem pencil_selfAdjoint (K : Op) (hpos : K.IsPositive) (t : ℝ) :
    IsSelfAdjoint (pencil K t) := by
  have h : IsSelfAdjoint (t : ℂ) := by
    unfold IsSelfAdjoint
    exact Complex.conj_ofReal t
  exact (IsSelfAdjoint.one Op).sub (h.smul hpos.1)

theorem pencil_positive_below_critical (K : Op) (hK : K ≠ 0) (hpos : K.IsPositive)
    (t : ℝ) (ht : t ≤ critical K) : (pencil K t).IsPositive := by
  refine ⟨pencil_selfAdjoint K hpos t, ?_⟩
  intro x
  rcases le_total t 0 with hn | hp
  · exact (sq_nonneg ‖x‖).trans (form_pencil_lower_of_nonpositive K hpos t hn x)
  · have hm : t * ‖K‖ ≤ 1 :=
      (le_div_iff₀ (norm_pos_iff.mpr hK)).1 (by simpa [critical, one_div] using ht)
    exact (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)).trans
      (form_pencil_lower_of_nonnegative K t hp x)

theorem smul_positive (K : Op) (hpos : K.IsPositive) (t : ℝ) (ht : 0 ≤ t) :
    ((t : ℂ) • K).IsPositive := by
  have hs : IsSelfAdjoint (t : ℂ) := by
    unfold IsSelfAdjoint
    exact Complex.conj_ofReal t
  refine ⟨hs.smul hpos.1, ?_⟩
  intro x
  simp only [reApplyInnerSelf_apply, smul_apply, inner_smul_left, Complex.conj_ofReal]
  change 0 ≤ ((t : ℂ) * ⟪K x, x⟫_ℂ).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg ht (hpos.2 x)

theorem pencil_positive_iff (K : Op) (hK : K ≠ 0) (hpos : K.IsPositive) (t : ℝ) :
    (pencil K t).IsPositive ↔ t ≤ critical K := by
  refine ⟨?_, pencil_positive_below_critical K hK hpos t⟩
  intro hp
  by_contra h
  have ht : 0 < t := (critical_pos K hK).trans (lt_of_not_ge h)
  have hle : ((t : ℂ) • K) ≤ (1 : Op) := (le_def _ _).2 hp
  have hnorm : ‖(t : ℂ) • K‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg ((t : ℂ) • K)
      ((nonneg_iff_isPositive _).2 (smul_positive K hpos t ht.le))).2 hle
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hnorm
  apply h
  simpa [critical, one_div] using (le_div_iff₀ (norm_pos_iff.mpr hK)).2 hnorm

theorem pencil_supercritical_negative_form (K : Op) (hK : K ≠ 0)
    (hpos : K.IsPositive) (t : ℝ) (ht : critical K < t) :
    ∃ x : H, (pencil K t).reApplyInnerSelf x < 0 := by
  by_contra h
  push_neg at h
  exact (not_le_of_gt ht) ((pencil_positive_iff K hK hpos t).1
    ⟨pencil_selfAdjoint K hpos t, h⟩)

omit [CompleteSpace H] in
theorem pencil_kernel_iff (K : Op) (t : ℝ) (ht : t ≠ 0) (x : H) :
    pencil K t x = 0 ↔ K x = ((t⁻¹ : ℝ) : ℂ) • x := by
  simp only [pencil, sub_apply, one_apply, smul_apply, sub_eq_zero]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  constructor
  · intro h
    calc
      K x = ((t⁻¹ : ℝ) : ℂ) • ((t : ℂ) • K x) := by
        rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ htc, one_smul]
      _ = ((t⁻¹ : ℝ) : ℂ) • x := congrArg (fun y : H => ((t⁻¹ : ℝ) : ℂ) • y) h.symm
  · intro h
    rw [h, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ htc, one_smul]

omit [CompleteSpace H] in
theorem pencil_critical_kernel_iff (K : Op) (hK : K ≠ 0) (x : H) :
    pencil K (critical K) x = 0 ↔ K x = (‖K‖ : ℂ) • x := by
  rw [pencil_kernel_iff K _ (critical_pos K hK).ne', critical, inv_inv]

end Hilbert
end M15.StaticSpectral
