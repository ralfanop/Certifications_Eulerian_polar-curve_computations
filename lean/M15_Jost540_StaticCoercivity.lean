import M15_Jost540_StaticSpectral

/-! General norm coercivity and quantitative inverse estimates for the
positive Birman--Schwinger pencil. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.StaticSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

omit [CompleteSpace H] in
theorem form_le_apply_norm (A : Op) (x : H) :
    A.reApplyInnerSelf x ≤ ‖A x‖*‖x‖ := by
  rw [reApplyInnerSelf_apply]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

omit [CompleteSpace H] in
theorem coercive_apply_norm (A : Op) (c : ℝ)
    (h : ∀ x : H, c*‖x‖^2 ≤ A.reApplyInnerSelf x) (x : H) :
    c*‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hp := norm_pos_iff.mpr hx
    apply (mul_le_mul_right hp).1
    rw [mul_assoc, ← pow_two]
    exact (h x).trans (form_le_apply_norm A x)

omit [CompleteSpace H] in
theorem coercive_inverse_norm (A : Op) (hA : IsUnit A) (c : ℝ) (hc : 0 < c)
    (h : ∀ x : H, c*‖x‖^2 ≤ A.reApplyInnerSelf x) :
    ‖Ring.inverse A‖ ≤ c⁻¹ := by
  apply opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro x
  have he := coercive_apply_norm A c h (Ring.inverse A x)
  rw [← mul_apply,Ring.mul_inverse_cancel _ hA,one_apply] at he
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using he)

omit [CompleteSpace H] in
theorem pencil_apply_lower (K : Op) (t : ℝ) (ht : 0 ≤ t) (x : H) :
    (1-t*‖K‖)*‖x‖ ≤ ‖pencil K t x‖ :=
  coercive_apply_norm _ _ (form_pencil_lower_of_nonnegative K t ht) x

theorem pencil_inverse_norm_below (K : Op) (hk : K ≠ 0) (hp : K.IsPositive)
    (t : ℝ) (ht : 0 ≤ t) (hlt : t < critical K) :
    ‖Ring.inverse (pencil K t)‖ ≤ (1-t*‖K‖)⁻¹ := by
  have h : t*‖K‖ < 1 := (lt_div_iff₀ (norm_pos_iff.mpr hk)).1
    (by simpa [critical,one_div] using hlt)
  exact coercive_inverse_norm _ (pencil_unit_lt_critical K hk hp t hlt) _
    (sub_pos.mpr h) (form_pencil_lower_of_nonnegative K t ht)

theorem pencil_inverse_norm_negative (K : Op) (hk : K ≠ 0) (hp : K.IsPositive)
    (t : ℝ) (ht : t ≤ 0) :
    ‖Ring.inverse (pencil K t)‖ ≤ 1 := by
  have hu := pencil_unit_lt_critical K hk hp t (ht.trans_lt (critical_pos K hk))
  simpa only [inv_one] using coercive_inverse_norm _ hu 1 one_pos
    (fun x => by simpa only [one_mul] using form_pencil_lower_of_nonpositive K hp t ht x)

end M15.StaticSpectral
