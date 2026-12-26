import M15_V607A_ExceptionalTail

noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

def halfBeta (k : ℝ) (n : ℕ) : ℂ := -2*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^4

theorem halfBeta_ne {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 < n) :
    halfBeta k n ≠ 0 := half_radius4_shift2_coefficient_ne hk hn

theorem joint_half_scaled_weight {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => (p.1:ℂ)^2*((((scaledGenerator k hk.le n).distance p.1:ℂ)^3 *
      (phase k n p.2)^3)*(P k n (1/2) (shifted p.2 p.1)*Jplus k n (shifted p.2 p.1))))
      (tailFilter B) (𝓝 (halfBeta k n*(2*(n:ℂ)*(k:ℂ)))) := by
  have h := (((half_radius4_shift2_limit hk hn hB).div ((joint_shift_over_real hB).pow 2) (by norm_num)).mul
    (joint_J_scaled hk hn hB)).div
    (((joint_H_normalized hk hn hB).div ((real_distance_over_H hk hn).comp (tailFilter_fst B)) one_ne_zero).pow 4)
    (by norm_num)
  simp only [one_pow,div_one,halfBeta] at h ⊢
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  let d := (scaledGenerator k hk.le n).distance p.1
  have hD : (d:ℂ) ≠ 0 := by exact_mod_cast
    (show d ≠ 0 from ne_of_gt ((hR.trans_le hp.1).trans_le
      ((scaledGenerator k hk.le n).distance_ge (by linarith : 0 ≤ p.1))))
  have hx0 : (p.1:ℂ) ≠ 0 := by exact_mod_cast (hR.trans_le hp.1).ne'
  have hz0 : z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [z,shifted_re] at hh
    linarith
  have hz := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1.1
  have hx := (hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)).1.1
  have hph : phase k n p.2 ≠ 0 := Complex.exp_ne_zero _
  change (z^2*H k n z^4*P k n (1/2) z/(z/(p.1:ℂ))^2*
    (Jplus k n z/((d:ℂ)*phase k n p.2)))/
    ((H k n z/(H k n p.1*phase k n p.2))/((d:ℂ)/H k n p.1))^4 = _
  have he : (H k n z/(H k n p.1*phase k n p.2))/((d:ℂ)/H k n p.1) =
      H k n z/((d:ℂ)*phase k n p.2) := by
    field_simp [hD,hx,hph] <;> ring
  rw [he]
  have he' : z^2*H k n z^4*P k n (1/2) z/(z/(p.1:ℂ))^2 =
      (p.1:ℂ)^2*H k n z^4*P k n (1/2) z := by
    field_simp [hz0,hx0] <;> ring
  rw [he']
  field_simp [hD,hz,hph] <;> ring

end M15.Normalized.ComplexGeometry
