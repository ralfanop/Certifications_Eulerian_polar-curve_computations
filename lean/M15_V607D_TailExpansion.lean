import M15_V607D_RationalTail
import M15_V590Q_OperatorTaylor

noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Complex
namespace M15.Normalized.ComplexGeometry
open StripFlat

/-- The complete algebraic germ of the concrete potential, with an error
smaller than every inverse power of the complex generator. -/
theorem stripFlat_radius4_P {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B) (c : ℂ) :
    StripFlat B (fun p => H k n (shifted p.2 p.1)^4 * P k n c (shifted p.2 p.1) -
      potentialGerm k n c (shifted p.2 p.1)⁻¹) := by
  let z := fun p : ℝ × ℝ => shifted p.2 p.1
  let a := (n:ℂ)*(k:ℂ)
  let f := fun p => (F k n (z p))⁻¹
  let h := fun p => H k n (z p)/F k n (z p)^2
  let l := fun p => L k n (z p)
  let l₀ := fun p => ellGerm k n (z p)⁻¹
  let d := fun p => L1 k n (z p)
  let d₀ := fun p => ((n:ℂ)-1)*(z p)⁻¹^2
  let s := fun p => l p^2+f p^4
  let s₀ := fun p => l₀ p^2
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
  have hf : StripFlat B f := stripFlat_F_inv hk hn hB
  have hh : StripFlat B (fun p => h p-1/2) := stripFlat_HF hk hn hB
  have hl : StripFlat B (fun p => l p-l₀ p) := stripFlat_L hk n hB
  have hd : StripFlat B (fun p => d p-d₀ p) := stripFlat_L1 hk n hB
  have hht : Tendsto h (tailFilter B) (𝓝 (1/2)) := joint_H_over_F2 hk hn B
  have hlt : Tendsto l (tailFilter B) (𝓝 a) := joint_L_limit hk n B
  have hl₀t : Tendsto l₀ (tailFilter B) (𝓝 a) := germ_L_limit k n B
  have hdt : Tendsto d (tailFilter B) (𝓝 0) := joint_L1_limit hk n B
  have hd₀t : Tendsto d₀ (tailFilter B) (𝓝 0) := by
    simpa [d₀,z] using ((joint_inv_shift B).pow 2).const_mul ((n:ℂ)-1)
  have hs : StripFlat B (fun p => s p-s₀ p) := by
    apply ((hl.power_difference hlt hl₀t 2).add (hf.pow_succ 3)).congr
    filter_upwards [] with p
    dsimp [s,s₀]
    ring
  have hst : Tendsto s (tailFilter B) (𝓝 (a^2)) := by
    simpa [s] using (hlt.pow 2).add (hf.tendsto.pow 4)
  have hs₀t : Tendsto s₀ (tailFilter B) (𝓝 (a^2)) := hl₀t.pow 2
  have hi := hs.inverse_difference hst hs₀t (pow_ne_zero _ ha) (pow_ne_zero _ ha)
  have hiT := hst.inv₀ (pow_ne_zero _ ha)
  have hi₀T := hs₀t.inv₀ (pow_ne_zero _ ha)
  have h₂ := hh.power_difference hht (tendsto_const_nhds (x:=(1/2:ℂ))) 2
  have h₃ := hh.power_difference hht (tendsto_const_nhds (x:=(1/2:ℂ))) 3
  have hl₂ := (hl.power_difference hlt hl₀t 2).const_mul 2 |>.add hd
  have hL : StripFlat B (fun p => (2*l p^2+d p)-(2*l₀ p^2+d₀ p)) := by
    apply hl₂.congr
    filter_upwards [] with p
    ring
  have ht : Tendsto (fun p => 2*l p^2+d p) (tailFilter B) (𝓝 (2*a^2+0)) :=
    ((hlt.pow 2).const_mul 2).add hdt
  have h₁ := product_difference h₃ hL tendsto_const_nhds ht
  have h₁' := product_difference h₁ (hi.power_difference hiT hi₀T 2)
    ((tendsto_const_nhds (x:=(1/2:ℂ)^3)).mul (((hl₀t.pow 2).const_mul 2).add hd₀t))
    (hiT.pow 2)
  have h₂' := product_difference h₂ hi tendsto_const_nhds hiT
  apply ((h₁'.const_mul (1-4*c)).add (h₂'.const_mul (2*c))).congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R,hl₀t.eventually_ne ha] with p hp hlne
  have hz' : p.1 ≤ ‖z p‖ := by
    simpa [z,shifted_re] using (le_abs_self (z p).re).trans (Complex.abs_re_le_norm (z p))
  have hz : z p ≠ 0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le hz')
  have hr := hreg (z p) (by simpa [z,shifted_re] using hp.1)
    (by simpa [z,shifted_im] using hp.2)
  have hfne : F k n (z p) ≠ 0 := norm_pos_iff.mp
    ((hR.trans_le hp.1).trans_le (hz'.trans hr.2.2.1))
  have hsin : Complex.sinh ((k:ℂ)*z p) ≠ 0 := norm_pos_iff.mp
    (zero_lt_one.trans_le hr.2.2.2.2.1)
  have hS : S k n (z p) = F k n (z p)^4*s p := by
    rw [S,H1_eq_log hk.ne' n hz hsin]
    dsimp [s,f,l]
    field_simp [hfne]
    <;> ring
  have hsne : s p ≠ 0 := by intro he; rw [he,mul_zero] at hS; exact hr.1.2 hS
  have hHne : H k n (z p) ≠ 0 := hr.1.1
  have hv : h p^3*(2*l p^2+d p)*(s p)⁻¹^2 = H k n (z p)^4*V k n (z p) := by
    rw [V,H2_eq_log hk.ne' n hz hsin,hS]
    change (H k n (z p)/F k n (z p)^2)^3*(2*l p^2+d p)*(s p)⁻¹^2 =
      H k n (z p)^4*(F k n (z p)^2*(2*l p^2+d p)/(H k n (z p)*(F k n (z p)^4*s p)^2))
    generalize H k n (z p) = Hx at *
    generalize F k n (z p) = Fx at *
    generalize s p = Sx at *
    rw [inv_pow]
    field_simp [hfne,hHne,hsne]
    <;> ring
  have hK : h p^2*(s p)⁻¹ = H k n (z p)^4*K k n (z p) := by
    rw [K,hS]
    change (H k n (z p)/F k n (z p)^2)^2*(s p)⁻¹ =
      H k n (z p)^4*(1/(H k n (z p)^2*(F k n (z p)^4*s p)))
    generalize H k n (z p) = Hx at *
    generalize F k n (z p) = Fx at *
    generalize s p = Sx at *
    field_simp [hfne,hHne,hsne]
    <;> ring
  have hg : (1-4*c)*((1/2:ℂ)^3*(2*l₀ p^2+d₀ p)*(s₀ p)⁻¹^2)+
      2*c*((1/2:ℂ)^2*(s₀ p)⁻¹) = potentialGerm k n c (z p)⁻¹ := by
    rw [potentialGerm,mul_assoc (1-4*c)]
    change (1-4*c)*((1/2:ℂ)^3*(2*l₀ p^2+d₀ p)*(l₀ p^2)⁻¹^2)+
      2*c*((1/2:ℂ)^2*(l₀ p^2)⁻¹) =
      (1-2*c)/(4*l₀ p^2)+(1-4*c)*d₀ p/(8*l₀ p^4)
    generalize l₀ p = Lx at *
    generalize d₀ p = Dx
    rw [inv_pow]
    field_simp [hlne]
    <;> ring
  change (1-4*c)*(h p^3*(2*l p^2+d p)*(s p)⁻¹^2-
    (1/2)^3*(2*l₀ p^2+d₀ p)*(s₀ p)⁻¹^2)+
    2*c*(h p^2*(s p)⁻¹-(1/2)^2*(s₀ p)⁻¹) =
      H k n (z p)^4*P k n c (z p)-potentialGerm k n c (z p)⁻¹
  rw [hv,hK,← hg,P,W]
  ring

theorem stripFlat_H_inv {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) :
    StripFlat B (fun p => (H k n (shifted p.2 p.1))⁻¹) := by
  apply (((stripFlat_F_inv hk hn hB).pow_succ 1).mul_limit
    ((joint_H_over_F2 hk hn B).inv₀ (by norm_num))).congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hz' : p.1 ≤ ‖z‖ := by
    simpa [z,shifted_re] using (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  have hr := hreg z (by simpa [z,shifted_re] using hp.1)
    (by simpa [z,shifted_im] using hp.2)
  have hfne : F k n z ≠ 0 := norm_pos_iff.mp ((hR.trans_le hp.1).trans_le (hz'.trans hr.2.2.1))
  change (F k n z)⁻¹ ^ (1+1)*(H k n z/F k n z^2)⁻¹ = (H k n z)⁻¹
  field_simp [hfne,hr.1.1]

end M15.Normalized.ComplexGeometry
