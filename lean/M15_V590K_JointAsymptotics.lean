import M15_V590J_RayJostAudit

/-! Uniform rather than pointwise control of the asymptotic direction.
The second component of the filter ranges over an entire bounded interval. -/
noncomputable section
set_option maxHeartbeats 900000
open Filter Set Topology Complex
namespace M15.Normalized.ComplexGeometry

def tailFilter (B : ℝ) : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 {y | |y| ≤ B}

theorem tail_eventually (B : ℝ) (R : ℝ) :
    ∀ᶠ p in tailFilter B, R ≤ p.1 ∧ |p.2| ≤ B :=
  (eventually_ge_atTop R).prod_mk (eventually_principal.mpr fun _ h => h)

theorem tail_eventually_uniform {B : ℝ} {p : ℝ × ℝ → Prop}
    (h : ∀ᶠ z in tailFilter B, p z) :
    ∃ R : ℝ, ∀ x ≥ R, ∀ y : ℝ, |y| ≤ B → p (x,y) := by
  obtain ⟨pa,ha,pb,hb,hp⟩ := eventually_prod_iff.mp h
  obtain ⟨R,hR⟩ := eventually_atTop.mp ha
  exact ⟨R,fun x hx y hy => hp (hR x hx) (eventually_principal.mp hb y hy)⟩

theorem joint_inv_shift (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => (shifted p.2 p.1)⁻¹) (tailFilter B) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B})))
  filter_upwards [tail_eventually B 1] with p hp
  rw [norm_inv]
  have h : p.1 ≤ ‖shifted p.2 p.1‖ := by
    simpa only [shifted_re] using (le_abs_self (shifted p.2 p.1).re).trans (Complex.abs_re_le_norm _)
  exact (inv_le_inv₀ (by linarith : 0 < ‖shifted p.2 p.1‖) (by linarith : 0 < p.1)).mpr h

theorem joint_exp_neg {k : ℝ} (hk : 0 < k) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => Complex.exp (-(k:ℂ)*shifted p.2 p.1)) (tailFilter B) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_const_mul_atTop_of_pos hk).mpr tendsto_id))
  have h := hh.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B}))
  apply h.congr'
  filter_upwards [] with p
  change Real.exp (-(k*p.1)) = ‖Complex.exp (-(k:ℂ)*shifted p.2 p.1)‖
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,shifted_re,shifted_im]

theorem joint_shift_over_real {B : ℝ} (_hB : 0 ≤ B) :
    Tendsto (fun p : ℝ × ℝ => shifted p.2 p.1/(p.1:ℂ)) (tailFilter B) (𝓝 1) := by
  have hh : Tendsto (fun x : ℝ => B*x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul B
  have ht : Tendsto (fun p : ℝ × ℝ => (p.2:ℂ)*I/(p.1:ℂ)) (tailFilter B) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hh.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B})))
    filter_upwards [tail_eventually B 1] with p hp
    rw [norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ p.1),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hp.2 (inv_nonneg.mpr (by linarith))
  have h := tendsto_const_nhds (x:=(1:ℂ)) |>.add ht
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [tail_eventually B 1] with p hp
  have hp0 : (p.1:ℂ) ≠ 0 := by exact_mod_cast (show p.1 ≠ 0 by linarith)
  unfold shifted
  field_simp [hp0]

def shiftExp (k : ℝ) (y : ℝ) : ℂ := Complex.exp ((k:ℂ)*(y:ℂ)*I)

theorem shiftExp_norm (k y : ℝ) : ‖shiftExp k y‖ = 1 := by
  rw [shiftExp,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem shiftExp_ne (k y : ℝ) : shiftExp k y ≠ 0 := Complex.exp_ne_zero _

theorem joint_sinh_normalized {k : ℝ} (hk : 0 < k) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => Complex.sinh ((k:ℂ)*shifted p.2 p.1) /
       (Complex.sinh ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2)) (tailFilter B) (𝓝 1) := by
  have h1 := joint_exp_neg (show 0 < 2*k by positivity) B
  push_cast at h1
  have h2 := (tendsto_exp_shift_neg (show 0 < 2*k by positivity) (0:ℝ)).comp
    (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B}))
  simp only [Function.comp_def,shifted,Complex.ofReal_zero,zero_mul,add_zero] at h2
  push_cast at h2
  have h := ((tendsto_const_nhds (x:=(1:ℂ))).sub h1).div
      ((tendsto_const_nhds (x:=(1:ℂ))).sub h2) (by norm_num)
  simp only [sub_zero,div_one] at h
  apply h.congr'
  filter_upwards [] with p
  have he (z : ℂ) : Complex.sinh ((k:ℂ)*z) =
      Complex.exp ((k:ℂ)*z)*(1-Complex.exp (-(2*(k:ℂ))*z))/2 := by
    unfold Complex.sinh
    have hprod : Complex.exp ((k:ℂ)*z) * Complex.exp (-(2*(k:ℂ))*z) =
        Complex.exp (-((k:ℂ)*z)) := by rw [← Complex.exp_add]; ring_nf
    rw [mul_sub,mul_one,hprod]
  have hex : Complex.exp ((k:ℂ)*shifted p.2 p.1)=
      Complex.exp ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2 := by
    unfold shiftExp
    rw [← Complex.exp_add]
    congr 1
    unfold shifted
    ring
  rw [he,he,hex]
  have hh : Complex.exp ((k:ℂ)*(p.1:ℂ)) * shiftExp k p.2 ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (shiftExp_ne _ _)
  -- cancellation of the nonzero pure phase and exponential
  rw [show Complex.exp ((k:ℂ)*(p.1:ℂ))*(1-Complex.exp (-(2*(k:ℂ))*(p.1:ℂ)))/2*shiftExp k p.2 =
    (Complex.exp ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2)*(1-Complex.exp (-(2*(k:ℂ))*(p.1:ℂ)))/2 by ring,
    div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0),mul_div_mul_left _ _ hh]
  rfl

theorem joint_cosh_ratio {k : ℝ} (hk : 0 < k) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => Complex.cosh ((k:ℂ)*shifted p.2 p.1)/Complex.sinh ((k:ℂ)*shifted p.2 p.1)) (tailFilter B) (𝓝 1) := by
  have he := joint_exp_neg (show 0 < 2*k by positivity) B
  push_cast at he
  have ht := ((tendsto_const_nhds (x:=(1:ℂ))).add he).div
    ((tendsto_const_nhds (x:=(1:ℂ))).sub he) (by norm_num)
  simp only [add_zero,sub_zero,div_one] at ht
  apply ht.congr'
  filter_upwards [] with p
  let z := shifted p.2 p.1
  change (1+Complex.exp (-(2*(k:ℂ))*z))/(1-Complex.exp (-(2*(k:ℂ))*z)) =
    Complex.cosh ((k:ℂ)*z)/Complex.sinh ((k:ℂ)*z)
  have hprod : Complex.exp ((k:ℂ)*z) * Complex.exp (-(2*(k:ℂ))*z) =
      Complex.exp (-((k:ℂ)*z)) := by rw [← Complex.exp_add]; ring_nf
  unfold Complex.cosh Complex.sinh
  rw [← hprod]
  have h₁ : Complex.exp ((k:ℂ)*z)+Complex.exp ((k:ℂ)*z)*Complex.exp (-(2*(k:ℂ))*z) =
      Complex.exp ((k:ℂ)*z)*(1+Complex.exp (-(2*(k:ℂ))*z)) := by ring
  have h₂ : Complex.exp ((k:ℂ)*z)-Complex.exp ((k:ℂ)*z)*Complex.exp (-(2*(k:ℂ))*z) =
      Complex.exp ((k:ℂ)*z)*(1-Complex.exp (-(2*(k:ℂ))*z)) := by ring
  rw [h₁,h₂,div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0),mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

theorem joint_L_limit {k : ℝ} (hk : 0 < k) (n : ℕ) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => L k n (shifted p.2 p.1)) (tailFilter B) (𝓝 ((n:ℂ)*(k:ℂ))) := by
  have ht := ((joint_inv_shift B).const_mul (1-(n:ℂ))).add ((joint_cosh_ratio hk B).const_mul ((n:ℂ)*(k:ℂ)))
  simp only [mul_zero,mul_one,zero_add] at ht
  apply ht.congr'
  filter_upwards [] with p
  simp only [L,div_eq_mul_inv]
  ring

end M15.Normalized.ComplexGeometry
