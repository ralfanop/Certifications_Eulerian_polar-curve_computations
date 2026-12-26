import M15_V590K_UniformDirection

noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem phase_norm (k : ℝ) (n : ℕ) (y : ℝ) : ‖phase k n y‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem phase_ne (k : ℝ) (n : ℕ) (y : ℝ) : phase k n y ≠ 0 := Complex.exp_ne_zero _

theorem phase_cont (k : ℝ) (n : ℕ) : Continuous (phase k n) := by unfold phase; fun_prop

theorem phase_margin {k : ℝ} {n : ℕ} {a b : ℝ} {q : ℂ} (hab : a ≤ b)
    (h : ∀ y ∈ Icc a b, 0 < (q*phase k n y).im) :
    ∃ δ > 0, ∀ y ∈ Icc a b, δ ≤ (q*phase k n y).im := by
  have hc : Continuous (fun y => (q*phase k n y).im) :=
    Complex.continuous_im.comp (continuous_const.mul (phase_cont k n))
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  exact ⟨_,h v hv,fun y hy => hm hy⟩

theorem uniform_projected_band {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {B a b : ℝ} (hB : 0 ≤ B) (ha : -B ≤ a) (hb : b ≤ B) (hab : a ≤ b)
    {q : ℂ} (hq : ∀ y ∈ Icc a b, 0 < (q*phase k n y).im) :
    ∃ R > 0, ∀ x ≥ R, ∀ y ∈ Icc a b, 0 ≤ (q*Jplus k n (shifted y x)).im := by
  obtain ⟨δ,hδ,hmargin⟩ := phase_margin hab hq
  have hq0 : q ≠ 0 := by
    intro he; have h := hq a ⟨le_rfl,hab⟩; simp [he] at h
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  obtain ⟨S,hS⟩ := uniform_J_direction hk hn hB (ε:=δ/(2*‖q‖)) (by positivity)
  obtain ⟨T,hT,hreg⟩ := strip_regular_right_estimates hk hn B
  refine ⟨max S T,hT.trans_le (le_max_right _ _),fun x hx y hy => ?_⟩
  have hxT := (le_max_right S T).trans hx
  have hxS := (le_max_left S T).trans hx
  have hyB : |y| ≤ B := abs_le.mpr ⟨ha.trans hy.1,hy.2.trans hb⟩
  let g := scaledGenerator k hk.le n
  have hj : Jplus k n x = (g.D x:ℂ) :=
    Jplus_real k hk.le n (hT.trans_le hxT)
      (lt_of_lt_of_le (by norm_num) (hreg (x:ℂ) (by simpa using hxT) (by simpa using hB)).2.1)
  let A := Jplus k n (shifted y x)/(Jplus k n x*phase k n y)
  have haA : ‖A-1‖ < δ/(2*‖q‖) := hS x hxS y hyB
  have hA : Jplus k n (shifted y x) = A*(Jplus k n x*phase k n y) := by
    unfold A
    field_simp [hj,phase_ne,show (g.D x:ℂ) ≠ 0 by exact_mod_cast (g.D_pos x).ne']
  have hsmall : ‖q*phase k n y*(A-1)‖ < δ/2 := by
    rw [norm_mul,norm_mul,phase_norm,mul_one]
    calc
      _ < ‖q‖*(δ/(2*‖q‖)) := mul_lt_mul_of_pos_left haA hqnorm
      _ = _ := by field_simp [hqnorm.ne']; ring
  have him : -(q*phase k n y*(A-1)).im ≤ ‖q*phase k n y*(A-1)‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have hnonneg : 0 ≤ (q*phase k n y*A).im := by
    have he : q*phase k n y*A = q*phase k n y+q*phase k n y*(A-1) := by ring
    rw [he,Complex.add_im]
    linarith [hmargin y hy]
  rw [hA,hj,show q*(A*((g.D x:ℂ)*phase k n y)) = (q*phase k n y*A)*(g.D x:ℂ) by ring,
    Complex.mul_im]
  simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  exact mul_nonneg hnonneg (g.D_pos x).le

end M15.Normalized.ComplexGeometry
