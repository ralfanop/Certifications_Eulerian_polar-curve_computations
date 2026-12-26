import M15_V590K_SpectralSeries

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem uniform_projected_spectral_band {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {B a b : ℝ} (hB : 0 ≤ B) (ha : -B ≤ a) (hb : b ≤ B) (_hab : a ≤ b)
    {D : Set ℂ} {Q δ : ℝ} (hQ : 0 < Q) (hδ : 0 < δ)
    (hq : ∀ q ∈ D, ‖q‖ ≤ Q)
    (hmargin : ∀ q ∈ D, ∀ y ∈ Icc a b, δ ≤ (q*phase k n y).im) :
    ∃ R > 0, ∀ q ∈ D, ∀ x ≥ R, ∀ y ∈ Icc a b, 0 ≤ (q*Jplus k n (shifted y x)).im := by
  obtain ⟨S,hS⟩ := uniform_J_direction hk hn hB (ε:=δ/(2*Q)) (by positivity)
  obtain ⟨T,hT,hreg⟩ := strip_regular_right_estimates hk hn B
  refine ⟨max S T,hT.trans_le (le_max_right _ _),fun q hqD x hx y hy => ?_⟩
  have hxT := (le_max_right S T).trans hx
  have hxS := (le_max_left S T).trans hx
  have hyB : |y| ≤ B := abs_le.mpr ⟨ha.trans hy.1,hy.2.trans hb⟩
  let g := scaledGenerator k hk.le n
  have hj : Jplus k n x = (g.D x:ℂ) :=
    Jplus_real k hk.le n (hT.trans_le hxT)
      (lt_of_lt_of_le (by norm_num) (hreg (x:ℂ) (by simpa using hxT) (by simpa using hB)).2.1)
  let A := Jplus k n (shifted y x)/(Jplus k n x*phase k n y)
  have haA : ‖A-1‖ < δ/(2*Q) := hS x hxS y hyB
  have hA : Jplus k n (shifted y x) = A*(Jplus k n x*phase k n y) := by
    unfold A
    field_simp [hj,phase_ne,show (g.D x:ℂ) ≠ 0 by exact_mod_cast (g.D_pos x).ne']
  have hsmall : ‖q*phase k n y*(A-1)‖ < δ/2 := by
    rw [norm_mul,norm_mul,phase_norm,mul_one]
    calc
      _ ≤ Q*‖A-1‖ := mul_le_mul_of_nonneg_right (hq q hqD) (norm_nonneg _)
      _ < Q*(δ/(2*Q)) := mul_lt_mul_of_pos_left haA hQ
      _ = _ := by field_simp [hQ.ne']; ring
  have him : -(q*phase k n y*(A-1)).im ≤ ‖q*phase k n y*(A-1)‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have hnonneg : 0 ≤ (q*phase k n y*A).im := by
    have he : q*phase k n y*A = q*phase k n y+q*phase k n y*(A-1) := by ring
    rw [he,Complex.add_im]
    linarith [hmargin q hqD y hy]
  rw [hA,hj,show q*(A*((g.D x:ℂ)*phase k n y)) = (q*phase k n y*A)*(g.D x:ℂ) by ring,
    Complex.mul_im]
  simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  exact mul_nonneg hnonneg (g.D_pos x).le

end M15.Normalized.ComplexGeometry
