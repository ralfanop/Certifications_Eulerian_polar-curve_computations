import M15_V590S_ExactTail

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem joint_distance_over_H {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    Tendsto (fun p : ℝ × ℝ => continuedDistance k hk.le n p.1 p.2 /
      H k n (shifted p.2 p.1)) (tailFilter B) (𝓝 1) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨R,C,hR,hC,herr⟩ := shifted_distance_error hk hn B
  obtain ⟨T,hT,hreg⟩ := strip_regular_right_estimates hk hn B
  have hb : Tendsto (fun x : ℝ => (4+4 * |B| * C)*x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (4+4 * |B| * C)
  have hzero : Tendsto (fun p : ℝ × ℝ => continuedDistance k hk.le n p.1 p.2 /
      H k n (shifted p.2 p.1)-1) (tailFilter B) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hb.comp (tendsto_fst (f:=atTop) (g:=𝓟 {y : ℝ | |y| ≤ B})))
    filter_upwards [tail_eventually B (max (max R T) 1)] with p hp
    have hpR := (le_max_left R T).trans ((le_max_left _ _).trans hp.1)
    have hpT := (le_max_right R T).trans ((le_max_left _ _).trans hp.1)
    have hp1 := (le_max_right (max R T) 1).trans hp.1
    have hp0 : 0 < p.1 := by linarith
    let z := shifted p.2 p.1
    have hzr := hreg z (by simpa [z,shifted_re] using hpT) (by simpa [z,shifted_im] using hp.2)
    have hz4 : 4 ≤ ‖F k n z‖ := hzr.2.2.2.1.trans ((le_abs_self z.re).trans
      ((Complex.abs_re_le_norm z).trans hzr.2.2.1))
    have hF : p.1 ≤ ‖F k n z‖ := by
      simpa [z,shifted_re] using (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hzr.2.2.1)
    have hH : p.1^2/4 ≤ ‖H k n z‖ := by
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp0.le hF 2) (by norm_num)).trans
        (H_norm_lower k n hz4)
    have hreal : ‖((g.distance p.1:ℂ)-H k n p.1)‖ ≤ p.1 := by
      rw [H_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      have h₁ := g.height_le_one_distance hp0.le
      have h₂ := g.distance_le hp0.le
      change g.h p.1 ≤ 1+g.distance p.1 at h₁
      change g.distance p.1 ≤ p.1+g.h p.1-1 at h₂
      change -p.1 ≤ g.distance p.1-g.h p.1 ∧ g.distance p.1-g.h p.1 ≤ p.1
      constructor <;> linarith
    have h := herr p.1 p.2 hpR hp.2
    change ‖continuedDistance k hk.le n p.1 p.2 -
      (H k n z+((g.distance p.1:ℂ)-H k n p.1))‖ ≤ |p.2| *(C/p.1^2) at h
    have he : ‖continuedDistance k hk.le n p.1 p.2-H k n z‖ ≤
        p.1+|B| * C := by
      calc
        _ ≤ ‖continuedDistance k hk.le n p.1 p.2-
          (H k n z+((g.distance p.1:ℂ)-H k n p.1))‖+
          ‖(g.distance p.1:ℂ)-H k n p.1‖ := by
            convert norm_add_le (continuedDistance k hk.le n p.1 p.2-
              (H k n z+((g.distance p.1:ℂ)-H k n p.1)))
              ((g.distance p.1:ℂ)-H k n p.1) using 1 <;> ring
        _ ≤ |p.2| *(C/p.1^2)+p.1 := add_le_add h hreal
        _ ≤ _ := by
          have hcp : C/p.1^2 ≤ C := div_le_self hC.le (by nlinarith)
          have hpB : |p.2| ≤ |B| := hp.2.trans (le_abs_self _)
          nlinarith [mul_le_mul hpB hcp (by positivity) (abs_nonneg B)]
    change ‖continuedDistance k hk.le n p.1 p.2/H k n z-1‖ ≤
      (4+4 * |B| * C)*p.1⁻¹
    rw [← div_self hzr.1.1,← sub_div,norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hzr.1.1)).mpr
    have hfactor : 0 ≤ (4+4 * |B| * C)*p.1⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hH hfactor
    have hcalc : (4+4 * |B| * C)*p.1⁻¹*(p.1^2/4)=(1+|B| * C)*p.1 := by
      field_simp [hp0.ne']; ring
    rw [hcalc] at hmul
    exact he.trans ((by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg B) hC.le) (sub_nonneg.mpr hp1)] : p.1+|B| * C ≤ (1+|B| * C)*p.1).trans hmul)
  have h := hzero.add (tendsto_const_nhds (x:=(1:ℂ)))
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [] with p
  ring

/-- Exact coefficient in the actual complex proper-distance coordinate,
uniform for arbitrarily large but fixed deformation bands. -/
theorem joint_proper4_P {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) (c : ℂ) :
    Tendsto (fun p : ℝ × ℝ => continuedDistance k hk.le n p.1 p.2 ^4 *
      P k n c (shifted p.2 p.1)) (tailFilter B) (𝓝 (inverseFourth k n c)) := by
  have h := ((joint_distance_over_H hk hn B).pow 4).mul (joint_radius4_P hk hn B c)
  simp only [one_pow,one_mul] at h
  apply h.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hr := (hreg z (by simpa [z,shifted_re] using hp.1) (by simpa [z,shifted_im] using hp.2)).1
  change (continuedDistance k hk.le n p.1 p.2/H k n z)^4*(H k n z^4*P k n c z) = _
  rw [div_pow]
  field_simp [hr.1] <;> ring

theorem uniform_proper4_P {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) (c : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x ≥ R, ∀ y : ℝ, |y| ≤ B →
      ‖continuedDistance k hk.le n x y ^4*P k n c (shifted y x)-inverseFourth k n c‖ < ε := by
  have ht := joint_proper4_P hk hn B c
  have he : ∀ᶠ p in tailFilter B, continuedDistance k hk.le n p.1 p.2 ^4*P k n c (shifted p.2 p.1) ∈ Metric.ball (inverseFourth k n c) ε := ht (Metric.ball_mem_nhds _ hε)
  exact tail_eventually_uniform (he.mono fun p hp => by simpa [Metric.mem_ball,dist_eq_norm] using hp)

theorem real_proper4_P {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    Tendsto (fun x : ℝ => ((scaledGenerator k hk.le n).distance x:ℂ)^4*P k n c x)
      atTop (𝓝 (inverseFourth k n c)) := by
  have ht := joint_proper4_P hk hn 0 c
  have hp : Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) :=
    (tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall (fun _ => by simp))))
  have hh := ht.comp hp
  simpa [Function.comp_def,continuedDistance,shifted] using hh

end M15.Normalized.ComplexGeometry
