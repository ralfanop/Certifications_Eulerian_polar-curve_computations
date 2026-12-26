import M15_V607D_TailExpansion

noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Complex
namespace M15.Normalized.ComplexGeometry
open StripFlat

theorem stripFlat_distance_over_H {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B) :
    StripFlat B (fun p => continuedDistance k hk.le n p.1 p.2/H k n (shifted p.2 p.1)-1) := by
  intro N
  let g := scaledGenerator k hk.le n
  obtain ⟨R,C,hR,hC,herr⟩ := shifted_distance_error hk hn B
  obtain ⟨T,hT,hreg⟩ := strip_regular_right_estimates hk hn B
  have hlim := ((stripFlat_H_inv hk hn hB) (N+1)).norm.const_mul (1+|B| * C)
  simp only [norm_zero,mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [tail_eventually B (max (max R T) 1)] with p hp
  have hpR := (le_max_left R T).trans ((le_max_left _ _).trans hp.1)
  have hpT := (le_max_right R T).trans ((le_max_left _ _).trans hp.1)
  have hp1 := (le_max_right (max R T) 1).trans hp.1
  have hp0 : 0 < p.1 := by linarith
  let z := shifted p.2 p.1
  have hzr := hreg z (by simpa [z,shifted_re] using hpT) (by simpa [z,shifted_im] using hp.2)
  have hz : p.1 ≤ ‖z‖ := by
    simpa [z,shifted_re] using (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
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
      (1+|B| * C)*‖z‖ := by
    calc
      _ ≤ ‖continuedDistance k hk.le n p.1 p.2-
          (H k n z+((g.distance p.1:ℂ)-H k n p.1))‖+
          ‖(g.distance p.1:ℂ)-H k n p.1‖ := by
            convert norm_add_le (continuedDistance k hk.le n p.1 p.2-
              (H k n z+((g.distance p.1:ℂ)-H k n p.1)))
              ((g.distance p.1:ℂ)-H k n p.1) using 1 <;> ring
      _ ≤ |p.2| *(C/p.1^2)+p.1 := add_le_add h hreal
      _ ≤ (1+|B| * C)*p.1 := by
        have hcp : C/p.1^2 ≤ C := div_le_self hC.le (by nlinarith)
        have hpB : |p.2| ≤ |B| := hp.2.trans (le_abs_self _)
        nlinarith [mul_le_mul hpB hcp (by positivity) (abs_nonneg B),
          mul_nonneg (mul_nonneg (abs_nonneg B) hC.le) (sub_nonneg.mpr hp1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  change ‖z^N*(continuedDistance k hk.le n p.1 p.2/H k n z-1)‖ ≤
      (1+|B| * C)*‖z^(N+1)*(H k n z)⁻¹‖
  rw [← div_self hzr.1.1,← sub_div,norm_mul,norm_div,norm_mul,norm_inv,norm_pow,norm_pow,_root_.pow_succ,div_eq_mul_inv]
  calc
    _ ≤ ‖z‖^N * (((1+|B| * C)*‖z‖)*‖H k n z‖⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
    _ = _ := by ring

theorem stripFlat_proper4_P {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B) (c : ℂ) :
    StripFlat B (fun p => continuedDistance k hk.le n p.1 p.2^4*P k n c (shifted p.2 p.1) -
      potentialGerm k n c (shifted p.2 p.1)⁻¹) := by
  have h := (stripFlat_distance_over_H hk hn hB).power_difference
    (joint_distance_over_H hk hn B) (tendsto_const_nhds (x:=(1:ℂ))) 4
  have h' := h.mul_limit (joint_radius4_P hk hn B c)
  apply (h'.add (stripFlat_radius4_P hk hn hB c)).congr
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn B
  filter_upwards [tail_eventually B R] with p hp
  let z := shifted p.2 p.1
  have hr := (hreg z (by simpa [z,shifted_re] using hp.1)
    (by simpa [z,shifted_im] using hp.2)).1
  change ((continuedDistance k hk.le n p.1 p.2/H k n z)^4-(1:ℂ)^4)*
    (H k n z^4*P k n c z)+(H k n z^4*P k n c z-potentialGerm k n c z⁻¹) =
      continuedDistance k hk.le n p.1 p.2^4*P k n c z-potentialGerm k n c z⁻¹
  field_simp [hr.1]
  <;> ring

theorem inverse_generator_analytic_remainder {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (B : ℝ) :
    ∃ a : ℕ → ℂ, (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (f u)) ∧
      ∀ N : ℕ, Tendsto (fun p : ℝ × ℝ => shifted p.2 p.1^N *
        (f (shifted p.2 p.1)⁻¹ - ∑ j ∈ Finset.range (N+1), (shifted p.2 p.1)⁻¹^j*a j))
        (tailFilter B) (𝓝 0) := by
  obtain ⟨a,ha,hb⟩ := M15.Threshold.analytic_series_remainder hf
  refine ⟨a,by simpa [smul_eq_mul] using ha,fun N => ?_⟩
  obtain ⟨C,hC,hC'⟩ := hb (N+1)
  have hlim := (joint_inv_shift B).norm.const_mul C
  simp only [norm_zero,mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [(joint_inv_shift B).eventually hC',tail_eventually B 1] with p hp hr
  let z := shifted p.2 p.1
  have hz : z ≠ 0 := by intro he; have := congrArg Complex.re he; simp [z,shifted_re] at this; linarith [hr.1]
  change ‖z^N*(f z⁻¹-∑ j ∈ Finset.range (N+1),z⁻¹^j*a j)‖ ≤ C*‖z⁻¹‖
  rw [norm_mul,norm_pow]
  calc
    _ ≤ ‖z‖^N*(C*‖z⁻¹‖^(N+1)) := mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul,z] using hp) (by positivity)
    _ = _ := by rw [norm_inv,_root_.pow_succ,inv_pow]
                have hh : ‖z‖^N ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
                calc
                  _ = C*(‖z‖^N*(‖z‖^N)⁻¹)*‖z‖⁻¹ := by ring
                  _ = _ := by rw [mul_inv_cancel₀ hh,mul_one]

/-- All inverse-generator coefficients of the actual proper-distance
potential come from a single convergent rational germ. The assertion
is uniform across every fixed complex deformation band. -/
theorem proper4_P_all_inverse_orders {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∀ N : ℕ, Tendsto (fun p : ℝ × ℝ => shifted p.2 p.1^N *
        (continuedDistance k hk.le n p.1 p.2^4 * P k n c (shifted p.2 p.1) -
          ∑ j ∈ Finset.range (N+1), (shifted p.2 p.1)⁻¹^j*a j))
          (tailFilter B) (𝓝 0) := by
  obtain ⟨a,ha,hb⟩ := inverse_generator_analytic_remainder (potentialGerm_analytic hk hn c) B
  refine ⟨a,ha,fun N => ?_⟩
  have h := ((stripFlat_proper4_P hk hn hB c) N).add (hb N)
  simp only [zero_add] at h
  apply h.congr
  intro p
  ring

end M15.Normalized.ComplexGeometry
