import M15_V607C_RatioJumps

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric M15.Threshold
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem even_Bat_linear (j : ℤ) (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0) :
    Tendsto (fun r : ℝ => g.Bat c j r/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (-1/g.zeroA c)) := by
  have h₀ := even_threshold_B_linear g.generator.scatteringProfile 1 c ha hb
  have h := (g.Bat_sub_small c 0 j).add h₀
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← g.chart_centerB c (show 0 < r from hr)]
  simp [Bat,deck_zero,← add_div]

theorem odd_Aat_linear (j : ℤ) (ha : g.zeroA c=0) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => g.Aat c j r/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (1/g.zeroB c)) := by
  have h₀ := odd_threshold_A_linear g.generator.scatteringProfile 1 c ha hb
  have h := (g.Aat_sub_small c 0 j).add h₀
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← g.chart_centerA c (show 0 < r from hr)]
  simp [Aat,deck_zero,← add_div]

theorem Aat_eventually_ne (j : ℤ) : ∀ᶠ r in 𝓝[>] (0:ℝ), g.Aat c j r ≠ 0 := by
  by_cases ha : g.zeroA c = 0
  · have hb := (laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_left (fun h => h ha)
    filter_upwards [(g.odd_Aat_linear c j ha hb).eventually_ne (div_ne_zero one_ne_zero hb)] with r hr
    intro he
    exact hr (by simp [he])
  · exact (g.Aat_limit c j).eventually_ne ha

theorem Bat_eventually_ne (j : ℤ) : ∀ᶠ r in 𝓝[>] (0:ℝ), g.Bat c j r ≠ 0 := by
  by_cases hb : g.zeroB c = 0
  · have ha := (laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_right (fun h => h hb)
    filter_upwards [(g.even_Bat_linear c j ha hb).eventually_ne (div_ne_zero (by norm_num) ha)] with r hr
    intro he
    exact hr (by simp [he])
  · exact (g.Bat_limit c j).eventually_ne hb

theorem sheet_W_eventually_ne (j : ℤ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), g.W c (deck j (thresholdChart r)) ≠ 0 := by
  filter_upwards [g.Aat_eventually_ne c j,g.Bat_eventually_ne c j] with r ha hb
  rw [g.W_center]
  exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hb

theorem even_normalized_admittance_jump (i j : ℤ) {s : ℝ → ℂ} {L : ℂ}
    (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0)
    (hL : Tendsto (fun r => s r*g.Dat c i j r) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun r => (s r*(r:ℂ)^2)*(g.Hat c j r-g.Hat c i r))
      (𝓝[>] (0:ℝ)) (𝓝 (-L*(g.zeroA c)^2)) := by
  have hn : (-1:ℂ)/g.zeroA c ≠ 0 := div_ne_zero (by norm_num) ha
  have h := hL.neg.div ((g.even_Bat_linear c i ha hb).mul (g.even_Bat_linear c j ha hb)) (mul_ne_zero hn hn)
  rw [show -L/((-1/g.zeroA c)*(-1/g.zeroA c)) = -L*(g.zeroA c)^2 by field_simp [ha] <;> ring <;> simp] at h
  apply h.congr'
  filter_upwards [g.Bat_eventually_ne c i,g.Bat_eventually_ne c j,self_mem_nhdsWithin] with r hi hj hr
  rw [g.Hat_sub_eq c i j r hi hj]
  change -(s r*g.Dat c i j r)/((g.Bat c i r/(r:ℂ))*(g.Bat c j r/(r:ℂ)))=_
  field_simp [hi,hj,show (r:ℂ) ≠ 0 by exact_mod_cast (show 0 < r from hr).ne']
  <;> ring

theorem odd_normalized_impedance_jump (i j : ℤ) {s : ℝ → ℂ} {L : ℂ}
    (ha : g.zeroA c=0) (hb : g.zeroB c ≠ 0)
    (hL : Tendsto (fun r => s r*g.Dat c i j r) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun r => (s r*(r:ℂ)^2)*(g.Iat c j r-g.Iat c i r))
      (𝓝[>] (0:ℝ)) (𝓝 (L*(g.zeroB c)^2)) := by
  have hn : (1:ℂ)/g.zeroB c ≠ 0 := div_ne_zero one_ne_zero hb
  have h := hL.div ((g.odd_Aat_linear c i ha hb).mul (g.odd_Aat_linear c j ha hb)) (mul_ne_zero hn hn)
  rw [show L/((1/g.zeroB c)*(1/g.zeroB c)) = L*(g.zeroB c)^2 by field_simp [hb] <;> ring <;> simp] at h
  apply h.congr'
  filter_upwards [g.Aat_eventually_ne c i,g.Aat_eventually_ne c j,self_mem_nhdsWithin] with r hi hj hr
  rw [g.Iat_sub_eq c i j r hi hj]
  change (s r*g.Dat c i j r)/((g.Aat c i r/(r:ℂ))*(g.Aat c j r/(r:ℂ)))=_
  field_simp [hi,hj,show (r:ℂ) ≠ 0 by exact_mod_cast (show 0 < r from hr).ne']
  <;> ring

theorem even_normalized_operator_jump (R : ℝ) (hR : 0 < R) (i j : ℤ) {s : ℝ → ℂ} {L : ℂ}
    (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0)
    (hL : Tendsto (fun r => s r*g.Dat c i j r) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun r => (s r*(r:ℂ)^2) • (g.projectiveOp c R (deck j (thresholdChart r))-
      g.projectiveOp c R (deck i (thresholdChart r)))) (𝓝[>] (0:ℝ))
      (𝓝 ((-L*(g.zeroA c)^2) • g.evenOp c R 0)) := by
  have hE := radial_core_limit (g.evenOp_analytic c R 0 (mem_ball_self hR))
  have hO := radial_core_limit (g.oddOp_analytic c R 0 (mem_ball_self hR))
  have hi := (radial_ofReal_tendsto.pow 2).mul (g.normalized_impedance_jump c i j ha hL)
  have h := ((g.even_normalized_admittance_jump c i j ha hb hL).smul hE).add (hi.smul hO)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_smul,add_zero] at h
  apply h.congr
  intro r
  simp only [projectiveOp,energy,deck_exp,smul_sub,smul_add,mul_smul,Hat,Iat,sub_smul]
  simp only [smul_comm ((r:ℂ)^2) (s r)]
  abel

theorem odd_normalized_operator_jump (R : ℝ) (hR : 0 < R) (i j : ℤ) {s : ℝ → ℂ} {L : ℂ}
    (ha : g.zeroA c=0) (hb : g.zeroB c ≠ 0)
    (hL : Tendsto (fun r => s r*g.Dat c i j r) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun r => (s r*(r:ℂ)^2) • (g.projectiveOp c R (deck j (thresholdChart r))-
      g.projectiveOp c R (deck i (thresholdChart r)))) (𝓝[>] (0:ℝ))
      (𝓝 ((L*(g.zeroB c)^2) • g.oddOp c R 0)) := by
  have hE := radial_core_limit (g.evenOp_analytic c R 0 (mem_ball_self hR))
  have hO := radial_core_limit (g.oddOp_analytic c R 0 (mem_ball_self hR))
  have hi := (radial_ofReal_tendsto.pow 2).mul (g.normalized_admittance_jump c i j hb hL)
  have h := (hi.smul hE).add ((g.odd_normalized_impedance_jump c i j ha hb hL).smul hO)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_smul,zero_add] at h
  apply h.congr
  intro r
  simp only [projectiveOp,energy,deck_exp,smul_sub,smul_add,mul_smul,Hat,Iat,sub_smul]
  simp only [smul_comm ((r:ℂ)^2) (s r)]
  abel

end M15.Normalized.ComplexGeometry.LogGeometry
