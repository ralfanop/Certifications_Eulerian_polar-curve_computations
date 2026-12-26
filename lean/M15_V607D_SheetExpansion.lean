import M15_V607C_OperatorLogObstruction
import M15_V590R_ConcreteLaurent

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Complex M15.Threshold
namespace M15.Threshold

/-- One positive power of radial frequency is smaller than every
inverse logarithmic power. -/
theorem radial_log_power_small (N : ℕ) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^N*(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ => Real.log (1/r)) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp hlog
  have hc := Complex.continuous_ofReal.continuousAt (x:=0) |>.tendsto |>.comp h
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  have he : Real.exp (-Real.log (1/r)) = r := by
    rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 1/r),one_div,inv_inv]
  change ((Real.log (1/r)^N * Real.exp (-Real.log (1/r)):ℝ):ℂ) = _
  rw [he,Complex.ofReal_mul,Complex.ofReal_pow]

/-- A finite cubic normalized jump implies flatness at the preceding
radial order in every inverse-logarithmic scale. -/
theorem radial_previous_order_flat {f : ℝ → ℂ} {L : ℂ} (m N : ℕ)
    (hf : Tendsto (fun r : ℝ => f r/(r:ℂ)^(m+1)) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^N*(f r/(r:ℂ)^m))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (radial_log_power_small N).mul hf
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast (show 0 < r from hr).ne'
  rw [pow_succ]
  field_simp [hr0]
  <;> ring

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem impedance_sheet_quadratic_flat (i j : ℤ) (ha : g.zeroA c ≠ 0) (N : ℕ) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^N*((g.Iat c j r-g.Iat c i r)/(r:ℂ)^2))
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
  radial_previous_order_flat 2 N (g.cubic_impedance_jump c i j ha)

theorem admittance_sheet_quadratic_flat (i j : ℤ) (hb : g.zeroB c ≠ 0) (N : ℕ) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^N*((g.Hat c j r-g.Hat c i r)/(r:ℂ)^2))
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
  radial_previous_order_flat 2 N (g.cubic_admittance_jump c i j hb)

theorem sheet_impedance_quadratic (j : ℤ) (ha : g.zeroA c ≠ 0) :
    Tendsto (fun r : ℝ => (g.Iat c j r-g.zeroB c/g.zeroA c+(r:ℂ)/(g.zeroA c)^2)/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (g.impedanceQuadratic c)) := by
  have hf := g.impedance_sheet_quadratic_flat c 0 j ha 0
  simp only [pow_zero,one_mul] at hf
  have h := hf.add (g.chart_impedance_quadratic c ha)
  simp only [zero_add] at h
  apply h.congr
  intro r
  simp only [Iat,deck_zero]
  ring

theorem sheet_admittance_quadratic (j : ℤ) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (g.Hat c j r-g.zeroA c/g.zeroB c-(r:ℂ)/(g.zeroB c)^2)/(r:ℂ)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (g.admittanceQuadratic c)) := by
  have hf := g.admittance_sheet_quadratic_flat c 0 j hb 0
  simp only [pow_zero,one_mul] at hf
  have h := hf.add (g.chart_admittance_quadratic c hb)
  simp only [zero_add] at h
  apply h.congr
  intro r
  simp only [Hat,deck_zero]
  ring

theorem even_admittance_constant_flat (i j : ℤ) (ha : g.zeroA c ≠ 0) (hb : g.zeroB c = 0) (N : ℕ) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^N*(g.Hat c j r-g.Hat c i r))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := g.even_normalized_admittance_jump c i j ha hb
    (s:=fun r => ((r:ℂ)^3)⁻¹) (L:=cubicJump (k:=k) (n:=n) c i j)
    (by simpa [Dat,cubicJump,div_eq_mul_inv,mul_comm] using g.actual_pair_cubic_frequency_limit c i j)
  have h : Tendsto (fun r : ℝ => (g.Hat c j r-g.Hat c i r)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-cubicJump (k:=k) (n:=n) c i j*(g.zeroA c)^2)) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast (show 0 < r from hr).ne']
    <;> ring
  simpa using radial_previous_order_flat 0 N (by simpa only [zero_add,pow_one] using h)

theorem odd_impedance_constant_flat (i j : ℤ) (ha : g.zeroA c = 0) (hb : g.zeroB c ≠ 0) (N : ℕ) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^N*(g.Iat c j r-g.Iat c i r))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := g.odd_normalized_impedance_jump c i j ha hb
    (s:=fun r => ((r:ℂ)^3)⁻¹) (L:=cubicJump (k:=k) (n:=n) c i j)
    (by simpa [Dat,cubicJump,div_eq_mul_inv,mul_comm] using g.actual_pair_cubic_frequency_limit c i j)
  have h : Tendsto (fun r : ℝ => (g.Iat c j r-g.Iat c i r)/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (cubicJump (k:=k) (n:=n) c i j*(g.zeroB c)^2)) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast (show 0 < r from hr).ne']
    <;> ring
  simpa using radial_previous_order_flat 0 N (by simpa only [zero_add,pow_one] using h)

theorem sheet_even_laurent_constant (j : ℤ) (ha : g.zeroA c ≠ 0) (hb : g.zeroB c=0) :
    Tendsto (fun r : ℝ => g.Hat c j r+(g.zeroA c)^2/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-g.impedanceQuadratic c/(-1/(g.zeroA c)^2)^2)) := by
  have hf := g.even_admittance_constant_flat c 0 j ha hb 0
  simp only [pow_zero,one_mul] at hf
  have h := hf.add (g.chart_even_laurent_constant c ha hb)
  simp only [zero_add] at h
  apply h.congr
  intro r
  simp only [Hat,deck_zero]
  ring

theorem sheet_odd_laurent_constant (j : ℤ) (ha : g.zeroA c=0) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => g.Iat c j r-(g.zeroB c)^2/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-g.admittanceQuadratic c/(1/(g.zeroB c)^2)^2)) := by
  have hf := g.odd_impedance_constant_flat c 0 j ha hb 0
  simp only [pow_zero,one_mul] at hf
  have h := hf.add (g.chart_odd_laurent_constant c ha hb)
  simp only [zero_add] at h
  apply h.congr
  intro r
  simp only [Iat,deck_zero]
  ring
end M15.Normalized.ComplexGeometry.LogGeometry
