import M15_V607D_SheetExpansion

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Complex
namespace M15.Normalized.ComplexGeometry

def logOffset (k : ℝ) (n : ℕ) : ℝ := -2*(n:ℝ)*Real.log (2*k)-Real.log 2

theorem real_distance_over_fsq {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun x : ℝ => (scaledGenerator k hk.le n).distance x/(M15.Normalized.f k n x)^2)
      atTop (𝓝 (1/2)) := by
  have ht := (joint_distance_over_H hk hn 0).mul (joint_H_over_F2 hk hn 0)
  simp only [one_mul] at ht
  have hp : Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) :=
    (tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall (fun _ => by simp))))
  have hh := Complex.continuous_re.continuousAt.tendsto.comp (ht.comp hp)
  rw [show ((1/2:ℂ)).re=(1/2:ℝ) by norm_num] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hf : F k n (x:ℂ) = (M15.Normalized.f k n x:ℂ) := by
    unfold F M15.Normalized.f M15.Normalized.A
    push_cast
    rw [← Complex.ofReal_mul,sinhc_real]
  have hH : H k n (x:ℂ) ≠ 0 := by rw [H_real]; exact_mod_cast (M15.Normalized.h_pos k n x).ne'
  simp only [Function.comp_def,continuedDistance,shifted,Complex.ofReal_zero,zero_mul,add_zero]
  simp only [intervalIntegral.integral_same,mul_zero,add_zero]
  rw [hf,H_real,← Complex.ofReal_pow,← Complex.ofReal_div,← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_re]
  have hh₀ := M15.Normalized.h_pos k n x
  field_simp [hh₀.ne']

theorem log_sinh_exact {x : ℝ} (hx : 0 < x) :
    Real.log (Real.sinh x) = x-Real.log 2+Real.log (1-Real.exp (-2*x)) := by
  have he : Real.exp (-2*x) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h : Real.sinh x = Real.exp x*(1-Real.exp (-2*x))/2 := by
    rw [Real.sinh_eq, mul_sub,mul_one,← Real.exp_add,show x+ -2*x = -x by ring]
  rw [h,Real.log_div (mul_ne_zero (Real.exp_ne_zero _) (sub_ne_zero.mpr (ne_of_gt he))) (by norm_num),Real.log_mul (Real.exp_ne_zero _) (sub_ne_zero.mpr (ne_of_gt he)),Real.log_exp]
  ring

theorem log_distance_second_scale {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun x : ℝ => Real.log ((scaledGenerator k hk.le n).distance x) -
      (2*(n:ℝ)*k*x-2*((n:ℝ)-1)*Real.log x)) atTop (𝓝 (logOffset k n)) := by
  let g := scaledGenerator k hk.le n
  let f := M15.Normalized.f k n
  have hr := real_distance_over_fsq hk hn
  have hl := (Real.continuousAt_log (by norm_num : (1/2:ℝ) ≠ 0)).tendsto.comp hr
  have he : Tendsto (fun x : ℝ => Real.exp (-2*k*x)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_const_mul_atTop_of_pos (show 0 < 2*k by positivity)).mpr tendsto_id))
    simpa only [Function.comp_def,neg_mul] using hh
  have hh := (Real.continuousAt_log (by norm_num : (1-0:ℝ) ≠ 0)).tendsto.comp
    ((tendsto_const_nhds (x:=(1:ℝ))).sub he)
  have hh' := hh.const_mul (2*(n:ℝ))
  have hsum := (hl.add hh').sub (tendsto_const_nhds (x:=(2*(n:ℝ)*Real.log (2*k))))
  simp only [sub_zero,Real.log_one,mul_zero,add_zero] at hsum
  rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at hsum
  have h := hsum
  rw [show 0-Real.log 2-2*(n:ℝ)*Real.log (2*k)=logOffset k n by unfold logOffset; ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hf : 0 < f x := by
    unfold f M15.Normalized.f M15.Normalized.A
    exact mul_pos hx (pow_pos (M15.Normalized.B_pos k x) _)
  have hd : 0 < g.distance x := hx.trans_le (g.distance_ge hx.le)
  have hkx : 0 < k*x := mul_pos hk hx
  have hs : 0 < Real.sinh (k*x) := Real.sinh_pos_iff.mpr hkx
  change Real.log (g.distance x/(f x)^2) + 2*(n:ℝ)*Real.log (1-Real.exp (-2*k*x)) -
    2*(n:ℝ)*Real.log (2*k) = _
  rw [Real.log_div hd.ne' (pow_ne_zero _ hf.ne'),Real.log_pow]
  have hfLog : Real.log (f x) =
      Real.log x+(n:ℝ)*(Real.log (Real.sinh (k*x))-Real.log (k*x)) := by
    change Real.log (x*M15.Normalized.B k x^n) = _
    rw [Real.log_mul hx.ne' (pow_ne_zero _ (M15.Normalized.B_pos k x).ne'),Real.log_pow,
      M15.Normalized.B_formula k x hkx.ne',Real.log_div hs.ne' hkx.ne']
  rw [hfLog,log_sinh_exact hkx,Real.log_mul hk.ne' hx.ne',Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hk.ne']
  rw [show -2*k*x = -2*(k*x) by ring]
  ring

/-- The logarithmic correction to the inverse distance coordinate is
log log(1/r), not a constant shift of log(1/r). -/
theorem inverse_distance_loglog {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) :
    Tendsto (fun r : ℝ => 2*(n:ℝ)*k*g.generator.U (1/r) -
      Real.log (1/r)-2*((n:ℝ)-1)*Real.log (Real.log (1/r)))
      (𝓝[>] (0:ℝ))
      (𝓝 (-logOffset k n-2*((n:ℝ)-1)*Real.log (2*(n:ℝ)*k))) := by
  have hU := g.generator.distanceIso.symm.tendsto_atTop.comp tendsto_inv_nhdsGT_zero
  have h₁ := (log_distance_second_scale g.hk g.hn).comp hU
  have h₂ := (log_distance_over_generator g.hk g.hn).comp hU
  have ha : 0 < 2*(n:ℝ)*k := mul_pos (mul_pos (by norm_num) (by exact_mod_cast g.hn)) g.hk
  have hl := (Real.continuousAt_log ha.ne').tendsto.comp h₂
  have h := h₁.neg.sub (hl.const_mul (2*((n:ℝ)-1)))
  apply h.congr'
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < 1 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hU.eventually (eventually_gt_atTop (0:ℝ)),self_mem_nhdsWithin,hsmall] with r hr hr0 hr1
  have hx : 0 < g.generator.U r⁻¹ := hr
  have hh : 0 < Real.log (1/r) := Real.log_pos ((one_lt_div (show 0 < r from hr0)).mpr (by simpa using hr1))
  change -(Real.log (g.generator.distance (g.generator.U r⁻¹))-
      (2*(n:ℝ)*k*g.generator.U r⁻¹-2*((n:ℝ)-1)*Real.log (g.generator.U r⁻¹))) -
    2*((n:ℝ)-1)*Real.log (Real.log (g.generator.distance (g.generator.U r⁻¹))/g.generator.U r⁻¹) = _
  rw [g.generator.distance_U,← one_div]
  have hx' : 0 < g.generator.U (1/r) := by simpa [one_div] using hx
  rw [Real.log_div hh.ne' hx'.ne']
  ring

end M15.Normalized.ComplexGeometry
