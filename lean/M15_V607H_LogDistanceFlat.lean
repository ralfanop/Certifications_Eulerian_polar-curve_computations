import M15_V607D_LogCoordinate
import M15_V607G_ExplicitGerm

/-! The exact logarithmic distance relation has only its linear,
logarithmic and constant terms, modulo an error smaller than every
inverse-generator power. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open StripFlat

def RealFlat (f : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, Tendsto (fun x : ℝ => x^N*f x) atTop (𝓝 0)

namespace RealFlat
theorem add {f g : ℝ → ℝ} (hf : RealFlat f) (hg : RealFlat g) :
    RealFlat (fun x => f x+g x) := by
  intro N
  simpa only [mul_add,add_zero] using (hf N).add (hg N)

theorem const_mul {f : ℝ → ℝ} (hf : RealFlat f) (a : ℝ) :
    RealFlat (fun x => a*f x) := by
  intro N
  convert (hf N).const_mul a using 1
  · ext x; ring
  · simp

theorem tendsto {f : ℝ → ℝ} (hf : RealFlat f) : Tendsto f atTop (𝓝 0) := by
  simpa using hf 0

theorem congr {f g : ℝ → ℝ} (hf : RealFlat f) (he : f =ᶠ[atTop] g) :
    RealFlat g := fun N => (hf N).congr' (he.mono fun _ h => by rw [h])

theorem of_strip {f : ℝ × ℝ → ℂ} (hf : StripFlat 0 f) :
    RealFlat (fun x => (f (x,0)).re) := by
  intro N
  have h := ((hf N).comp (show Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) by
    simpa only [abs_zero] using tailFilter_fixed 0))
  have hh := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa [Function.comp_def,shifted,← Complex.ofReal_pow,Complex.mul_re] using hh

theorem log_one_add {f : ℝ → ℝ} (hf : RealFlat f) :
    RealFlat (fun x => Real.log (1+f x)) := by
  intro N
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (hf N).norm.const_mul 2
  simp only [norm_zero,mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop (0:ℝ),hf.tendsto.eventually
    (eventually_gt_nhds (show (-1/2:ℝ)<0 by norm_num))] with x hx hf'
  have hy : 0 < 1+f x := by linarith
  have hlog : |Real.log (1+f x)| ≤ 2*|f x| := by
    have hupper := Real.log_le_sub_one_of_pos hy
    have hlower := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    rw [Real.log_inv] at hlower
    apply abs_le.mpr
    constructor
    · have hquot : (1+f x)⁻¹-1 ≤ 2*|f x| := by
        rw [show (1+f x)⁻¹-1= -f x/(1+f x) by field_simp [hy.ne']]
        apply (div_le_iff₀ hy).mpr
        have h1 := neg_le_abs (f x)
        have h2 := mul_nonneg (abs_nonneg (f x)) (show 0 ≤ 1+2*f x by linarith)
        nlinarith
      linarith
    · linarith [le_abs_self (f x),abs_nonneg (f x)]
  rw [norm_mul,norm_pow,Real.norm_of_nonneg hx,Real.norm_eq_abs,norm_mul,norm_pow,
    Real.norm_of_nonneg hx,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hlog (pow_nonneg hx N)).trans_eq (by ring)
end RealFlat

theorem real_F_eq (k : ℝ) (n : ℕ) (x : ℝ) :
    F k n (x:ℂ) = (M15.Normalized.f k n x:ℂ) := by
  unfold F M15.Normalized.f M15.Normalized.A
  push_cast
  rw [← Complex.ofReal_mul,sinhc_real]

theorem real_distance_ratio_flat {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    RealFlat (fun x => 2*(scaledGenerator k hk.le n).distance x/(M15.Normalized.f k n x)^2-1) := by
  have h := (stripFlat_distance_over_H hk hn (B:=0) le_rfl).mul_limit (joint_H_over_F2 hk hn 0)
  have h' := (h.add (stripFlat_HF hk hn (B:=0) le_rfl)).const_mul 2
  have he := RealFlat.of_strip h'
  apply he.congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx0
  have hx := hx0.ne'
  have hH : H k n (x:ℂ) ≠ 0 := by rw [H_real]; exact_mod_cast (M15.Normalized.h_pos k n x).ne'
  -- Use complex algebra before taking real parts.
  have hF : F k n (x:ℂ) ≠ 0 := by
    rw [real_F_eq]
    exact_mod_cast mul_ne_zero hx (pow_ne_zero n (M15.Normalized.B_pos k x).ne')
  have hh : shifted 0 x=(x:ℂ) := by simp [shifted]
  simp only [hh,continuedDistance_real]
  rw [show 2*((((scaledGenerator k hk.le n).distance x:ℂ)/H k n x-1)*
      (H k n x/F k n x^2)+(H k n x/F k n x^2-1/2)) =
      2*((scaledGenerator k hk.le n).distance x:ℂ)/F k n x^2-1 by field_simp [hH,hF]; ring]
  rw [real_F_eq]
  norm_cast

theorem exp_negative_flat {a : ℝ} (ha : 0 < a) : RealFlat (fun x => Real.exp (-a*x)) := by
  intro N
  convert tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N:ℝ) a ha using 1
  ext x
  rw [Real.rpow_natCast]

theorem log_distance_flat {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    RealFlat (fun x => Real.log ((scaledGenerator k hk.le n).distance x) -
      (2*(n:ℝ)*k*x-2*((n:ℝ)-1)*Real.log x+logOffset k n)) := by
  let g := scaledGenerator k hk.le n
  let f := M15.Normalized.f k n
  have h1 := (real_distance_ratio_flat hk hn).log_one_add
  have h2 := ((exp_negative_flat (show 0 < 2*k by positivity)).const_mul (-1)).log_one_add.const_mul (2*(n:ℝ))
  apply (h1.add h2).congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hf : 0 < f x := by
    unfold f M15.Normalized.f M15.Normalized.A
    exact mul_pos hx (pow_pos (M15.Normalized.B_pos k x) _)
  have hd : 0 < g.distance x := hx.trans_le (g.distance_ge hx.le)
  have hkx : 0 < k*x := mul_pos hk hx
  have hs : 0 < Real.sinh (k*x) := Real.sinh_pos_iff.mpr hkx
  change Real.log (1+(2*g.distance x/(f x)^2-1)) +
      2*(n:ℝ)*Real.log (1+ -1*Real.exp (-(2*k)*x)) = _
  rw [show 1+(2*g.distance x/(f x)^2-1)=2*g.distance x/(f x)^2 by ring,
    Real.log_div (mul_ne_zero (by norm_num) hd.ne') (pow_ne_zero _ hf.ne'),
    Real.log_mul (by norm_num) hd.ne',Real.log_pow]
  have hfLog : Real.log (f x) =
      Real.log x+(n:ℝ)*(Real.log (Real.sinh (k*x))-Real.log (k*x)) := by
    change Real.log (x*M15.Normalized.B k x^n) = _
    rw [Real.log_mul hx.ne' (pow_ne_zero _ (M15.Normalized.B_pos k x).ne'),Real.log_pow,
      M15.Normalized.B_formula k x hkx.ne',Real.log_div hs.ne' hkx.ne']
  rw [hfLog,log_sinh_exact hkx,Real.log_mul hk.ne' hx.ne']
  rw [show -(2*k)*x = -2*(k*x) by ring,neg_one_mul,← sub_eq_add_neg]
  unfold logOffset
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hk.ne']
  change _ = Real.log (g.distance x)-_
  ring

end M15.Normalized.ComplexGeometry
