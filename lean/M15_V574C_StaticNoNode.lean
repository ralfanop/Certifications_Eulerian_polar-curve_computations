import M15_V574C_StaticThreshold

/-! Positivity of the first static resonance by the positive integral
kernel and the variational norm, not by numerical sampling. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]
open M15.Fredholm
local notation "ω" => gen.staticMassMeasure
local notation "H" => Ltwo ω
local notation "t" => gen.staticCritical
def staticYReal (x : ℝ) : ℝ := (gen.staticY (t:ℂ) x).re
local notation "Y" => gen.staticYReal
local notation "ker" => fun x y => gen.staticJ (max x y)

def resonancePart (neg : Bool) (x : ℝ) : ℝ :=
  max 0 (if neg then -Y x else Y x)

theorem resonancePart_nonneg (neg : Bool) (x : ℝ) : 0 ≤ gen.resonancePart neg x := le_max_left _ _

theorem resonancePart_bound (neg : Bool) (x : ℝ) :
    gen.resonancePart neg x ≤ gen.staticYBound (t:ℂ) := by
  have hy := (Complex.abs_re_le_norm _).trans (gen.staticY_bound (t:ℂ) x)
  unfold resonancePart staticYReal
  split
  · exact max_le (gen.staticYBound_nonneg _) (by linarith [(abs_le.mp hy).1])
  · exact max_le (gen.staticYBound_nonneg _) (abs_le.mp hy).2

theorem resonancePart_meas (neg : Bool) : Measurable (gen.resonancePart neg) := by
  have h := Complex.continuous_re.measurable.comp (gen.staticY_meas (t:ℂ)).measurable
  cases neg
  · exact measurable_const.max h
  · exact measurable_const.max h.neg

theorem resonancePart_mem (neg : Bool) : MemLp (fun x => (gen.resonancePart neg x:ℂ)) 2 ω := by
  apply MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp (gen.resonancePart_meas neg)).aestronglyMeasurable
    (gen.staticYBound (t:ℂ))
  exact ae_of_all _ fun x => by
    change ‖(gen.resonancePart neg x:ℂ)‖ ≤ gen.staticYBound (t:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg (gen.resonancePart_nonneg _ _)]
    exact gen.resonancePart_bound _ _

def resonancePartVector (neg : Bool) : H := (gen.resonancePart_mem neg).toLp _

theorem resonancePartVector_ae (neg : Bool) :
    (fun x => gen.resonancePartVector neg x) =ᵐ[ω] fun x => (gen.resonancePart neg x:ℂ) :=
  (gen.resonancePart_mem neg).coeFn_toLp

theorem resonancePart_decomp (x : ℝ) :
    Y x = gen.resonancePart false x-gen.resonancePart true x := by
  unfold resonancePart
  simp only [Bool.false_eq_true,if_false,if_true]
  by_cases h : 0 ≤ Y x
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
  · have hn := le_of_not_ge h
    rw [max_eq_left hn,max_eq_right (neg_nonneg.mpr hn)]
    ring

theorem resonancePart_kernel_integrable (neg : Bool) (x : ℝ) :
    Integrable (fun y => ker x y*gen.resonancePart neg y) ω := by
  apply (integrable_const (gen.staticJ x*gen.staticYBound (t:ℂ))).mono'
  · exact ((gen.staticJ_meas.comp (measurable_const.max measurable_id)).mul
      (gen.resonancePart_meas neg)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (gen.staticJ_nonneg _) (gen.resonancePart_nonneg _ _))]
      exact mul_le_mul (gen.staticJ_antitone (le_max_left _ _)) (gen.resonancePart_bound _ _)
        (gen.resonancePart_nonneg _ _) (gen.staticJ_nonneg _)

def resonancePartIntegral (neg : Bool) (x : ℝ) : ℝ :=
  ∫ y, ker x y*gen.resonancePart neg y ∂ω

theorem resonancePartIntegral_nonneg (neg : Bool) (x : ℝ) :
    0 ≤ gen.resonancePartIntegral neg x :=
  integral_nonneg fun y => mul_nonneg (gen.staticJ_nonneg (max x y)) (gen.resonancePart_nonneg neg y)

theorem resonancePartIntegral_pos_iff (neg : Bool) (x : ℝ) :
    0 < gen.resonancePartIntegral neg x ↔ 0 < ω (Function.support (gen.resonancePart neg)) := by
  rw [resonancePartIntegral,integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y => mul_nonneg (gen.staticJ_nonneg (max x y)) (gen.resonancePart_nonneg neg y))
    (gen.resonancePart_kernel_integrable neg x)]
  have he : Function.support (fun y => ker x y*gen.resonancePart neg y) = Function.support (gen.resonancePart neg) := by
    ext y
    simp [Function.support,(gen.staticJ_pos (max x y)).ne']
  rw [he]

theorem critical_real_kernel (x : ℝ) :
    Y x = t*(gen.resonancePartIntegral false x-gen.resonancePartIntegral true x) := by
  have he := gen.staticY_kernel_equation (t:ℂ) x
  rw [gen.staticCritical_zero,zero_add] at he
  have hr := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hre : (∫ y, ((ker x y:ℂ)*gen.staticY (t:ℂ) y).re ∂ω) =
      (∫ y, (ker x y:ℂ)*gen.staticY (t:ℂ) y ∂ω).re := integral_re (gen.staticJmaxY_integrable (t:ℂ) x)
  rw [← hre] at hr
  change Y x = t * (∫ y, ((ker x y:ℂ)*gen.staticY (t:ℂ) y).re ∂ω) at hr
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have h : (∫ y, ker x y*Y y ∂ω) =
      gen.resonancePartIntegral false x-gen.resonancePartIntegral true x := by
    rw [resonancePartIntegral,resonancePartIntegral,← integral_sub
      (gen.resonancePart_kernel_integrable false x) (gen.resonancePart_kernel_integrable true x)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change ker x y*Y y = ker x y*gen.resonancePart false y-ker x y*gen.resonancePart true y
      rw [gen.resonancePart_decomp y,mul_sub]
  change Y x = t * (∫ y, ker x y*Y y ∂ω) at hr
  rw [h] at hr
  exact hr

theorem critical_positive_part_integral (x : ℝ) : 0 < gen.resonancePartIntegral false x := by
  have h := gen.critical_real_kernel 0
  simp only [staticYReal,gen.staticY_at_zero,Complex.one_re] at h
  have hn := gen.resonancePartIntegral_nonneg true 0
  have hp := gen.staticCritical_pos
  have h0 : 0 < gen.resonancePartIntegral false 0 := by
    by_contra hh
    push_neg at hh
    have he : t*(gen.resonancePartIntegral false 0-gen.resonancePartIntegral true 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    linarith
  exact (gen.resonancePartIntegral_pos_iff false x).2 ((gen.resonancePartIntegral_pos_iff false 0).1 h0)

theorem resonancePart_kernel_vector (neg : Bool) :
    (fun x => gen.staticOp (gen.resonancePartVector neg) x) =ᵐ[ω]
      fun x => (gen.resonancePartIntegral neg x:ℂ) := by
  filter_upwards [gen.staticOp_kernel (gen.resonancePartVector neg)] with x hx
  rw [hx,resonancePartIntegral,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [gen.resonancePartVector_ae neg] with y hy
  rw [hy,Complex.ofReal_mul]

theorem staticMassMeasure_ne_zero : gen.staticMassMeasure ≠ 0 := by
  intro h
  have hn := gen.staticMass_interval_nonzero 0 1 le_rfl zero_lt_one
  rw [h] at hn
  exact hn (by simp)

theorem ltwo_strict_norm {f g : H} (c : ℝ) (hc : 0 < c)
    (h : ∀ᵐ x ∂ω, ‖f x‖ < c*‖g x‖) : ‖f‖ < c*‖g‖ := by
  have hf : Integrable (fun x => ‖f x‖^2) ω := (Lp.memLp f).integrable_norm_pow (by decide)
  have hg : Integrable (fun x => ‖g x‖^2) ω := (Lp.memLp g).integrable_norm_pow (by decide)
  let F := fun x => c^2*‖g x‖^2-‖f x‖^2
  have hi : Integrable F ω := (hg.const_mul _).sub hf
  have hp : ∀ᵐ x ∂ω, 0 < F x := by
    filter_upwards [h] with x hx
    dsimp [F]
    nlinarith [mul_nonneg hc.le (norm_nonneg (g x)),norm_nonneg (f x),
      mul_pos (sub_pos.mpr hx) (show 0 < c*‖g x‖+‖f x‖ by linarith [norm_nonneg (f x)])]
  have hn : 0 ≤ᵐ[ω] F := hp.mono fun _ hx => hx.le
  have hi' : 0 < ∫ x, F x ∂ω := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
    letI : (ae ω).NeBot := ae_neBot.mpr gen.staticMassMeasure_ne_zero
    have hf : ∀ᵐ x ∂ω, False := by
      filter_upwards [hp,he] with x hpos hz
      exact hpos.ne' hz
    exact eventually_const.mp hf
  have he : ∫ x, F x ∂ω = c^2*‖g‖^2-‖f‖^2 := by
    dsimp [F]
    rw [integral_sub (hg.const_mul _) hf,integral_const_mul,ltwo_norm_sq,ltwo_norm_sq]
  rw [he] at hi'
  apply lt_of_not_ge
  intro hh
  nlinarith [mul_nonneg hc.le (norm_nonneg g),norm_nonneg f,
    mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ ‖f‖+c*‖g‖ by positivity)]

theorem critical_negative_part_zero_ae :
    gen.resonancePart true =ᵐ[ω] fun _ => (0:ℝ) := by
  by_contra hn
  have hs : 0 < ω (Function.support (gen.resonancePart true)) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    apply hn
    rw [Filter.EventuallyEq,ae_iff]
    exact hz
  have hneg (x : ℝ) : 0 < gen.resonancePartIntegral true x :=
    (gen.resonancePartIntegral_pos_iff true x).2 hs
  have hpoint (x : ℝ) : gen.resonancePart true x < t*gen.resonancePartIntegral true x := by
    have he := gen.critical_real_kernel x
    have hp := gen.critical_positive_part_integral x
    have ht := gen.staticCritical_pos
    unfold resonancePart
    simp only [if_true]
    apply max_lt (mul_pos ht (hneg x))
    have hh := mul_pos ht hp
    linarith
  let f := gen.resonancePartVector true
  have hstrict : ∀ᵐ x ∂ω, ‖f x‖ < t*‖gen.staticOp f x‖ := by
    filter_upwards [gen.resonancePartVector_ae true,gen.resonancePart_kernel_vector true] with x h1 h2
    dsimp [f]
    rw [h1,h2,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (gen.resonancePart_nonneg _ _),
      Real.norm_of_nonneg (gen.resonancePartIntegral_nonneg _ _)]
    exact hpoint x
  have hnorm := gen.ltwo_strict_norm t gen.staticCritical_pos hstrict
  have hu := mul_le_mul_of_nonneg_left (gen.staticOp.le_opNorm f) gen.staticCritical_pos.le
  rw [← mul_assoc,gen.staticCritical_norm_mul,one_mul] at hu
  exact (not_lt_of_ge hu) hnorm

theorem critical_negative_integral_zero (x : ℝ) : gen.resonancePartIntegral true x = 0 := by
  unfold resonancePartIntegral
  rw [← show (∫ _ : ℝ, (0:ℝ) ∂ω) = 0 from integral_zero _ _]
  apply integral_congr_ae
  filter_upwards [gen.critical_negative_part_zero_ae] with y hy
  rw [hy,mul_zero]

theorem staticCritical_Y_positive (x : ℝ) : 0 < (gen.staticY (t:ℂ) x).re := by
  change 0 < Y x
  rw [gen.critical_real_kernel,gen.critical_negative_integral_zero,sub_zero]
  exact mul_pos gen.staticCritical_pos (gen.critical_positive_part_integral x)

theorem staticCritical_Psi_positive (x : ℝ) : 0 < (gen.staticPsi (t:ℂ) x).re := by
  rw [staticPsi,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos (gen.r_pos x) (gen.staticCritical_Y_positive x)

end M15.Normalized.Generator
