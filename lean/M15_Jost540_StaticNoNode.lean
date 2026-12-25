import M15_Jost540_StaticThreshold

/-! Positivity of the first static resonance by the positive integral
kernel and the variational norm, not by numerical sampling. -/
noncomputable section
set_option maxHeartbeats 2200000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm
local notation "ω" => staticMassMeasure
local notation "H" => Ltwo ω
local notation "t" => staticCritical
def staticYReal (x : ℝ) : ℝ := (staticY (t:ℂ) x).re
local notation "Y" => staticYReal
local notation "ker" => fun x y => staticJ (max x y)

def resonancePart (neg : Bool) (x : ℝ) : ℝ :=
  max 0 (if neg then -Y x else Y x)

theorem resonancePart_nonneg (neg : Bool) (x : ℝ) : 0 ≤ resonancePart neg x := le_max_left _ _

theorem resonancePart_bound (neg : Bool) (x : ℝ) :
    resonancePart neg x ≤ staticYBound (t:ℂ) := by
  have hy := (Complex.abs_re_le_norm _).trans (staticY_bound (t:ℂ) x)
  unfold resonancePart staticYReal
  split
  · exact max_le (staticYBound_nonneg _) (by linarith [(abs_le.mp hy).1])
  · exact max_le (staticYBound_nonneg _) (abs_le.mp hy).2

theorem resonancePart_meas (neg : Bool) : Measurable (resonancePart neg) := by
  have h := Complex.continuous_re.measurable.comp (staticY_meas (t:ℂ)).measurable
  cases neg
  · exact measurable_const.max h
  · exact measurable_const.max h.neg

theorem resonancePart_mem (neg : Bool) : MemLp (fun x => (resonancePart neg x:ℂ)) 2 ω := by
  apply MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp (resonancePart_meas neg)).aestronglyMeasurable
    (staticYBound (t:ℂ))
  exact ae_of_all _ fun x => by
    change ‖(resonancePart neg x:ℂ)‖ ≤ staticYBound (t:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg (resonancePart_nonneg _ _)]
    exact resonancePart_bound _ _

def resonancePartVector (neg : Bool) : H := (resonancePart_mem neg).toLp _

theorem resonancePartVector_ae (neg : Bool) :
    (fun x => resonancePartVector neg x) =ᵐ[ω] fun x => (resonancePart neg x:ℂ) :=
  (resonancePart_mem neg).coeFn_toLp

theorem resonancePart_decomp (x : ℝ) :
    Y x = resonancePart false x-resonancePart true x := by
  unfold resonancePart
  simp only [Bool.false_eq_true,if_false,if_true]
  by_cases h : 0 ≤ Y x
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
  · have hn := le_of_not_ge h
    rw [max_eq_left hn,max_eq_right (neg_nonneg.mpr hn)]
    ring

theorem resonancePart_kernel_integrable (neg : Bool) (x : ℝ) :
    Integrable (fun y => ker x y*resonancePart neg y) ω := by
  apply (integrable_const (staticJ x*staticYBound (t:ℂ))).mono'
  · exact ((staticJ_meas.comp (measurable_const.max measurable_id)).mul
      (resonancePart_meas neg)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (staticJ_nonneg _) (resonancePart_nonneg _ _))]
      exact mul_le_mul (staticJ_antitone (le_max_left _ _)) (resonancePart_bound _ _)
        (resonancePart_nonneg _ _) (staticJ_nonneg _)

def resonancePartIntegral (neg : Bool) (x : ℝ) : ℝ :=
  ∫ y, ker x y*resonancePart neg y ∂ω

theorem resonancePartIntegral_nonneg (neg : Bool) (x : ℝ) :
    0 ≤ resonancePartIntegral neg x :=
  integral_nonneg fun y => mul_nonneg (staticJ_nonneg (max x y)) (resonancePart_nonneg neg y)

theorem resonancePartIntegral_pos_iff (neg : Bool) (x : ℝ) :
    0 < resonancePartIntegral neg x ↔ 0 < ω (Function.support (resonancePart neg)) := by
  rw [resonancePartIntegral,integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y => mul_nonneg (staticJ_nonneg (max x y)) (resonancePart_nonneg neg y))
    (resonancePart_kernel_integrable neg x)]
  have he : Function.support (fun y => ker x y*resonancePart neg y) = Function.support (resonancePart neg) := by
    ext y
    simp [Function.support,(staticJ_pos (max x y)).ne']
  rw [he]

theorem critical_real_kernel (x : ℝ) :
    Y x = t*(resonancePartIntegral false x-resonancePartIntegral true x) := by
  have he := staticY_kernel_equation (t:ℂ) x
  rw [staticCritical_zero,zero_add] at he
  have hr := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hre : (∫ y, ((ker x y:ℂ)*staticY (t:ℂ) y).re ∂ω) =
      (∫ y, (ker x y:ℂ)*staticY (t:ℂ) y ∂ω).re := integral_re (staticJmaxY_integrable (t:ℂ) x)
  rw [← hre] at hr
  change Y x = t * (∫ y, ((ker x y:ℂ)*staticY (t:ℂ) y).re ∂ω) at hr
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have h : (∫ y, ker x y*Y y ∂ω) =
      resonancePartIntegral false x-resonancePartIntegral true x := by
    rw [resonancePartIntegral,resonancePartIntegral,← integral_sub
      (resonancePart_kernel_integrable false x) (resonancePart_kernel_integrable true x)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change ker x y*Y y = ker x y*resonancePart false y-ker x y*resonancePart true y
      rw [resonancePart_decomp y,mul_sub]
  change Y x = t * (∫ y, ker x y*Y y ∂ω) at hr
  rw [h] at hr
  exact hr

theorem critical_positive_part_integral (x : ℝ) : 0 < resonancePartIntegral false x := by
  have h := critical_real_kernel 0
  simp only [staticYReal,staticY_at_zero,Complex.one_re] at h
  have hn := resonancePartIntegral_nonneg true 0
  have hp := staticCritical_pos
  have h0 : 0 < resonancePartIntegral false 0 := by
    by_contra hh
    push_neg at hh
    have he : t*(resonancePartIntegral false 0-resonancePartIntegral true 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    linarith
  exact (resonancePartIntegral_pos_iff false x).2 ((resonancePartIntegral_pos_iff false 0).1 h0)

theorem resonancePart_kernel_vector (neg : Bool) :
    (fun x => staticOp (resonancePartVector neg) x) =ᵐ[ω]
      fun x => (resonancePartIntegral neg x:ℂ) := by
  filter_upwards [staticOp_kernel (resonancePartVector neg)] with x hx
  rw [hx,resonancePartIntegral,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [resonancePartVector_ae neg] with y hy
  rw [hy,Complex.ofReal_mul]

theorem staticMassMeasure_ne_zero : staticMassMeasure ≠ 0 := by
  intro h
  have hn := staticMass_interval_nonzero 0 1 le_rfl zero_lt_one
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
    letI : (ae ω).NeBot := ae_neBot.mpr staticMassMeasure_ne_zero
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
    resonancePart true =ᵐ[ω] fun _ => (0:ℝ) := by
  by_contra hn
  have hs : 0 < ω (Function.support (resonancePart true)) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    apply hn
    rw [Filter.EventuallyEq,ae_iff]
    exact hz
  have hneg (x : ℝ) : 0 < resonancePartIntegral true x :=
    (resonancePartIntegral_pos_iff true x).2 hs
  have hpoint (x : ℝ) : resonancePart true x < t*resonancePartIntegral true x := by
    have he := critical_real_kernel x
    have hp := critical_positive_part_integral x
    have ht := staticCritical_pos
    unfold resonancePart
    simp only [if_true]
    apply max_lt (mul_pos ht (hneg x))
    have hh := mul_pos ht hp
    linarith
  let f := resonancePartVector true
  have hstrict : ∀ᵐ x ∂ω, ‖f x‖ < t*‖staticOp f x‖ := by
    filter_upwards [resonancePartVector_ae true,resonancePart_kernel_vector true] with x h1 h2
    dsimp [f]
    rw [h1,h2,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (resonancePart_nonneg _ _),
      Real.norm_of_nonneg (resonancePartIntegral_nonneg _ _)]
    exact hpoint x
  have hnorm := ltwo_strict_norm t staticCritical_pos hstrict
  have hu := mul_le_mul_of_nonneg_left (staticOp.le_opNorm f) staticCritical_pos.le
  rw [← mul_assoc,staticCritical_norm_mul,one_mul] at hu
  exact (not_lt_of_ge hu) hnorm

theorem critical_negative_integral_zero (x : ℝ) : resonancePartIntegral true x = 0 := by
  unfold resonancePartIntegral
  rw [← show (∫ _ : ℝ, (0:ℝ) ∂ω) = 0 from integral_zero _ _]
  apply integral_congr_ae
  filter_upwards [critical_negative_part_zero_ae] with y hy
  rw [hy,mul_zero]

theorem staticCritical_Y_positive (x : ℝ) : 0 < (staticY (t:ℂ) x).re := by
  change 0 < Y x
  rw [critical_real_kernel,critical_negative_integral_zero,sub_zero]
  exact mul_pos staticCritical_pos (critical_positive_part_integral x)

theorem staticCritical_Psi_positive (x : ℝ) : 0 < (staticPsi (t:ℂ) x).re := by
  rw [staticPsi,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos (r_pos x) (staticCritical_Y_positive x)

end M15.Jost522.Fredholm.Eulerian
