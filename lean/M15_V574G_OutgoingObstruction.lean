import M15_V574G_PolynomialTail

/-! Concrete failure of the outgoing real-coordinate weighted operator
below the real axis. The obstruction is not a statement ruling out a
different analytic continuation, e.g. by complex spatial deformation. -/
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave
open M15.Jost522.Fredholm.Parametric (couplingWeight)
variable (g : Generator)
local notation "P" => g.scatteringProfile
local notation "ν" => g.scatteringProfile.measure

theorem no_exponential_moment_tail (b : ℝ) (hb : 0 < b) (L : ℝ) :
    ¬ IntegrableOn (fun x : ℝ => Real.exp (b*x)) (Ici L) ν := by
  intro h
  have hl : IntegrableOn (fun x : ℝ => Real.exp (b*x)) (Iio L) ν := by
    apply (integrable_const (Real.exp (b*L))).mono'
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=ν) measurableSet_Iio] with x hx
      change ‖Real.exp (b*x)‖ ≤ _
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hb.le)
  have hu := h.union hl
  rw [union_comm, Iio_union_Ici,integrableOn_univ] at hu
  exact g.no_exponential_moment b hb hu

theorem outgoingRaw_row_not_integrable (q : ℂ) (hq : q ∈ lowerHalf) (x : ℝ) :
    ¬ Integrable (outgoingRaw q x) ν := by
  intro hi
  let b := -q.im
  have hb : 0 < b := neg_pos.mpr hq
  have hq0 := lowerHalf_nonzero hq
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h := hi.norm.const_mul ((2*‖q‖)*Real.exp (b*x))
  apply g.no_exponential_moment b hb
  apply h.mono' (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  exact ae_of_all _ fun y => by
    change ‖Real.exp (b*y)‖ ≤ (2*‖q‖)*Real.exp (b*x)*‖outgoingRaw q x y‖
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),outgoingRaw_norm_exact]
    have he : (2*‖q‖)*Real.exp (b*x)*((1/(2*‖q‖))*Real.exp (-q.im*|x-y|)) =
        Real.exp (b*(x+|x-y|)) := by
      rw [mul_add,Real.exp_add]
      dsimp [b]
      field_simp
      ring
    rw [he]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (x-y)]) hb.le

theorem profile_total_weight (x : ℝ) : couplingWeight P 1 (-1) x = 1 := by
  unfold couplingWeight Profile.mv Profile.mw
  have hn : g.scatteringProfile.density x ≠ 0 := (g.scatteringProfile.density_pos x).ne'
  push_cast
  norm_num
  have he : ((g.scatteringProfile.v x:ℂ)+(g.scatteringProfile.W x:ℂ)) = (g.scatteringProfile.density x:ℂ) := by rw [Profile.density,Complex.ofReal_add]
  rw [← add_div,he]
  exact div_self (by exact_mod_cast hn)

theorem profile_interval_mass_pos : 0 < g.scatteringProfile.measure.real (Icc 0 1) := by
  have hn : ν (Icc 0 1) ≠ 0 := by
    intro h
    rw [Profile.measure,withDensity_apply_eq_zero g.scatteringProfile.density_meas.ennreal_ofReal] at h
    have he : {x : ℝ | ENNReal.ofReal (g.scatteringProfile.density x) ≠ 0} = univ := by
      ext x
      simp [ENNReal.ofReal_ne_zero_iff,show 0 < g.scatteringProfile.density x from g.scatteringProfile.density_pos x]
    rw [he,univ_inter,Real.volume_Icc] at h
    norm_num at h
  exact ENNReal.toReal_pos hn (measure_ne_top _ _)

def compactSource (q : ℂ) : ℝ → ℂ := (Icc 0 1).indicator (fun y => Complex.exp (Complex.I*q*(y:ℂ)))

theorem compactSource_meas (q : ℂ) : StronglyMeasurable (compactSource q) := by
  unfold compactSource
  have h : Continuous (fun y : ℝ => Complex.exp (Complex.I*q*(y:ℂ))) := by fun_prop
  exact h.stronglyMeasurable.indicator measurableSet_Icc

theorem compactSource_bound (q : ℂ) (hq : q ∈ lowerHalf) (y : ℝ) :
    ‖compactSource q y‖ ≤ Real.exp (-q.im) := by
  by_cases hy : y ∈ Icc (0:ℝ) 1
  · rw [compactSource,indicator_of_mem hy,phase_norm_all]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hy.2 (neg_pos.mpr hq).le])
  · rw [compactSource,indicator_of_not_mem hy,norm_zero]
    exact Real.exp_nonneg _

theorem compactSource_L2 (q : ℂ) (hq : q ∈ lowerHalf) :
    MemLp (compactSource q) 2 ν :=
  MemLp.of_bound (compactSource_meas q).aestronglyMeasurable _ (ae_of_all _ (compactSource_bound q hq))

def compactAction (q : ℂ) (x : ℝ) : ℂ :=
    ∫ y, outgoingRaw q x y * couplingWeight P 1 (-1) y * compactSource q y ∂ν

theorem compactAction_exact (q : ℂ) (x : ℝ) (hx : 1 ≤ x) :
    g.compactAction q x = (Complex.I/(2*q))*Complex.exp (Complex.I*q*(x:ℂ))*(g.scatteringProfile.measure.real (Icc 0 1):ℂ) := by
  unfold compactAction
  simp_rw [g.profile_total_weight,mul_one,compactSource,← indicator_mul_right]
  rw [integral_indicator measurableSet_Icc]
  have h : ∀ y ∈ Icc (0:ℝ) 1, outgoingRaw q x y * Complex.exp (Complex.I*q*(y:ℂ)) =
      (Complex.I/(2*q))*Complex.exp (Complex.I*q*(x:ℂ)) := by
    intro y hy
    rw [outgoingRaw,abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hx)),mul_assoc,← Complex.exp_add]
    push_cast
    congr 3
    ring
  rw [setIntegral_congr_fun measurableSet_Icc h,integral_const,Complex.real_smul]
  simp only [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  ring

theorem compactAction_not_integrable (q : ℂ) (hq : q ∈ lowerHalf) :
    ¬ Integrable (g.compactAction q) ν := by
  intro hi
  let b := -q.im
  have hb : 0 < b := neg_pos.mpr hq
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr (lowerHalf_nonzero hq)
  let c := (1/(2*‖q‖))*g.scatteringProfile.measure.real (Icc 0 1)
  have hc : 0 < c := mul_pos (by positivity) g.profile_interval_mass_pos
  apply g.no_exponential_moment_tail b hb 1
  have h := (hi.norm.const_mul c⁻¹).integrableOn (s:=Ici (1:ℝ))
  apply h.mono' (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=ν) measurableSet_Ici] with x hx
  change ‖Real.exp (b*x)‖ ≤ c⁻¹*‖g.compactAction q x‖
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),g.compactAction_exact q x hx,norm_mul,norm_mul,norm_div,norm_mul,
    Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num,phase_norm_all,Complex.norm_real,
    Real.norm_of_nonneg g.profile_interval_mass_pos.le]
  have he : (1/(2*‖q‖))*Real.exp (-q.im*x)*g.scatteringProfile.measure.real (Icc 0 1) = c*Real.exp (b*x) := by
    dsimp [c,b]
    ring
  rw [he,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

theorem compactAction_not_L2 (q : ℂ) (hq : q ∈ lowerHalf) :
    ¬ MemLp (g.compactAction q) 2 ν := by
  intro h
  exact g.compactAction_not_integrable q hq (h.integrable (by norm_num))

theorem no_weighted_outgoing_operator (q : ℂ) (hq : q ∈ lowerHalf) :
    ¬ ∃ A : Ltwo ν →L[ℂ] Ltwo ν, ∀ f : Ltwo ν,
        (fun x => A f x) =ᵐ[ν] fun x => ∫ y, outgoingRaw q x y*couplingWeight P 1 (-1) y*f y ∂ν := by
  rintro ⟨A,hA⟩
  let h := g.compactSource_L2 q hq
  let f := h.toLp (compactSource q)
  have he : (fun x => A f x) =ᵐ[ν] g.compactAction q := by
    filter_upwards [hA f] with x hx
    rw [hx,compactAction]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with y hy
    rw [show f y = compactSource q y from hy]
  exact g.compactAction_not_L2 q hq ((memLp_congr_ae he).mp (Lp.memLp (A f)))

end M15.Normalized.Generator
