import M15_V590O_ConvexIteration

noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped ENNReal Interval
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm M15.Jost522.Fredholm.Parametric

theorem first_iter_integrable (base : Profile) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun y => laplaceGap s (max y 0)*base.v y) := by
  apply base.firstMoment.mono'
  · have hcont : Continuous (laplaceGap s) :=
      continuous_primitive (fun a b => (by fun_prop : Continuous (fun u : ℝ => Real.exp (-s*u))).intervalIntegrable a b) 0
    exact ((hcont.comp (continuous_id.max continuous_const)).mul base.v_cont).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      have hgap : laplaceGap s (max y 0) ≤ max y 0 := by
        have h := gap_norm (imaginaryWave_nonneg hs) (le_max_right y 0)
        rw [gap_imaginary,Complex.norm_real,Real.norm_of_nonneg (laplaceGap_nonneg s (le_max_right y 0))] at h
        exact h
      rw [Real.norm_of_nonneg (mul_nonneg (laplaceGap_nonneg s (le_max_right y 0)) (base.v_nonneg y))]
      calc
        _ ≤ max y 0*base.v y := mul_le_mul_of_nonneg_right hgap (base.v_nonneg y)
        _ ≤ |y| *(base.v y+base.W y) := mul_le_mul (max_le (le_abs_self _) (abs_nonneg _))
            (le_add_of_nonneg_right (base.W_nonneg y)) (base.v_nonneg y) (abs_nonneg y)
        _ = _ := mul_comm _ _

theorem first_iter_identity (base : Profile) (s : ℝ) (hs : 0 ≤ s) :
    iterR 0 base s hs 1 0 = ∫ y, laplaceGap s (max y 0)*base.v y := by
  unfold iterR iterC
  rw [GeneralContour.volterraIter]
  simp only [GeneralContour.volterraIter,mul_one]
  have he := kernel_integral 0 base 0 0 (imaginaryWave s) (imaginaryWave_nonneg hs) 0 (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  have hf : (fun y => gap (imaginaryWave s) (gapDistance 0 0 y)*physicalPotential base 0 0 y) =
      fun y => ((laplaceGap s (max y 0)*base.v y:ℝ):ℂ) := by
    funext y
    rw [gap_imaginary]
    simp [gapDistance,physicalPotential]
  rw [hf]
  change RCLike.re (∫ y, ((laplaceGap s (max y 0)*base.v y:ℝ):ℂ)) = _
  calc
    _ = ∫ y, RCLike.re ((laplaceGap s (max y 0)*base.v y:ℝ):ℂ) :=
      (integral_re ((first_iter_integrable base s hs).ofReal)).symm
    _ = _ := by simp

def secondDensity (base : Profile) (s y : ℝ) :=
  (laplaceGap 0 (max y 0)-2*laplaceGap s (max y 0)+laplaceGap (2*s) (max y 0))*base.v y

theorem secondDensity_integrable (base : Profile) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (secondDensity base s) := by
  have hh := ((first_iter_integrable base 0 (by simp)).sub ((first_iter_integrable base s hs).const_mul 2)).add
    (first_iter_integrable base (2*s) (by positivity))
  apply hh.congr
  exact ae_of_all _ fun y => by unfold secondDensity; dsimp; ring

theorem secondDensity_nonneg (base : Profile) (s y : ℝ) :
    0 ≤ secondDensity base s y :=
  mul_nonneg (laplaceGap_convex_difference s (le_max_right y 0)) (base.v_nonneg y)

theorem secondDensity_integral (base : Profile) {s : ℝ} (hs : 0 ≤ s) :
    iterR 0 base 0 (by simp) 1 0-2*iterR 0 base s hs 1 0+iterR 0 base (2*s) (by positivity) 1 0 =
      ∫ y, secondDensity base s y := by
  rw [first_iter_identity,first_iter_identity,first_iter_identity]
  unfold secondDensity
  simp_rw [show ∀ y : ℝ, (laplaceGap 0 (max y 0)-2*laplaceGap s (max y 0)+laplaceGap (2*s) (max y 0))*base.v y =
      laplaceGap 0 (max y 0)*base.v y-2*(laplaceGap s (max y 0)*base.v y)+laplaceGap (2*s) (max y 0)*base.v y from fun y => by ring]
  rw [MeasureTheory.integral_add (f := fun y => laplaceGap 0 (max y 0)*base.v y-2*(laplaceGap s (max y 0)*base.v y)) ((first_iter_integrable base 0 (by simp)).sub ((first_iter_integrable base s hs).const_mul 2))
    (first_iter_integrable base (2*s) (by positivity)),
    MeasureTheory.integral_sub (first_iter_integrable base 0 (by simp)) ((first_iter_integrable base s hs).const_mul 2),
    MeasureTheory.integral_const_mul]

theorem inverse_fourth_comparison {c y : ℝ} (hc : 0 ≤ c) (hy : 1 ≤ y) :
    c/16/y^4 ≤ c/(1+y)^4 := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have h : (1+y)^4 ≤ (2*y)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at h
  norm_num at h
  rw [div_div]
  exact div_le_div_of_nonneg_left hc (by positivity) h

theorem Eulerian_second_density_lower (g : M15.Normalized.Generator)
    (htail : ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 ≤ y → c/(1+y)^4 ≤ g.v y) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1/2 →
      C*s^2*Real.log (1/(2*s)) ≤ ∫ y, secondDensity g.scatteringProfile s y := by
  obtain ⟨c,hc,hv⟩ := htail
  let C := c/96
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun s hs hs1 => ?_⟩
  let b := 1/(2*s)
  have hb : 1 ≤ b := (le_div_iff₀ (by positivity : 0 < 2*s)).mpr (by linarith)
  have hpt (y : ℝ) (hy : y ∈ Ioc 1 b) :
      C*s^2/y ≤ secondDensity g.scatteringProfile s y := by
    have hy0 : 0 < y := zero_lt_one.trans hy.1
    have hsy : s*y ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left hy.2 hs.le
      have h : s*b=1/2 := by dsimp [b]; field_simp; ring
      linarith
    have hvg : c/16/y^4 ≤ g.v y :=
      (inverse_fourth_comparison hc.le hy.1.le).trans (hv y hy0.le)
    unfold secondDensity
    rw [max_eq_left hy0.le]
    change _ ≤ _*g.v y
    have hgap := laplaceGap_second_lower hs.le hy0.le hsy
    calc
      _ = (s^2*y^3/6)*(c/16/y^4) := by dsimp [C]; field_simp; ring
      _ ≤ _ := mul_le_mul hgap hvg (by positivity) (laplaceGap_convex_difference s hy0.le)
  have hbase : IntegrableOn (fun y : ℝ => C*s^2/y) (Ioc 1 b) := by
    have hcont : ContinuousOn (fun y : ℝ => C*s^2/y) (Icc 1 b) :=
      continuousOn_const.div continuousOn_id (fun y hy => ne_of_gt (zero_lt_one.trans_le hy.1))
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono := integral_mono_ae hbase (secondDensity_integrable _ hs.le).integrableOn
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy; exact hpt y hy)
  have he : (∫ y in Ioc (1:ℝ) b, C*s^2/y) = C*s^2*Real.log b := by
    rw [← intervalIntegral.integral_of_le hb]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hb),div_one]
  rw [← he]
  apply hmono.trans
  exact setIntegral_le_integral (secondDensity_integrable _ hs.le)
    (ae_of_all _ (secondDensity_nonneg _ s))

end M15.Threshold
