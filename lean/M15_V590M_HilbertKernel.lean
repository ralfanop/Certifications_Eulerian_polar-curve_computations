import M15_Jost540_BoundedKernel
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import M15_V590L_CompactAnalytic

noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate
namespace M15.Jost522.Fredholm

abbrev BKernel := BoundedContinuousFunction (ℝ × ℝ) ℂ

def BKernel.asBounded (F : BKernel) : BoundedKernel where
  k x y := F (x,y)
  measurable_k := F.continuous.stronglyMeasurable
  bound := ‖F‖
  bound_nonneg := norm_nonneg _
  norm_le x y := F.norm_coe_le_norm (x,y)

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def BKernel.op (F : BKernel) : Ltwo μ →L[ℂ] Ltwo μ := F.asBounded.op μ

theorem BKernel.op_ae (F : BKernel) (f : Ltwo μ) :
    (fun x => F.op μ f x) =ᵐ[μ] fun x => ∫ y, F (x,y)*f y ∂μ :=
  (F.asBounded.toL2 μ).operator_ae f

theorem BKernel.integrable_row_mul (F : BKernel) (f : Ltwo μ) (x : ℝ) :
    Integrable (fun y => F (x,y)*f y) μ := by
  apply ((Lp.memLp f).integrable (by norm_num)).norm.const_mul ‖F‖ |>.mono'
  · exact ((F.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
      (Lp.stronglyMeasurable f)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (norm_nonneg _)

theorem BKernel.op_add (F G : BKernel) : (F+G).op μ = F.op μ+G.op μ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(F+G).op_ae μ f,F.op_ae μ f,G.op_ae μ f,Lp.coeFn_add (F.op μ f) (G.op μ f)] with x hFG hF hG hsum
  change (F+G).op μ f x = (F.op μ f+G.op μ f) x
  rw [hFG,hsum]
  simp only [Pi.add_apply,hF,hG,BoundedContinuousFunction.add_apply,add_mul]
  exact integral_add (F.integrable_row_mul μ f x) (G.integrable_row_mul μ f x)

theorem BKernel.op_smul (z : ℂ) (F : BKernel) : (z • F).op μ = z • F.op μ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(z • F).op_ae μ f,F.op_ae μ f,Lp.coeFn_smul z (F.op μ f)] with x hz hF hsmul
  change (z • F).op μ f x = (z • F.op μ f) x
  rw [hz,hsmul]
  simp only [Pi.smul_apply,hF,BoundedContinuousFunction.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem BKernel.mass_bound (F : BKernel) :
    (F.asBounded.toL2 μ).massNorm ≤ μ.real univ * ‖F‖ := by
  let K := F.asBounded.toL2 μ
  have hrow (x : ℝ) : ‖K.row x‖ ≤ Real.sqrt (μ.real univ)*‖F‖ := by
    have hr := row_norm_sq (f:=fun y => conj (K.k x y)) (K.row_mem x)
    change ‖K.row x‖^2 = _ at hr
    have he : (∫ y, ‖K.k x y‖^2 ∂μ) ≤ μ.real univ*‖F‖^2 := by
      rw [← smul_eq_mul,← integral_const]
      apply integral_mono
      · exact ((K.row_mem x).integrable_norm_pow (p:=2) (by decide)).congr
          (ae_of_all _ fun y => by simp)
      · exact integrable_const _
      · exact fun y => pow_le_pow_left₀ (norm_nonneg _) (F.norm_coe_le_norm _) 2
    rw [show (∫ y, ‖conj (K.k x y)‖^2 ∂μ) = ∫ y, ‖K.k x y‖^2 ∂μ by simp] at hr
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg),hr]
    exact he
  have hmass : K.massNorm^2 ≤ (μ.real univ * ‖F‖)^2 := by
    have hm := (Complex.ofRealCLM.comp_memLp' K.mass_mem)
    have hnorm := row_norm_sq hm
    rw [Lp.norm_toLp] at hnorm
    have he : eLpNorm (fun x => (‖K.row x‖:ℂ)) 2 μ = eLpNorm (fun x => ‖K.row x‖) 2 μ :=
      eLpNorm_congr_norm_ae (ae_of_all _ fun x => by simp)
    change (eLpNorm (fun x => (‖K.row x‖:ℂ)) 2 μ).toReal^2 = _ at hnorm
    rw [he] at hnorm
    change K.massNorm^2 = _ at hnorm
    rw [hnorm]
    change (∫ x, ‖(‖K.row x‖:ℂ)‖^2 ∂μ) ≤ _
    simp_rw [Complex.norm_real]
    have hInt := K.mass_mem.integrable_norm_pow (p:=2) (by decide)
    have h := integral_mono hInt (integrable_const ((Real.sqrt (μ.real univ)*‖F‖)^2)) (fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hrow x) 2)
    refine h.trans_eq ?_
    rw [integral_const,smul_eq_mul,mul_pow,Real.sq_sqrt (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)]
    ring
  exact (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mp hmass

theorem BKernel.op_bound (F : BKernel) : ‖F.op μ‖ ≤ μ.real univ * ‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
  intro f
  exact ((F.asBounded.toL2 μ).mapL_bound f).trans
    (mul_le_mul_of_nonneg_right (F.mass_bound μ) (norm_nonneg _))

def BKernel.opCLM : BKernel →L[ℂ] (Ltwo μ →L[ℂ] Ltwo μ) :=
  LinearMap.mkContinuous
    { toFun := BKernel.op μ
      map_add' := BKernel.op_add μ
      map_smul' := BKernel.op_smul μ }
    (μ.real univ) (BKernel.op_bound μ)

theorem BKernel.opCLM_apply (F : BKernel) : BKernel.opCLM μ F = F.op μ := rfl

theorem BKernel.opCLM_analytic {F : ℂ → BKernel} {D : Set ℂ}
    (h : AnalyticOnNhd ℂ F D) : AnalyticOnNhd ℂ (fun q => BKernel.opCLM μ (F q)) D := by
  intro q hq
  exact ((BKernel.opCLM μ).analyticAt (F q)).comp (h q hq)

end M15.Jost522.Fredholm
