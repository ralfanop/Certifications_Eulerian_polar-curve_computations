import M15_V574C_StaticMassFinite
import M15_V574C_StaticResponse
import M15_Jost540_RankJacobi
import M15_Jost540_TriangularTrace

/-! Rank-one minus causal Volterra decomposition of the static integral
operator on its actual Hilbert space, with all positive power traces of
the Volterra part proved to vanish. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]
open M15.Fredholm
local notation "ω" => gen.staticMassMeasure
local notation "H" => Ltwo ω
local notation "Op" => H →L[ℂ] H

def staticJBound : ℝ := gen.staticBaseMeasure.real univ

omit [IsFiniteMeasure gen.staticMassMeasure] in
theorem staticJBound_nonneg : 0 ≤ gen.staticJBound := ENNReal.toReal_nonneg

omit [IsFiniteMeasure gen.staticMassMeasure] in
theorem staticJ_le_bound (y : ℝ) : gen.staticJ y ≤ gen.staticJBound :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

def staticOne : H := (memLp_const (1:ℂ)).toLp (fun _ => 1)

def staticJ_mem : MemLp (fun x => (gen.staticJ x:ℂ)) 2 ω :=
  MemLp.of_bound (Complex.continuous_ofReal.comp_stronglyMeasurable gen.staticJ_meas.stronglyMeasurable).aestronglyMeasurable
    gen.staticJBound (ae_of_all _ fun x => by rw [Complex.norm_real,Real.norm_of_nonneg (gen.staticJ_nonneg x)]; exact gen.staticJ_le_bound x)

def staticJVector : H := gen.staticJ_mem.toLp _

def staticFunctional : H →L[ℂ] ℂ := innerSL ℂ gen.staticJVector

theorem staticFunctional_integral (f : H) : gen.staticFunctional f = ∫ y, (gen.staticJ y:ℂ)*f y ∂ω := by
  unfold staticFunctional
  rw [innerSL_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gen.staticJ_mem.coeFn_toLp] with y hy
  rw [RCLike.inner_apply]
  change f y*conj (gen.staticJVector y) = _
  rw [show gen.staticJVector y = (gen.staticJ y:ℂ) from hy,Complex.conj_ofReal,mul_comm]

def staticRank : Op := updateRank gen.staticOne gen.staticFunctional

def staticVolterraKernel : BoundedKernel where
  k x y := (gen.staticGap x y:ℂ)
  measurable_k := Complex.continuous_ofReal.comp_stronglyMeasurable gen.staticGap_meas.stronglyMeasurable
  bound := gen.staticJBound
  bound_nonneg := gen.staticJBound_nonneg
  norm_le x y := by
    rw [Complex.norm_real,Real.norm_of_nonneg (gen.staticGap_nonneg x y)]
    exact (gen.staticGap_le _ _).trans (gen.staticJ_le_bound y)

def staticVolterraOp : Op := gen.staticVolterraKernel.op ω

theorem staticVolterraOp_ae (f : H) :
    (fun x => gen.staticVolterraOp f x) =ᵐ[ω] fun x => ∫ y, (gen.staticGap x y:ℂ)*f y ∂ω :=
  (gen.staticVolterraKernel.toL2 ω).operator_ae f

theorem staticRank_ae (f : H) : (fun x => gen.staticRank f x) =ᵐ[ω] fun _ => gen.staticFunctional f := by
  change (fun x => ((gen.staticFunctional).smulRight gen.staticOne) f x) =ᵐ[ω] _
  simp only [smulRight_apply]
  filter_upwards [Lp.coeFn_smul (gen.staticFunctional f) gen.staticOne,
    (show (fun x => gen.staticOne x) =ᵐ[ω] fun _ => 1 from MemLp.coeFn_toLp _)] with x h1 h2
  rw [h1]
  simp [h2]

theorem staticVolterra_rank_difference : gen.staticVolterraOp = gen.staticRank-gen.staticOp := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [gen.staticVolterraOp_ae f,gen.staticRank_ae f,gen.staticOp_kernel f,
    Lp.coeFn_sub (gen.staticRank f) (gen.staticOp f)] with x hv hr hk hs
  rw [hv,sub_apply] at *
  rw [hs]
  change (∫ y, (gen.staticGap x y:ℂ)*f y ∂ω) = gen.staticRank f x-gen.staticOp f x
  rw [hr,hk,gen.staticFunctional_integral]
  have h1 : Integrable (fun y => (gen.staticJ y:ℂ)*f y) ω := by
    have hf : Integrable (fun y => f y) ω := (Lp.memLp f).integrable (by norm_num)
    apply (hf.norm.const_mul gen.staticJBound).mono'
    · exact ((Complex.continuous_ofReal.comp_stronglyMeasurable gen.staticJ_meas.stronglyMeasurable).mul
          (Lp.stronglyMeasurable f)).aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.staticJ_nonneg _)]
        exact mul_le_mul_of_nonneg_right (gen.staticJ_le_bound _) (norm_nonneg _)
  have h2 : Integrable (fun y => (gen.staticJ (max x y):ℂ)*f y) ω := by
    have hf : Integrable (fun y => f y) ω := (Lp.memLp f).integrable (by norm_num)
    apply (hf.norm.const_mul gen.staticJBound).mono'
    · exact ((Complex.continuous_ofReal.comp_stronglyMeasurable
        ((gen.staticJ_meas.comp (measurable_const.max measurable_id)).stronglyMeasurable)).mul
          (Lp.stronglyMeasurable f)).aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.staticJ_nonneg _)]
        exact mul_le_mul_of_nonneg_right (gen.staticJ_le_bound _) (norm_nonneg _)
  rw [← integral_sub h1 h2]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by unfold staticGap; push_cast; ring

theorem staticVolterra_nuclear : Nuclear gen.staticVolterraOp := by
  rw [gen.staticVolterra_rank_difference,sub_eq_add_neg,← neg_one_mul gen.staticOp]
  exact (updateRank_nuclear gen.staticOne gen.staticFunctional).add' (gen.staticOp_nuclear.left _)

theorem staticRank_trace {ι : Type*} (e : HilbertBasis ι ℂ H) : tr e gen.staticRank = (gen.staticTraceMass:ℂ) := by
  rw [staticRank,updateRank_trace,gen.staticFunctional_integral,staticTraceMass,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(show (fun x => gen.staticOne x) =ᵐ[ω] fun _ => 1 from MemLp.coeFn_toLp _)] with y hy
  rw [hy,mul_one]

theorem staticVolterra_trace_zero {ι : Type*} (e : HilbertBasis ι ℂ H) : tr e gen.staticVolterraOp = 0 := by
  have hRN : Nuclear gen.staticRank := updateRank_nuclear gen.staticOne gen.staticFunctional
  rw [gen.staticVolterra_rank_difference,trace_sub_eq e gen.staticRank gen.staticOp hRN
    gen.staticOp_nuclear,gen.staticRank_trace,gen.staticOp_trace,staticTraceMass,sub_self]

theorem staticVolterra_higher_traces {ι : Type*} (e : HilbertBasis ι ℂ H) (n : ℕ) :
    tr e (gen.staticVolterraOp^(n+2)) = 0 := by
  unfold tr staticVolterraOp
  rw [gen.staticVolterraKernel.trace_power_ge_two ω e]
  have hz (x : ℝ) : (gen.staticVolterraKernel.positivePower ω (n+1)).k x x = 0 :=
    M15.Jost522.Fredholm.Eulerian.lower_power_zero gen.staticVolterraKernel ω (fun x y h => by change (gen.staticGap x y:ℂ) = 0; rw [gen.staticGap_zero h,Complex.ofReal_zero]) _ _ _ le_rfl
  simp_rw [hz,integral_zero]

theorem staticVolterra_all_traces {ι : Type*} (e : HilbertBasis ι ℂ H) (n : ℕ) :
    tr e (gen.staticVolterraOp^(n+1)) = 0 := by
  cases n with
  | zero => simpa using gen.staticVolterra_trace_zero e
  | succ n => exact gen.staticVolterra_higher_traces e n

end M15.Normalized.Generator
