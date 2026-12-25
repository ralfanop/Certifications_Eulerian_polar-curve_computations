import M15_Jost540_StaticMassFinite
import M15_Jost540_StaticResponse
import M15_Jost540_RankJacobi
import M15_Jost540_TriangularTrace

/-! Rank-one minus causal Volterra decomposition of the static integral
operator on its actual Hilbert space, with all positive power traces of
the Volterra part proved to vanish. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm
local notation "ω" => staticMassMeasure
local notation "H" => Ltwo ω
local notation "Op" => H →L[ℂ] H

def staticJBound : ℝ := staticBaseMeasure.real univ

theorem staticJBound_nonneg : 0 ≤ staticJBound := ENNReal.toReal_nonneg

theorem staticJ_le_bound (y : ℝ) : staticJ y ≤ staticJBound :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

def staticOne : H := (memLp_const (1:ℂ)).toLp (fun _ => 1)

def staticJ_mem : MemLp (fun x => (staticJ x:ℂ)) 2 ω :=
  MemLp.of_bound (Complex.continuous_ofReal.comp_stronglyMeasurable staticJ_meas.stronglyMeasurable).aestronglyMeasurable
    staticJBound (ae_of_all _ fun x => by rw [Complex.norm_real,Real.norm_of_nonneg (staticJ_nonneg x)]; exact staticJ_le_bound x)

def staticJVector : H := staticJ_mem.toLp _

def staticFunctional : H →L[ℂ] ℂ := innerSL ℂ staticJVector

theorem staticFunctional_integral (f : H) : staticFunctional f = ∫ y, (staticJ y:ℂ)*f y ∂ω := by
  unfold staticFunctional
  rw [innerSL_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [staticJ_mem.coeFn_toLp] with y hy
  rw [RCLike.inner_apply]
  change f y*conj (staticJVector y) = _
  rw [show staticJVector y = (staticJ y:ℂ) from hy,Complex.conj_ofReal,mul_comm]

def staticRank : Op := updateRank staticOne staticFunctional

def staticVolterraKernel : BoundedKernel where
  k x y := (staticGap x y:ℂ)
  measurable_k := Complex.continuous_ofReal.comp_stronglyMeasurable staticGap_meas.stronglyMeasurable
  bound := staticJBound
  bound_nonneg := staticJBound_nonneg
  norm_le x y := by
    rw [Complex.norm_real,Real.norm_of_nonneg (staticGap_nonneg x y)]
    exact (staticGap_le _ _).trans (staticJ_le_bound y)

def staticVolterraOp : Op := staticVolterraKernel.op ω

theorem staticVolterraOp_ae (f : H) :
    (fun x => staticVolterraOp f x) =ᵐ[ω] fun x => ∫ y, (staticGap x y:ℂ)*f y ∂ω :=
  (staticVolterraKernel.toL2 ω).operator_ae f

theorem staticRank_ae (f : H) : (fun x => staticRank f x) =ᵐ[ω] fun _ => staticFunctional f := by
  change (fun x => ((staticFunctional).smulRight staticOne) f x) =ᵐ[ω] _
  simp only [smulRight_apply]
  filter_upwards [Lp.coeFn_smul (staticFunctional f) staticOne,
    (show (fun x => staticOne x) =ᵐ[ω] fun _ => 1 from MemLp.coeFn_toLp _)] with x h1 h2
  rw [h1]
  simp [h2]

theorem staticVolterra_rank_difference : staticVolterraOp = staticRank-staticOp := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [staticVolterraOp_ae f,staticRank_ae f,staticOp_kernel f,
    Lp.coeFn_sub (staticRank f) (staticOp f)] with x hv hr hk hs
  rw [hv,sub_apply] at *
  rw [hs]
  change (∫ y, (staticGap x y:ℂ)*f y ∂ω) = staticRank f x-staticOp f x
  rw [hr,hk,staticFunctional_integral]
  have h1 : Integrable (fun y => (staticJ y:ℂ)*f y) ω := by
    have hf : Integrable (fun y => f y) ω := (Lp.memLp f).integrable (by norm_num)
    apply (hf.norm.const_mul staticJBound).mono'
    · exact ((Complex.continuous_ofReal.comp_stronglyMeasurable staticJ_meas.stronglyMeasurable).mul
          (Lp.stronglyMeasurable f)).aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (staticJ_nonneg _)]
        exact mul_le_mul_of_nonneg_right (staticJ_le_bound _) (norm_nonneg _)
  have h2 : Integrable (fun y => (staticJ (max x y):ℂ)*f y) ω := by
    have hf : Integrable (fun y => f y) ω := (Lp.memLp f).integrable (by norm_num)
    apply (hf.norm.const_mul staticJBound).mono'
    · exact ((Complex.continuous_ofReal.comp_stronglyMeasurable
        ((staticJ_meas.comp (measurable_const.max measurable_id)).stronglyMeasurable)).mul
          (Lp.stronglyMeasurable f)).aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (staticJ_nonneg _)]
        exact mul_le_mul_of_nonneg_right (staticJ_le_bound _) (norm_nonneg _)
  rw [← integral_sub h1 h2]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by unfold staticGap; push_cast; ring

theorem staticVolterra_nuclear : Nuclear staticVolterraOp := by
  rw [staticVolterra_rank_difference,sub_eq_add_neg,← neg_one_mul staticOp]
  exact (updateRank_nuclear staticOne staticFunctional).add' (staticOp_nuclear.left _)

theorem staticRank_trace {ι : Type*} (e : HilbertBasis ι ℂ H) : tr e staticRank = (staticTraceMass:ℂ) := by
  rw [staticRank,updateRank_trace,staticFunctional_integral,staticTraceMass,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(show (fun x => staticOne x) =ᵐ[ω] fun _ => 1 from MemLp.coeFn_toLp _)] with y hy
  rw [hy,mul_one]

theorem staticVolterra_trace_zero {ι : Type*} (e : HilbertBasis ι ℂ H) : tr e staticVolterraOp = 0 := by
  have hRN : Nuclear staticRank := updateRank_nuclear staticOne staticFunctional
  rw [staticVolterra_rank_difference,trace_sub_eq e staticRank staticOp hRN
    staticOp_nuclear,staticRank_trace,staticOp_trace,staticTraceMass,sub_self]

theorem lower_power_zero (K : BoundedKernel) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (h : ∀ x y : ℝ, x ≤ y → K.k x y = 0)
    (n : ℕ) (x y : ℝ) (hxy : x ≤ y) : (K.positivePower ν n).k x y = 0 := by
  induction n generalizing x y with
  | zero => exact h x y hxy
  | succ n ih =>
    change (∫ z, (K.positivePower ν n).k x z * K.k z y ∂ν) = 0
    rw [show (fun z => (K.positivePower ν n).k x z * K.k z y) = fun _ => 0 from ?_, integral_zero]
    funext z
    by_cases hz : x ≤ z
    · rw [ih x z hz,zero_mul]
    · rw [h z y ((le_of_not_ge hz).trans hxy),mul_zero]

theorem staticVolterra_higher_traces {ι : Type*} (e : HilbertBasis ι ℂ H) (n : ℕ) :
    tr e (staticVolterraOp^(n+2)) = 0 := by
  unfold tr staticVolterraOp
  rw [staticVolterraKernel.trace_power_ge_two ω e]
  have hz (x : ℝ) : (staticVolterraKernel.positivePower ω (n+1)).k x x = 0 :=
    lower_power_zero staticVolterraKernel ω (fun x y h => by change (staticGap x y:ℂ) = 0; rw [staticGap_zero h,Complex.ofReal_zero]) _ _ _ le_rfl
  simp_rw [hz,integral_zero]

theorem staticVolterra_all_traces {ι : Type*} (e : HilbertBasis ι ℂ H) (n : ℕ) :
    tr e (staticVolterraOp^(n+1)) = 0 := by
  cases n with
  | zero => simpa using staticVolterra_trace_zero e
  | succ n => exact staticVolterra_higher_traces e n

end M15.Jost522.Fredholm.Eulerian
