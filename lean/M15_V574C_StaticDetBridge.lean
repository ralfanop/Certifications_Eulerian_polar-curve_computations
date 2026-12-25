import M15_V574C_StaticRank

/-! The actual static Fredholm trace-log germ coincides with the complete
integral minor series and with the limit of the Volterra solution. -/
noncomputable section
set_option maxHeartbeats 1700000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]
open M15.Fredholm
local notation "ω" => gen.staticMassMeasure
local notation "H" => Ltwo ω
local notation "Op" => H →L[ℂ] H

def staticY_mem (ξ : ℂ) : MemLp (gen.staticY ξ) 2 ω :=
  MemLp.of_bound (gen.staticY_meas ξ).aestronglyMeasurable (gen.staticYBound ξ) (ae_of_all _ (gen.staticY_bound ξ))

def staticYVector (ξ : ℂ) : H := (gen.staticY_mem ξ).toLp _

theorem staticYVector_ae (ξ : ℂ) : (fun x => gen.staticYVector ξ x) =ᵐ[ω] gen.staticY ξ :=
  (gen.staticY_mem ξ).coeFn_toLp

theorem staticYVector_equation (ξ : ℂ) : (1+ξ • gen.staticVolterraOp) (gen.staticYVector ξ) = gen.staticOne := by
  let V := gen.staticVolterraOp
  let f := gen.staticYVector ξ
  have he : f = gen.staticOne-ξ • V f := by
    apply Lp.ext
    filter_upwards [gen.staticYVector_ae ξ,gen.staticVolterraOp_ae f,
      Lp.coeFn_sub gen.staticOne (ξ • V f),Lp.coeFn_smul ξ (V f),
      (show (fun x => gen.staticOne x) =ᵐ[ω] (fun _ => 1) from MemLp.coeFn_toLp _)] with x hf hv hs ha h1
    rw [hf,hs]
    simp only [Pi.sub_apply,h1,ha,Pi.smul_apply,smul_eq_mul]
    change gen.staticY ξ x = 1-ξ*V f x
    rw [hv]
    nth_rw 1 [gen.staticY_equation ξ x]
    congr 2
    apply integral_congr_ae
    filter_upwards [gen.staticYVector_ae ξ] with y hy
    rw [hy]
  change (1+ξ • V) f = gen.staticOne
  simp only [add_apply,one_apply,smul_apply]
  conv_lhs => lhs; rw [he]
  abel

theorem staticYVector_resolvent (ξ : ℂ) (h : ‖(-ξ) • gen.staticVolterraOp‖ < 1) :
    scaledResolvent gen.staticVolterraOp (-ξ) gen.staticOne = gen.staticYVector ξ := by
  rw [← gen.staticYVector_equation ξ]
  rw [show 1+ξ • gen.staticVolterraOp = 1-(-ξ) • gen.staticVolterraOp by simp]
  rw [← mul_apply,scaledResolvent,Ring.inverse_mul_cancel _ (scaledResolvent_unit _ _ h),one_apply]

theorem staticRankCorrection_eq (ξ : ℂ) (h : ‖(-ξ) • gen.staticVolterraOp‖ < 1) :
    rankCorrection gen.staticVolterraOp gen.staticOne gen.staticFunctional (-ξ) = gen.staticMinorDet ξ := by
  rw [rankCorrection,gen.staticYVector_resolvent ξ h,gen.staticFunctional_integral,gen.staticMinorDet_response ξ,sub_eq_add_neg,neg_mul]
  have he : (∫ y, (gen.staticJ y:ℂ)*gen.staticYVector ξ y ∂ω) =
      ∫ y, (gen.staticJ y:ℂ)*gen.staticY ξ y ∂ω := by
    apply integral_congr_ae
    filter_upwards [gen.staticYVector_ae ξ] with y hy
    rw [hy]
  rw [he]

theorem staticDet_germ {ι : Type*} (e : HilbertBasis ι ℂ H) :
    (fun ξ : ℂ => absoluteDet e (ξ • gen.staticOp)) =ᶠ[𝓝 0] gen.staticMinorDet := by
  have he := scaled_rank_det_germ e gen.staticVolterraOp gen.staticOne gen.staticFunctional gen.staticVolterra_nuclear
    (gen.staticVolterra_all_traces e)
  have hneg : Tendsto (fun ξ : ℂ => -ξ) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_neg : Continuous (fun z : ℂ => -z)).continuousAt (x := 0)).tendsto
  have he' := hneg.eventually he
  have hv : ∀ᶠ ξ : ℂ in 𝓝 0, ‖(-ξ) • gen.staticVolterraOp‖ < 1 := by
    have hc : Continuous (fun ξ : ℂ => ‖(-ξ) • gen.staticVolterraOp‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [he',hv] with ξ hξ hsmall
  change absoluteDet e ((-ξ) • (gen.staticVolterraOp-updateRank gen.staticOne gen.staticFunctional)) =
    rankCorrection gen.staticVolterraOp gen.staticOne gen.staticFunctional (-ξ) at hξ
  have hdiff : gen.staticVolterraOp-updateRank gen.staticOne gen.staticFunctional = -gen.staticOp := by
    rw [← show gen.staticRank = updateRank gen.staticOne gen.staticFunctional from rfl,gen.staticVolterra_rank_difference]
    abel
  rw [hdiff,smul_neg,neg_smul,neg_neg] at hξ
  exact hξ.trans (gen.staticRankCorrection_eq ξ hsmall)

theorem staticDet_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H) (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hg : F =ᶠ[𝓝 0] fun ξ : ℂ => absoluteDet e (ξ • gen.staticOp)) :
    F = gen.staticMinorDet := by
  exact (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (gen.staticMinorDet_entire.differentiableOn.analyticOnNhd isOpen_univ) (hg.trans (gen.staticDet_germ e))

theorem staticDet_Volterra_limit {ι : Type*} (e : HilbertBasis ι ℂ H) (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hg : F =ᶠ[𝓝 0] fun ξ : ℂ => absoluteDet e (ξ • gen.staticOp)) (ξ : ℂ) :
    Tendsto (gen.staticY ξ) atTop (𝓝 (F ξ)) := by
  rw [gen.staticDet_unique_entire e F hF hg]
  exact gen.staticY_limit ξ

end M15.Normalized.Generator
