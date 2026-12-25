import M15_Jost540_StaticRank

/-! The actual static Fredholm trace-log germ coincides with the complete
integral minor series and with the limit of the Volterra solution. -/
noncomputable section
set_option maxHeartbeats 1700000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm
local notation "ω" => staticMassMeasure
local notation "H" => Ltwo ω
local notation "Op" => H →L[ℂ] H

def staticY_mem (ξ : ℂ) : MemLp (staticY ξ) 2 ω :=
  MemLp.of_bound (staticY_meas ξ).aestronglyMeasurable (staticYBound ξ) (ae_of_all _ (staticY_bound ξ))

def staticYVector (ξ : ℂ) : H := (staticY_mem ξ).toLp _

theorem staticYVector_ae (ξ : ℂ) : (fun x => staticYVector ξ x) =ᵐ[ω] staticY ξ :=
  (staticY_mem ξ).coeFn_toLp

theorem staticYVector_equation (ξ : ℂ) : (1+ξ • staticVolterraOp) (staticYVector ξ) = staticOne := by
  let V := staticVolterraOp
  let f := staticYVector ξ
  have he : f = staticOne-ξ • V f := by
    apply Lp.ext
    filter_upwards [staticYVector_ae ξ,staticVolterraOp_ae f,
      Lp.coeFn_sub staticOne (ξ • V f),Lp.coeFn_smul ξ (V f),
      (show (fun x => staticOne x) =ᵐ[ω] (fun _ => 1) from MemLp.coeFn_toLp _)] with x hf hv hs ha h1
    rw [hf,hs]
    simp only [Pi.sub_apply,h1,ha,Pi.smul_apply,smul_eq_mul]
    change staticY ξ x = 1-ξ*V f x
    rw [hv]
    nth_rw 1 [staticY_equation ξ x]
    congr 2
    apply integral_congr_ae
    filter_upwards [staticYVector_ae ξ] with y hy
    rw [hy]
  change (1+ξ • V) f = staticOne
  simp only [add_apply,one_apply,smul_apply]
  conv_lhs => lhs; rw [he]
  abel

theorem staticYVector_resolvent (ξ : ℂ) (h : ‖(-ξ) • staticVolterraOp‖ < 1) :
    scaledResolvent staticVolterraOp (-ξ) staticOne = staticYVector ξ := by
  rw [← staticYVector_equation ξ]
  rw [show 1+ξ • staticVolterraOp = 1-(-ξ) • staticVolterraOp by simp]
  rw [← mul_apply,scaledResolvent,Ring.inverse_mul_cancel _ (scaledResolvent_unit _ _ h),one_apply]

theorem staticRankCorrection_eq (ξ : ℂ) (h : ‖(-ξ) • staticVolterraOp‖ < 1) :
    rankCorrection staticVolterraOp staticOne staticFunctional (-ξ) = staticMinorDet ξ := by
  rw [rankCorrection,staticYVector_resolvent ξ h,staticFunctional_integral,staticMinorDet_response ξ,sub_eq_add_neg,neg_mul]
  have he : (∫ y, (staticJ y:ℂ)*staticYVector ξ y ∂ω) =
      ∫ y, (staticJ y:ℂ)*staticY ξ y ∂ω := by
    apply integral_congr_ae
    filter_upwards [staticYVector_ae ξ] with y hy
    rw [hy]
  rw [he]

theorem staticDet_germ {ι : Type*} (e : HilbertBasis ι ℂ H) :
    (fun ξ : ℂ => absoluteDet e (ξ • staticOp)) =ᶠ[𝓝 0] staticMinorDet := by
  have he := scaled_rank_det_germ e staticVolterraOp staticOne staticFunctional staticVolterra_nuclear
    (staticVolterra_all_traces e)
  have hneg : Tendsto (fun ξ : ℂ => -ξ) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_neg : Continuous (fun z : ℂ => -z)).continuousAt (x := 0)).tendsto
  have he' := hneg.eventually he
  have hv : ∀ᶠ ξ : ℂ in 𝓝 0, ‖(-ξ) • staticVolterraOp‖ < 1 := by
    have hc : Continuous (fun ξ : ℂ => ‖(-ξ) • staticVolterraOp‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [he',hv] with ξ hξ hsmall
  change absoluteDet e ((-ξ) • (staticVolterraOp-updateRank staticOne staticFunctional)) =
    rankCorrection staticVolterraOp staticOne staticFunctional (-ξ) at hξ
  have hdiff : staticVolterraOp-updateRank staticOne staticFunctional = -staticOp := by
    rw [← show staticRank = updateRank staticOne staticFunctional from rfl,staticVolterra_rank_difference]
    abel
  rw [hdiff,smul_neg,neg_smul,neg_neg] at hξ
  exact hξ.trans (staticRankCorrection_eq ξ hsmall)

theorem staticDet_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H) (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hg : F =ᶠ[𝓝 0] fun ξ : ℂ => absoluteDet e (ξ • staticOp)) :
    F = staticMinorDet := by
  exact (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (staticMinorDet_entire.differentiableOn.analyticOnNhd isOpen_univ) (hg.trans (staticDet_germ e))

theorem staticDet_Volterra_limit {ι : Type*} (e : HilbertBasis ι ℂ H) (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hg : F =ᶠ[𝓝 0] fun ξ : ℂ => absoluteDet e (ξ • staticOp)) (ξ : ℂ) :
    Tendsto (staticY ξ) atTop (𝓝 (F ξ)) := by
  rw [staticDet_unique_entire e F hF hg]
  exact staticY_limit ξ

end M15.Jost522.Fredholm.Eulerian
