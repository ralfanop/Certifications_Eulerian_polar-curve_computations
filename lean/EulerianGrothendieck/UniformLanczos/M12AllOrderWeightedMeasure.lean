import UniformLanczos.M12AllOrderMoments
import UniformLanczos.ActualWeightedHilbert20261130

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open scoped ENNReal InnerProductSpace
open UniformLanczos.M12AllOrderMoments UniformLanczos.M12AllOrderDensitySupport
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
namespace UniformLanczos.M12AllOrderWeightedMeasure

local instance : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Finiteness for every literal weighted measure, using the bounded
density instead of continuity at the support endpoints. -/
instance weightedFinite (M : ℕ) : IsFiniteMeasure (weightedMeasure M) := by
  let μ := Measure.comap (Subtype.val : supportInterval → ℝ) volume
  letI : IsFiniteMeasure μ := ⟨by
    change (Measure.comap (Subtype.val : supportInterval → ℝ) volume) Set.univ < ∞
    rw [comap_subtype_coe_apply (show MeasurableSet supportInterval from measurableSet_Icc)]
    rw [Set.image_univ,Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top⟩
  unfold weightedMeasure
  apply isFiniteMeasure_withDensity
  have h : (∫⁻ x : supportInterval, ENNReal.ofReal (gM M x) ∂μ) ≤
      ∫⁻ _ : supportInterval, ENNReal.ofReal (M:ℝ) ∂μ :=
    lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (density_bounded M x).2)
  rw [lintegral_const] at h
  exact (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))).ne

def polyImage (M : ℕ) [Fact (0 < M)] (p : ℝ[X]) : MeasureTheory.Lp ℝ 2 (weightedMeasure M) :=
  ContinuousMap.toLp 2 (weightedMeasure M) ℝ (p.toContinuousMapOn supportInterval)

def polyLinear (M : ℕ) [Fact (0 < M)] :
    ℝ[X] →ₗ[ℝ] MeasureTheory.Lp ℝ 2 (weightedMeasure M) :=
  (ContinuousMap.toLp 2 (weightedMeasure M) ℝ).toLinearMap.comp
    (Polynomial.toContinuousMapOnAlgHom supportInterval).toLinearMap

theorem polyLinear_apply (M : ℕ) [Fact (0 < M)] (p : ℝ[X]) :
    polyLinear M p = polyImage M p := rfl

/-- The actual weighted inner product equals the already certified
moment functional, not merely an abstract positive functional. -/
theorem poly_inner (M : ℕ) [h : Fact (0 < M)] (p q : ℝ[X]) :
    ⟪polyImage M p, polyImage M q⟫_ℝ = momentFunctional M h.out (p*q) := by
  unfold polyImage
  rw [ContinuousMap.inner_toLp]
  change (∫ x : supportInterval, q.eval (x:ℝ) * star (p.eval (x:ℝ)) ∂weightedMeasure M) = _
  simp only [star_trivial]
  unfold weightedMeasure
  have hm : Measurable (fun x : supportInterval => ENNReal.ofReal (gM M x)) :=
    ENNReal.measurable_ofReal.comp ((density_measurable M).comp continuous_subtype_val.measurable)
  have ht : ∀ᵐ (x : supportInterval) ∂(Measure.comap (Subtype.val : supportInterval → ℝ) volume),
      ENNReal.ofReal (gM M x) < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm ht
    (fun x : supportInterval => q.eval (x:ℝ) * p.eval (x:ℝ))]
  simp only [ENNReal.toReal_ofReal (density_bounded M _).1,smul_eq_mul]
  change (∫ x : supportInterval, gM M x * (q.eval (x:ℝ) * p.eval (x:ℝ)) ∂(Measure.comap (Subtype.val : supportInterval → ℝ) volume)) = _
  rw [integral_subtype_comap (show MeasurableSet supportInterval from measurableSet_Icc)
    (fun x : ℝ => gM M x * (q.eval (x:ℝ) * p.eval (x:ℝ)))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hx' : (1/2:ℝ) < |x| := by
      by_contra! hlt
      exact hx (abs_le.mp hlt)
    rw [density_outside M h.out hx',zero_mul])]
  change (∫ x : ℝ, gM M x * (q.eval (x:ℝ) * p.eval (x:ℝ))) =
    ∫ x : ℝ, (p*q).eval x*gM M x
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [Polynomial.eval_mul]; ring)

end UniformLanczos.M12AllOrderWeightedMeasure
#print axioms UniformLanczos.M12AllOrderWeightedMeasure.polyLinear_apply
#print axioms UniformLanczos.M12AllOrderWeightedMeasure.poly_inner
