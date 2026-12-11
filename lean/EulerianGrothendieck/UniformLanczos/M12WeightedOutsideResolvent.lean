import UniformLanczos.M12WeightedMultiplier
import UniformLanczos.KreinExactContract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate complex_coordinate_ae)
open UniformLanczos.KreinExactContract UniformLanczos.M12WeightedMultiplier
namespace UniformLanczos.M12WeightedOutsideResolvent

local instance : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Explicit multiplication by the reciprocal gives the true resolvent
at every complex point outside the support interval. -/
theorem coordinate_outside_resolvent (M : ℕ) (z : ℂ)
    (hz : z ∉ realInterval (-1/2) (1/2)) :
    IsUnit (z • (1:ComplexH M →L[ℂ] ComplexH M)-complexCoordinate M) := by
  have hn (x : supportInterval) : z-((x:ℝ):ℂ) ≠ 0 := by
    intro h
    have hx : (x:ℝ) ∈ Icc (-1/2:ℝ) (1/2) := by
      have h' := x.property
      change (x:ℝ) ∈ Icc (-(1/2:ℝ)) (1/2) at h'
      exact ⟨by linarith [h'.1],h'.2⟩
    exact hz ⟨(x:ℝ),hx,(sub_eq_zero.mp h).symm⟩
  let f : supportInterval → ℂ := fun x => (z-((x:ℝ):ℂ))⁻¹
  have hf : Continuous f :=
    (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).inv₀ hn
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let B := multiplier M f hf C (fun x => hC x (mem_univ x))
  let A : ComplexH M →L[ℂ] ComplexH M := z • 1-complexCoordinate M
  have hA (v : ComplexH M) : A v =ᵐ[weightedMeasure M] (fun x => (z-((x:ℝ):ℂ))*v x) := by
    change (z • v-complexCoordinate M v : ComplexH M) =ᵐ[weightedMeasure M] _
    filter_upwards [Lp.coeFn_sub (z • v) (complexCoordinate M v),Lp.coeFn_smul z v,
      complex_coordinate_ae M v] with x h1 h2 h3
    change (complexCoordinate M v) x = ((x:ℝ):ℂ)*v x at h3
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h1 h2
    rw [h1,h2,h3]; ring
  have hB (v : ComplexH M) : B v =ᵐ[weightedMeasure M] (fun x => f x*v x) :=
    multiplier_ae M f hf C (fun x => hC x (mem_univ x)) v
  refine ⟨⟨A,B,?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext; intro v
    change A (B v)=v
    apply Lp.ext
    filter_upwards [hA (B v),hB v] with x h1 h2
    rw [h1,h2,← mul_assoc]
    dsimp [f]
    rw [mul_inv_cancel₀ (hn x),one_mul]
  · apply ContinuousLinearMap.ext; intro v
    change B (A v)=v
    apply Lp.ext
    filter_upwards [hB (A v),hA v] with x h1 h2
    rw [h1,h2,← mul_assoc]
    dsimp [f]
    rw [inv_mul_cancel₀ (hn x),one_mul]

end UniformLanczos.M12WeightedOutsideResolvent
#print axioms UniformLanczos.M12WeightedOutsideResolvent.coordinate_outside_resolvent
