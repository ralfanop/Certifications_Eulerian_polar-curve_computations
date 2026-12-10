import UniformLanczos.M12AllOrderWeightedMeasure

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open EulerianBridge.Saddle
open UniformLanczos.M12AllOrderDensitySupport UniformLanczos.M12AllOrderMoments UniformLanczos.M12AllOrderWeightedMeasure
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
namespace UniformLanczos.M12WeightedInteriorMass

/-- Every nonempty interval strictly inside the actual support has
positive mass, including the first three convolution orders. -/
theorem weighted_interior_mass (M : ℕ) (hM : 0 < M) (a b : ℝ)
    (ha : -(1/2:ℝ) ≤ a) (hb : b ≤ 1/2) (hab : a < b) :
    0 < weightedMeasure M {x : supportInterval | (x:ℝ) ∈ Ioo a b} := by
  let S : Set supportInterval := {x | (x:ℝ) ∈ Ioo a b}
  have hm : Measurable (fun x : supportInterval => ENNReal.ofReal (gM M x)) :=
    ENNReal.measurable_ofReal.comp ((density_measurable M).comp continuous_subtype_val.measurable)
  have hS : MeasurableSet S := measurableSet_Ioo.preimage continuous_subtype_val.measurable
  have hn : ∀ x∈S, ENNReal.ofReal (gM M x) ≠ 0 := by
    intro x hx
    have h := density_interior_pos M hM (show (x:ℝ)∈Ioo (-(1/2:ℝ)) (1/2) from
      ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
    exact (ENNReal.ofReal_pos.mpr h).ne'
  have he : {x : supportInterval | ENNReal.ofReal (gM M x) ≠ 0} ∩ S = S :=
    Set.inter_eq_right.mpr hn
  have hImage : Subtype.val '' S = Ioo a b := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hx
      exact ⟨⟨x,ha.trans hx.1.le,hx.2.le.trans hb⟩,hx,rfl⟩
  change 0 < weightedMeasure M S
  apply pos_iff_ne_zero.mpr
  unfold weightedMeasure
  rw [ne_eq,withDensity_apply_eq_zero hm,he,
    comap_subtype_coe_apply (show MeasurableSet supportInterval from measurableSet_Icc),hImage]
  rw [Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

end UniformLanczos.M12WeightedInteriorMass
#print axioms UniformLanczos.M12WeightedInteriorMass.weighted_interior_mass
