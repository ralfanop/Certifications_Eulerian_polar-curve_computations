import UniformLanczos.ActualComplexWeightedHilbert20261201

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH)
namespace UniformLanczos.M12WeightedMultiplier

/-- A bounded continuous scalar multiplier on the actual weighted
complex Hilbert space, not on an abstract replacement measure. -/
def multiplierMemLp (M : ℕ) (f : supportInterval → ℂ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖≤C) (v : ComplexH M) :
    MemLp (fun x => f x*v x) 2 (weightedMeasure M) :=
  (Lp.memLp v).of_le_mul (c:=C) (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

def multiplierVector (M : ℕ) (f : supportInterval → ℂ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖≤C) (v : ComplexH M) : ComplexH M :=
  (multiplierMemLp M f hf C hC v).toLp _

theorem multiplier_ae (M : ℕ) (f : supportInterval → ℂ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖≤C) (v : ComplexH M) :
    multiplierVector M f hf C hC v =ᵐ[weightedMeasure M] (fun x => f x*v x) :=
  (multiplierMemLp M f hf C hC v).coeFn_toLp

theorem multiplier_norm (M : ℕ) (f : supportInterval → ℂ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖≤C) (v : ComplexH M) :
    ‖multiplierVector M f hf C hC v‖≤C*‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplier_ae M f hf C hC v] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def multiplier (M : ℕ) (f : supportInterval → ℂ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖≤C) : ComplexH M →L[ℂ] ComplexH M :=
  (show ComplexH M →ₗ[ℂ] ComplexH M from
    { toFun := multiplierVector M f hf C hC
      map_add' v w := by
        apply Lp.ext
        filter_upwards [multiplier_ae M f hf C hC (v+w),multiplier_ae M f hf C hC v,
          multiplier_ae M f hf C hC w,Lp.coeFn_add v w,
          Lp.coeFn_add (multiplierVector M f hf C hC v) (multiplierVector M f hf C hC w)]
          with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5
        rw [h1,h4,h5,h2,h3]
        ring
      map_smul' c v := by
        apply Lp.ext
        filter_upwards [multiplier_ae M f hf C hC (c • v),multiplier_ae M f hf C hC v,
          Lp.coeFn_smul c v,Lp.coeFn_smul c (multiplierVector M f hf C hC v)]
          with x h1 h2 h3 h4
        simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
        change multiplierVector M f hf C hC (c • v) x = (c • multiplierVector M f hf C hC v) x
        rw [h1,h3,h4,h2]
        ring }).mkContinuous C (multiplier_norm M f hf C hC)

end UniformLanczos.M12WeightedMultiplier
#print axioms UniformLanczos.M12WeightedMultiplier.multiplier_ae
#print axioms UniformLanczos.M12WeightedMultiplier.multiplier_norm
#print axioms UniformLanczos.M12WeightedMultiplier.multiplier
