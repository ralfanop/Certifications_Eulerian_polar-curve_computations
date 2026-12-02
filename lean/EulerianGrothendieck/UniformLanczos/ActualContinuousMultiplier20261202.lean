import UniformLanczos.ActualWeightedHilbert20261130

noncomputable section
open MeasureTheory Set
open UniformLanczos.ActualWeightedHilbert20261130
namespace UniformLanczos.ActualContinuousMultiplier20261202

instance supportCompact : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Actual multiplication in the weighted Hilbert space, for any
continuous scalar function on the compact B-spline support. -/
theorem multiplier_memLp (M : ℕ) (f : C(supportInterval,ℝ))
    (v : WeightedH M) :
    MemLp (fun x : supportInterval => f x*v x) 2 (weightedMeasure M) := by
  apply (MeasureTheory.Lp.memLp v).of_le_mul (c := ‖f‖)
    (f.continuous.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable v))
  filter_upwards [] with x
  change ‖f x*v x‖ ≤ ‖f‖*‖v x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)

def multiplierVector (M : ℕ) (f : C(supportInterval,ℝ)) (v : WeightedH M) : WeightedH M :=
  (multiplier_memLp M f v).toLp (fun x => f x*v x)

theorem multiplier_ae (M : ℕ) (f : C(supportInterval,ℝ)) (v : WeightedH M) :
    multiplierVector M f v =ᵐ[weightedMeasure M] (fun x => f x*v x) :=
  (multiplier_memLp M f v).coeFn_toLp

theorem multiplier_norm (M : ℕ) (f : C(supportInterval,ℝ)) (v : WeightedH M) :
    ‖multiplierVector M f v‖ ≤ ‖f‖*‖v‖ := by
  apply MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplier_ae M f v] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)

def multiplierOperator (M : ℕ) (f : C(supportInterval,ℝ)) :
    WeightedH M →L[ℝ] WeightedH M :=
  (show WeightedH M →ₗ[ℝ] WeightedH M from
    { toFun := multiplierVector M f
      map_add' := by
        intro v w
        apply MeasureTheory.Lp.ext
        filter_upwards [multiplier_ae M f (v+w),multiplier_ae M f v,multiplier_ae M f w,
          MeasureTheory.Lp.coeFn_add v w,
          MeasureTheory.Lp.coeFn_add (multiplierVector M f v) (multiplierVector M f w)]
          with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5
        rw [h1,h4,h5,h2,h3]
        ring
      map_smul' := by
        intro a v
        apply MeasureTheory.Lp.ext
        filter_upwards [multiplier_ae M f (a • v),multiplier_ae M f v,
          MeasureTheory.Lp.coeFn_smul a v,
          MeasureTheory.Lp.coeFn_smul a (multiplierVector M f v)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
        change multiplierVector M f (a • v) x = (a • multiplierVector M f v) x
        rw [h1,h3,h4,h2]
        ring }).mkContinuous ‖f‖ (multiplier_norm M f)

theorem multiplier_operator_norm (M : ℕ) (f : C(supportInterval,ℝ)) :
    ‖multiplierOperator M f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (multiplier_norm M f)

theorem multiplier_product (M : ℕ) (f g : C(supportInterval,ℝ)) (v : WeightedH M) :
    multiplierOperator M f (multiplierOperator M g v) = multiplierOperator M (f*g) v := by
  change multiplierVector M f (multiplierVector M g v) = multiplierVector M (f*g) v
  apply MeasureTheory.Lp.ext
  filter_upwards [multiplier_ae M f (multiplierVector M g v),
    multiplier_ae M g v,multiplier_ae M (f*g) v] with x h1 h2 h3
  rw [h1,h2,h3]
  change f x*(g x*v x)=(f x*g x)*v x
  ring

theorem multiplier_one (M : ℕ) (v : WeightedH M) :
    multiplierOperator M (1:C(supportInterval,ℝ)) v=v := by
  change multiplierVector M 1 v=v
  apply MeasureTheory.Lp.ext
  filter_upwards [multiplier_ae M 1 v] with x hx
  rw [hx]
  simp

end UniformLanczos.ActualContinuousMultiplier20261202
#print axioms UniformLanczos.ActualContinuousMultiplier20261202.multiplier_memLp
#print axioms UniformLanczos.ActualContinuousMultiplier20261202.multiplier_ae
#print axioms UniformLanczos.ActualContinuousMultiplier20261202.multiplier_norm
#print axioms UniformLanczos.ActualContinuousMultiplier20261202.multiplier_operator_norm
#print axioms UniformLanczos.ActualContinuousMultiplier20261202.multiplier_product
#print axioms UniformLanczos.ActualContinuousMultiplier20261202.multiplier_one
