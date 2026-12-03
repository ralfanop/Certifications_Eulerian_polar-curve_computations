import UniformLanczos.ActualContinuousMultiplier20261202
import UniformLanczos.ActualPolynomialCalculus20261202

noncomputable section
open Polynomial MeasureTheory Set
open scoped InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContinuousMultiplier20261202
open UniformLanczos.ActualOrthogonalJacobi20261130
namespace UniformLanczos.ActualContinuousCalculus20261202

/-- Continuous functional calculus transported through the actual
complete orthonormal basis, without finite-section truncation. -/
def continuousJacobi (M : ℕ) [Fact (4≤M)] (f : C(supportInterval,ℝ)) :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  (actualHilbertBasis M).repr.toLinearIsometry.toContinuousLinearMap.comp
    ((multiplierOperator M f).comp
      (actualHilbertBasis M).repr.symm.toLinearIsometry.toContinuousLinearMap)

theorem continuous_intertwining (M : ℕ) [Fact (4≤M)] (f : C(supportInterval,ℝ))
    (v : WeightedH M) :
    continuousJacobi M f ((actualHilbertBasis M).repr v) =
      (actualHilbertBasis M).repr (multiplierOperator M f v) := by
  simp [continuousJacobi]

theorem continuous_product (M : ℕ) [Fact (4≤M)] (f g : C(supportInterval,ℝ))
    (v : lp (fun _ : ℕ => ℝ) 2) :
    continuousJacobi M f (continuousJacobi M g v) = continuousJacobi M (f*g) v := by
  obtain ⟨w,rfl⟩ := (actualHilbertBasis M).repr.surjective v
  rw [continuous_intertwining,continuous_intertwining,multiplier_product,continuous_intertwining]

theorem continuous_one (M : ℕ) [Fact (4≤M)] (v : lp (fun _ : ℕ => ℝ) 2) :
    continuousJacobi M 1 v=v := by
  obtain ⟨w,rfl⟩ := (actualHilbertBasis M).repr.surjective v
  rw [continuous_intertwining,multiplier_one]

theorem continuous_operator_norm (M : ℕ) [Fact (4≤M)] (f : C(supportInterval,ℝ)) :
    ‖continuousJacobi M f‖≤‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  obtain ⟨w,rfl⟩ := (actualHilbertBasis M).repr.surjective v
  rw [continuous_intertwining,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact multiplier_norm M f w

theorem multiplier_poly_image (M : ℕ) [Fact (4≤M)] (f : C(supportInterval,ℝ))
    (p : ℝ[X]) :
    multiplierOperator M f (polyImage M p) =
      ContinuousMap.toLp 2 (weightedMeasure M) ℝ (f*p.toContinuousMapOn supportInterval) := by
  change multiplierVector M f (polyImage M p)=_
  apply MeasureTheory.Lp.ext
  filter_upwards [multiplier_ae M f (polyImage M p),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (weightedMeasure M) (p.toContinuousMapOn supportInterval),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (weightedMeasure M) (f*p.toContinuousMapOn supportInterval)]
    with x h1 h2 h3
  change polyImage M p x=p.eval (x:ℝ) at h2
  change _ = f x*p.eval (x:ℝ) at h3
  rw [h1,h2,h3]

/-- Literal continuous spectral matrix entry in the weighted measure.
This is an actual matrix entry, not an assumed integral identity. -/
theorem continuous_entry (M : ℕ) [h : Fact (4≤M)] (f : C(supportInterval,ℝ)) (i j : ℕ) :
    continuousJacobi M f (lp.single 2 j (1:ℝ)) i =
      ∫ x : supportInterval, f x*(normalized M h.out i).eval (x:ℝ)*
        (normalized M h.out j).eval (x:ℝ) ∂weightedMeasure M := by
  have hj : lp.single 2 j (1:ℝ) =
      (actualHilbertBasis M).repr (polyImage M (normalized M h.out j)) := by
    apply (actualHilbertBasis M).repr.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply,actual_unitary_basis]
    rfl
  rw [hj,continuous_intertwining,HilbertBasis.repr_apply_apply,actual_basis_apply]
  unfold basisVector
  rw [multiplier_poly_image]
  unfold polyImage
  rw [ContinuousMap.inner_toLp]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (f x*(normalized M h.out j).eval (x:ℝ))*star ((normalized M h.out i).eval (x:ℝ))=_
    simp only [star_trivial]
    ring)

end UniformLanczos.ActualContinuousCalculus20261202
#print axioms UniformLanczos.ActualContinuousCalculus20261202.continuous_intertwining
#print axioms UniformLanczos.ActualContinuousCalculus20261202.continuous_product
#print axioms UniformLanczos.ActualContinuousCalculus20261202.continuous_one
#print axioms UniformLanczos.ActualContinuousCalculus20261202.continuous_operator_norm
#print axioms UniformLanczos.ActualContinuousCalculus20261202.multiplier_poly_image
#print axioms UniformLanczos.ActualContinuousCalculus20261202.continuous_entry
