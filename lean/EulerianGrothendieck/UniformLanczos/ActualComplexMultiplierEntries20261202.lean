import UniformLanczos.ActualComplexBasisGram20261202
import UniformLanczos.ComplexMultiplierAlgebra20261202

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualComplexResolvent20261202
open UniformLanczos.ActualComplexBasisGram20261202
open UniformLanczos.ComplexMultiplierAlgebra20261202
namespace UniformLanczos.ActualComplexMultiplierEntries20261202

def entry (M : ℕ) [Fact (4≤M)] (f : C(supportInterval,ℂ)) (i j : ℕ) : ℂ :=
  ⟪complexBasisVector M i,multiplierOperator M f (complexBasisVector M j)⟫_ℂ

theorem multiplier_basis_image (M : ℕ) [Fact (4≤M)] (f : C(supportInterval,ℂ)) (j : ℕ) :
    multiplierOperator M f (complexBasisVector M j) =
      ContinuousMap.toLp 2 (weightedMeasure M) ℂ (f*basisFunction M j) := by
  change multiplierVector M f (complexBasisVector M j)=_
  apply MeasureTheory.Lp.ext
  filter_upwards [multiplier_ae M f (complexBasisVector M j),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (weightedMeasure M) (basisFunction M j),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (weightedMeasure M) (f*basisFunction M j)]
    with x h1 h2 h3
  change complexBasisVector M j x=basisFunction M j x at h2
  change _=f x*basisFunction M j x at h3
  rw [h1,h2,h3]

theorem entry_integral (M : ℕ) [Fact (4≤M)] (f : C(supportInterval,ℂ)) (i j : ℕ) :
    entry M f i j=∫ x : supportInterval, f x*basisFunction M j x*star (basisFunction M i x)
      ∂weightedMeasure M := by
  unfold entry
  rw [multiplier_basis_image]
  unfold complexBasisVector
  rw [ContinuousMap.inner_toLp]
  rfl

theorem entry_bound (M : ℕ) [Fact (4≤M)] (f : C(supportInterval,ℂ)) (i j : ℕ) :
    ‖entry M f i j‖≤‖f‖ := by
  unfold entry
  calc
    _ ≤ ‖complexBasisVector M i‖*‖multiplierOperator M f (complexBasisVector M j)‖ :=
      norm_inner_le_norm _ _
    _ = ‖multiplierOperator M f (complexBasisVector M j)‖ := by rw [complex_basis_norm,one_mul]
    _ ≤ ‖f‖*‖complexBasisVector M j‖ := multiplier_norm M f _
    _ = ‖f‖ := by rw [complex_basis_norm,mul_one]

theorem entry_difference_bound (M : ℕ) [Fact (4≤M)] (f g : C(supportInterval,ℂ)) (i j : ℕ) :
    ‖entry M f i j-entry M g i j‖≤‖f-g‖ := by
  have he : entry M f i j-entry M g i j=entry M (f-g) i j := by
    unfold entry
    rw [complex_multiplier_sub,ContinuousLinearMap.sub_apply,inner_sub_right]
  rw [he]
  exact entry_bound M (f-g) i j

end UniformLanczos.ActualComplexMultiplierEntries20261202
#print axioms UniformLanczos.ActualComplexMultiplierEntries20261202.multiplier_basis_image
#print axioms UniformLanczos.ActualComplexMultiplierEntries20261202.entry_integral
#print axioms UniformLanczos.ActualComplexMultiplierEntries20261202.entry_bound
#print axioms UniformLanczos.ActualComplexMultiplierEntries20261202.entry_difference_bound
