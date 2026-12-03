import UniformLanczos.ActualComplexResolvent20261202

noncomputable section
open MeasureTheory
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualComplexResolvent20261202
namespace UniformLanczos.ComplexMultiplierAlgebra20261202

theorem complex_multiplier_sub (M : ℕ) (f g : C(supportInterval,ℂ)) :
    multiplierOperator M (f-g)=multiplierOperator M f-multiplierOperator M g := by
  apply ContinuousLinearMap.ext
  intro v
  change multiplierVector M (f-g) v=multiplierVector M f v-multiplierVector M g v
  apply MeasureTheory.Lp.ext
  filter_upwards [multiplier_ae M (f-g) v,multiplier_ae M f v,multiplier_ae M g v,
    MeasureTheory.Lp.coeFn_sub (multiplierVector M f v) (multiplierVector M g v)]
    with x h1 h2 h3 h4
  rw [h1,h4]
  change (f x-g x)*v x = multiplierVector M f v x-multiplierVector M g v x
  rw [h2,h3]
  ring

theorem complex_multiplier_smul (M : ℕ) (a : ℂ) (f : C(supportInterval,ℂ)) :
    multiplierOperator M (a • f)=a • multiplierOperator M f := by
  apply ContinuousLinearMap.ext
  intro v
  change multiplierVector M (a • f) v=a • multiplierVector M f v
  apply MeasureTheory.Lp.ext
  filter_upwards [multiplier_ae M (a • f) v,multiplier_ae M f v,
    MeasureTheory.Lp.coeFn_smul a (multiplierVector M f v)] with x h1 h2 h3
  rw [h1,h3]
  change (a*f x)*v x=a*multiplierVector M f v x
  rw [h2]
  ring

theorem complex_multiplier_mul (M : ℕ) (f g : C(supportInterval,ℂ)) :
    multiplierOperator M (f*g)=multiplierOperator M f*multiplierOperator M g := by
  apply ContinuousLinearMap.ext
  intro v
  exact (multiplier_product M f g v).symm

end UniformLanczos.ComplexMultiplierAlgebra20261202
#print axioms UniformLanczos.ComplexMultiplierAlgebra20261202.complex_multiplier_sub
#print axioms UniformLanczos.ComplexMultiplierAlgebra20261202.complex_multiplier_smul
#print axioms UniformLanczos.ComplexMultiplierAlgebra20261202.complex_multiplier_mul
