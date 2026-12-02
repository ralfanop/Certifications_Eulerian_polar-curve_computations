import UniformLanczos.ActualContinuousCalculus20261202

noncomputable section
open MeasureTheory
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContinuousMultiplier20261202
open UniformLanczos.ActualContinuousCalculus20261202
namespace UniformLanczos.ActualMultiplierDifference20261202

theorem multiplier_sub (M : ℕ) (f g : C(supportInterval,ℝ)) :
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

theorem multiplier_lipschitz (M : ℕ) (f g : C(supportInterval,ℝ)) :
    ‖multiplierOperator M f-multiplierOperator M g‖≤‖f-g‖ := by
  rw [← multiplier_sub]
  exact multiplier_operator_norm M (f-g)

theorem continuous_sub (M : ℕ) [Fact (4 ≤ M)] (f g : C(supportInterval,ℝ)) :
    continuousJacobi M (f-g)=continuousJacobi M f-continuousJacobi M g := by
  ext v
  obtain ⟨w,rfl⟩ := (actualHilbertBasis M).repr.surjective v
  simp only [ContinuousLinearMap.sub_apply,continuous_intertwining,multiplier_sub,map_sub]

theorem continuous_lipschitz (M : ℕ) [Fact (4 ≤ M)] (f g : C(supportInterval,ℝ)) :
    ‖continuousJacobi M f-continuousJacobi M g‖≤‖f-g‖ := by
  rw [← continuous_sub]
  exact continuous_operator_norm M (f-g)

end UniformLanczos.ActualMultiplierDifference20261202
#print axioms UniformLanczos.ActualMultiplierDifference20261202.multiplier_sub
#print axioms UniformLanczos.ActualMultiplierDifference20261202.multiplier_lipschitz
#print axioms UniformLanczos.ActualMultiplierDifference20261202.continuous_sub
#print axioms UniformLanczos.ActualMultiplierDifference20261202.continuous_lipschitz
