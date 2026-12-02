import UniformLanczos.ActualComplexMultiplierEntries20261202
import UniformLanczos.ComplexCoordinateAlgebra20261202
import UniformLanczos.ActualPolynomialCalculus20261202

noncomputable section
open MeasureTheory Polynomial
open scoped InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualComplexBasisGram20261202
open UniformLanczos.ActualComplexMultiplierEntries20261202
open UniformLanczos.ComplexCoordinateAlgebra20261202
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualPolynomialCalculus20261202
namespace UniformLanczos.ActualComplexPowerEntries20261202

theorem coordinate_power_entry (M : ℕ) [h : Fact (4≤M)] (n i j : ℕ) :
    entry M (coordinate^n) i j =
      ((((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i : ℂ) := by
  rw [entry_integral,actual_power_entry]
  have he : (fun x : supportInterval => (coordinate^n) x*basisFunction M j x*star (basisFunction M i x)) =
      fun x : supportInterval => Complex.ofReal (((X^n*normalized M h.out j):ℝ[X]).eval (x:ℝ)*
        (normalized M h.out i).eval (x:ℝ)) := by
    funext x
    simp only [ContinuousMap.pow_apply,coordinate,basisFunction,ContinuousMap.coe_mk,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Complex.ofReal_mul,Complex.ofReal_pow]
    simp
  rw [he,integral_complex_ofReal]
  have hr := poly_inner M (normalized M h.out i) (X^n*normalized M h.out j)
  unfold polyImage at hr
  rw [ContinuousMap.inner_toLp] at hr
  change (∫ x : supportInterval, ((X^n*normalized M h.out j):ℝ[X]).eval (x:ℝ)*
    star ((normalized M h.out i).eval (x:ℝ)) ∂weightedMeasure M)=_ at hr
  simp only [star_trivial] at hr
  rw [hr]

/-- The actual complex multiplication operator has exactly the real
Jacobi power entries, embedded into the complex field. -/
theorem literal_complex_power_entry (M : ℕ) [Fact (4≤M)] (n i j : ℕ) :
    ⟪complexBasisVector M i,((J M)^n) (complexBasisVector M j)⟫_ℂ =
      ((((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i : ℂ) := by
  rw [coordinate_power]
  exact coordinate_power_entry M n i j

end UniformLanczos.ActualComplexPowerEntries20261202
#print axioms UniformLanczos.ActualComplexPowerEntries20261202.coordinate_power_entry
#print axioms UniformLanczos.ActualComplexPowerEntries20261202.literal_complex_power_entry
