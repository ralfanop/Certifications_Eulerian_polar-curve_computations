import UniformLanczos.ComplexMultiplierAlgebra20261202

noncomputable section
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval coordinate_bound)
open UniformLanczos.ActualComplexResolvent20261202
open UniformLanczos.ComplexMultiplierAlgebra20261202
namespace UniformLanczos.ComplexCoordinateAlgebra20261202

def coordinate : C(supportInterval,ℂ) :=
  ⟨fun x => ((x:ℝ):ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩

def J (M : ℕ) : ComplexH M →L[ℂ] ComplexH M := multiplierOperator M coordinate

theorem constant_multiplier (M : ℕ) (z : ℂ) :
    multiplierOperator M (z • (1:C(supportInterval,ℂ))) = z • (1:ComplexH M →L[ℂ] ComplexH M) := by
  rw [complex_multiplier_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  exact multiplier_one M v

theorem shift_operator (M : ℕ) (z : ℂ) :
    multiplierOperator M (complexShift z) = z • (1:ComplexH M →L[ℂ] ComplexH M)-J M := by
  have he : complexShift z = z • (1:C(supportInterval,ℂ))-coordinate := by
    ext x
    change z-((x:ℝ):ℂ)=z*1-((x:ℝ):ℂ)
    ring
  rw [he,complex_multiplier_sub,constant_multiplier]
  rfl

theorem coordinate_norm : ‖coordinate‖≤1/2 := by
  apply (ContinuousMap.norm_le coordinate (by norm_num)).2
  intro x
  change ‖((x:ℝ):ℂ)‖≤1/2
  rw [Complex.norm_real]
  exact coordinate_bound x

theorem coordinate_power (M : ℕ) (n : ℕ) :
    (J M)^n=multiplierOperator M (coordinate^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    apply ContinuousLinearMap.ext
    intro v
    exact (multiplier_one M v).symm
  | succ n ih =>
    rw [pow_succ,pow_succ,complex_multiplier_mul,← ih]
    rfl

end UniformLanczos.ComplexCoordinateAlgebra20261202
#print axioms UniformLanczos.ComplexCoordinateAlgebra20261202.constant_multiplier
#print axioms UniformLanczos.ComplexCoordinateAlgebra20261202.shift_operator
#print axioms UniformLanczos.ComplexCoordinateAlgebra20261202.coordinate_norm
#print axioms UniformLanczos.ComplexCoordinateAlgebra20261202.coordinate_power
