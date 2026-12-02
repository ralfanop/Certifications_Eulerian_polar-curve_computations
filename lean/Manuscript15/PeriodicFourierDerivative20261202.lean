import Manuscript15.PeriodicFourierSobolev20261201

/-! Construct the spectral angular derivative on the actual periodic
H1 model. The coefficient relation is exact, and the sum of the two
squared L2 norms recovers the H1 parameter norm. Identification with
distributional differentiation remains a separate step. -/
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal
namespace Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201

def dmult (n : ℤ) : ℂ := Complex.I*(n:ℂ)*mult n

theorem dmult_bound (n : ℤ) : ‖dmult n‖ ≤ 1 := by
  have hw := weight_pos n
  have ha := weight_ge_abs n
  unfold dmult mult
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hw.le)]
  rw [← div_eq_mul_inv]
  exact (div_le_one hw).2 ha

def angularDerivative (T : ℝ) [Fact (0 < T)] : Seq →L[ℂ] CircleL2 T :=
  (fourierEquiv T).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (diagonal dmult 1 zero_le_one dmult_bound)

theorem derivative_coeff (T : ℝ) [Fact (0 < T)] (f : Seq) (n : ℤ) :
    fourierCoeff (angularDerivative T f) n =
      Complex.I*(n:ℂ)*fourierCoeff (inclusion T f) n := by
  rw [← fourierBasis_repr]
  change fourierEquiv T ((fourierEquiv T).symm
    (diagonal dmult 1 zero_le_one dmult_bound f)) n = _
  rw [LinearIsometryEquiv.apply_symm_apply,diagonal_apply,coefficient_inclusion,dmult]
  ring

theorem multiplier_sq_identity (n : ℤ) :
    ‖mult n‖^2+‖dmult n‖^2 = 1 := by
  have hw := weight_pos n
  have hs : weight n ^ 2 = 1+(n:ℝ)^2 := by
    unfold weight
    exact Real.sq_sqrt (by positivity)
  unfold dmult mult
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hw.le)]
  rw [mul_pow,sq_abs]
  field_simp [hw.ne'] <;> nlinarith

theorem coefficient_energy_identity (f : Seq) (n : ℤ) :
    ‖smoothing f n‖^2+
      ‖diagonal dmult 1 zero_le_one dmult_bound f n‖^2 = ‖f n‖^2 := by
  rw [smoothing_apply,diagonal_apply,norm_mul,norm_mul,mul_pow,mul_pow,
    ← add_mul,multiplier_sq_identity,one_mul]

theorem spectral_energy_identity (T : ℝ) [Fact (0 < T)] (f : Seq) :
    ‖inclusion T f‖^2+‖angularDerivative T f‖^2 = ‖f‖^2 := by
  change ‖(fourierEquiv T).symm (smoothing f)‖^2+
    ‖(fourierEquiv T).symm (diagonal dmult 1 zero_le_one dmult_bound f)‖^2 = ‖f‖^2
  simp only [LinearIsometryEquiv.norm_map]
  rw [sq_norm (smoothing f),sq_norm (diagonal dmult 1 zero_le_one dmult_bound f),sq_norm f,
    ← (sq_summable (smoothing f)).tsum_add
      (sq_summable (diagonal dmult 1 zero_le_one dmult_bound f))]
  exact tsum_congr (coefficient_energy_identity f)

def physicalDerivative (T : ℝ) [Fact (0 < T)] : Seq →L[ℂ] CircleL2 T :=
  ((2*Real.pi/T:ℝ):ℂ) • angularDerivative T

theorem physical_coeff (T : ℝ) [Fact (0 < T)] (f : Seq) (n : ℤ) :
    (@fourierBasis T inferInstance).repr (physicalDerivative T f) n =
      ((2*Real.pi/T:ℝ):ℂ)*Complex.I*(n:ℂ)*fourierCoeff (inclusion T f) n := by
  unfold physicalDerivative
  simp only [ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [fourierBasis_repr,derivative_coeff]
  ring

end Manuscript15.PeriodicFourierDerivative20261202
#print axioms Manuscript15.PeriodicFourierDerivative20261202.dmult_bound
#print axioms Manuscript15.PeriodicFourierDerivative20261202.derivative_coeff
#print axioms Manuscript15.PeriodicFourierDerivative20261202.multiplier_sq_identity
#print axioms Manuscript15.PeriodicFourierDerivative20261202.coefficient_energy_identity
#print axioms Manuscript15.PeriodicFourierDerivative20261202.spectral_energy_identity
#print axioms Manuscript15.PeriodicFourierDerivative20261202.physical_coeff
