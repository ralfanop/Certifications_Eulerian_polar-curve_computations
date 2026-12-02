import Manuscript15.PeriodicFourierDerivative20261202

/-! Exact Green identity on the complete periodic spectral H1 model.
The identity holds for arbitrary square-summable energy parameters,
not merely finite Fourier sums. Classical test-function identification
of the weak derivative is a further step. -/
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicSpectralGreen20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202

variable (T : ℝ) [Fact (0 < T)]

theorem angular_repr (f : Seq) (n : ℤ) :
    fourierEquiv T (angularDerivative T f) n =
      Complex.I*(n:ℂ)*fourierEquiv T (inclusion T f) n := by
  change (@fourierBasis T inferInstance).repr (angularDerivative T f) n =
    Complex.I*(n:ℂ)*(@fourierBasis T inferInstance).repr (inclusion T f) n
  rw [fourierBasis_repr,fourierBasis_repr,derivative_coeff]

theorem mode_skew (n : ℤ) (x y : ℂ) :
    ⟪Complex.I*(n:ℂ)*x,y⟫_ℂ = -⟪x,Complex.I*(n:ℂ)*y⟫_ℂ := by
  change ⟪(Complex.I*(n:ℂ)) • x,y⟫_ℂ = -⟪x,(Complex.I*(n:ℂ)) • y⟫_ℂ
  rw [inner_smul_left,inner_smul_right]
  have hc : (starRingEnd ℂ) (Complex.I*(n:ℂ)) = -(Complex.I*(n:ℂ)) := by
    simp [map_mul]
  rw [hc]
  ring

theorem angular_green (f g : Seq) :
    ⟪angularDerivative T f,inclusion T g⟫_ℂ =
      -⟪inclusion T f,angularDerivative T g⟫_ℂ := by
  rw [← (fourierEquiv T).inner_map_map (angularDerivative T f) (inclusion T g),
    ← (fourierEquiv T).inner_map_map (inclusion T f) (angularDerivative T g),
    lp.inner_eq_tsum,lp.inner_eq_tsum,← tsum_neg]
  apply tsum_congr
  intro n
  rw [angular_repr T f n,angular_repr T g n]
  exact mode_skew n _ _

theorem physical_green (f g : Seq) :
    ⟪physicalDerivative T f,inclusion T g⟫_ℂ =
      -⟪inclusion T f,physicalDerivative T g⟫_ℂ := by
  let c : ℝ := 2*Real.pi/T
  change ⟪(c:ℂ) • angularDerivative T f,inclusion T g⟫_ℂ =
    -⟪inclusion T f,(c:ℂ) • angularDerivative T g⟫_ℂ
  rw [inner_smul_left,inner_smul_right,angular_green]
  have hc : (starRingEnd ℂ) (c:ℂ) = (c:ℂ) := by simp
  rw [hc]
  ring

theorem physical_derivative_zero_mode (f : Seq) :
    (@fourierBasis T inferInstance).repr (physicalDerivative T f) 0 = 0 := by
  rw [physical_coeff]
  simp

end Manuscript15.PeriodicSpectralGreen20261202
#print axioms Manuscript15.PeriodicSpectralGreen20261202.angular_repr
#print axioms Manuscript15.PeriodicSpectralGreen20261202.mode_skew
#print axioms Manuscript15.PeriodicSpectralGreen20261202.angular_green
#print axioms Manuscript15.PeriodicSpectralGreen20261202.physical_green
#print axioms Manuscript15.PeriodicSpectralGreen20261202.physical_derivative_zero_mode
