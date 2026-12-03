import UniformLanczos.ActualWeightedTailBridge
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Polynomial Finset Set MeasureTheory
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualParityMultiplication20261130
namespace UniformLanczos.ActualLegendreEndpoint20261202

def shiftedUnit (j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2*(j:ℝ)+1)*Polynomial.aeval x (Polynomial.shiftedLegendre j)

theorem shifted_value_zero (j : ℕ) :
    Polynomial.aeval (0:ℝ) (Polynomial.shiftedLegendre j)=1 := by
  rw [← Polynomial.coeff_zero_eq_aeval_zero']
  simp [Polynomial.coeff_shiftedLegendre]

theorem shifted_value_one (j : ℕ) :
    Polynomial.aeval (1:ℝ) (Polynomial.shiftedLegendre j)=(-1:ℝ)^j := by
  rw [Polynomial.shiftedLegendre_eval_symm j (1:ℝ),sub_self,shifted_value_zero,mul_one]

theorem shifted_unit_endpoint_square (j : ℕ) :
    shiftedUnit j 1^2=2*(j:ℝ)+1 := by
  unfold shiftedUnit
  rw [shifted_value_one,mul_pow,Real.sq_sqrt (by positivity)]
  rw [← pow_mul,show j*2=2*j by omega,pow_mul]
  norm_num

/-- Exact Christoffel sum at the endpoint of [0,1]. -/
theorem endpoint_christoffel (n : ℕ) :
    (∑ j ∈ range (n+1),shiftedUnit j 1^2)=((n:ℝ)+1)^2 := by
  induction n with
  | zero => simp [shifted_unit_endpoint_square]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,shifted_unit_endpoint_square]
    push_cast
    ring

/-- Endpoint evaluation of a finite shifted-Legendre expansion.
The integral identification of the coefficient square sum is a separate
analytic obligation, not a hypothesis equivalent to this inequality. -/
theorem endpoint_expansion_bound (n : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ range (n+1),a j*shiftedUnit j 1)^2 ≤
      ((n:ℝ)+1)^2*∑ j ∈ range (n+1),a j^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (range (n+1)) a (fun j => shiftedUnit j 1)
  rw [endpoint_christoffel] at h
  simpa only [mul_comm] using h

/-- For the actual normalized family the reflection of the squared
polynomial is identical pointwise, so the negative-endpoint Legendre
inequality follows from the positive-endpoint one. -/
theorem actual_square_even (M : ℕ) (hM : 4≤M) (n : ℕ) (x : ℝ) :
    actualPoly M hM n (-x)^2=actualPoly M hM n x^2 := by
  unfold actualPoly normalized P
  simp only [Polynomial.eval_smul,smul_eq_mul]
  rw [actual_family_parity M hM n x]
  have hsign : ((-1:ℝ)^n)^2=1 := by
    rw [← pow_mul,show n*2=2*n by omega,pow_mul]
    norm_num
  simp only [mul_pow,hsign,one_mul]

theorem negative_endpoint_of_positive (M : ℕ) (hM : 4≤M) (n : ℕ)
    {s x : ℝ} (h :
      actualPoly M hM n x^2 ≤ ((n:ℝ)+1)^2/(x-s)*
        ∫ y in s..x,actualPoly M hM n y^2) :
    actualPoly M hM n (-x)^2 ≤ ((n:ℝ)+1)^2/(x-s)*
      ∫ y in s..x,actualPoly M hM n (-y)^2 := by
  simp_rw [actual_square_even M hM n]
  exact h

end UniformLanczos.ActualLegendreEndpoint20261202
#print axioms UniformLanczos.ActualLegendreEndpoint20261202.shifted_value_zero
#print axioms UniformLanczos.ActualLegendreEndpoint20261202.shifted_value_one
#print axioms UniformLanczos.ActualLegendreEndpoint20261202.shifted_unit_endpoint_square
#print axioms UniformLanczos.ActualLegendreEndpoint20261202.endpoint_christoffel
#print axioms UniformLanczos.ActualLegendreEndpoint20261202.endpoint_expansion_bound
#print axioms UniformLanczos.ActualLegendreEndpoint20261202.actual_square_even
#print axioms UniformLanczos.ActualLegendreEndpoint20261202.negative_endpoint_of_positive
