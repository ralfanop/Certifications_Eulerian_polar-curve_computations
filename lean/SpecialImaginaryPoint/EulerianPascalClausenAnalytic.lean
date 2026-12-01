import SpecialImaginaryPoint.EulerianPascalClausenFormal
import SpecialImaginaryPoint.EulerianPascalClausenConvolution

/-! M14.130 (258–259). Extract the actual coefficients from the
certified formal Clausen identity; evaluate the Cauchy product and
establish absolute convergence for the substituted analytic series. -/
open scoped BigOperators PowerSeries
open Finset.HasAntidiagonal
noncomputable section
namespace Manuscript14PascalClausenAnalytic
open Manuscript14PascalClausenFormal
open Manuscript14PascalComplexPeriod
set_option maxHeartbeats 3000000

local notation "Xₛ" => (PowerSeries.X : PS)
local notation "cf" => (PowerSeries.coeff (R:=ℂ))

theorem one_sub_power (k : ℕ) :
    (1-Xₛ)^k = ∑ j∈Finset.range (k+1),
      PowerSeries.C ((-1:ℂ)^j*(k.choose j:ℂ))*Xₛ^j := by
  rw [sub_eq_add_neg,add_comm,add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [one_pow,mul_one,neg_pow]
  have hC : PowerSeries.C ((-1:ℂ)^j*(k.choose j:ℂ)) =
      (-1:PS)^j*(k.choose j:PS) := by simp
  rw [hC]
  ring

theorem one_sub_power_coeff (k j : ℕ) :
    cf j ((1-Xₛ)^k)=(-1:ℂ)^j*(k.choose j:ℂ) := by
  rw [one_sub_power,map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  by_cases hj : j≤k
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
  · rw [Nat.choose_eq_zero_of_lt (by omega : k<j)]
    simp only [Nat.cast_zero,mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hne : j≠i := by omega
    simp [hne]

theorem subst_power_coeff (k n : ℕ) :
    cf n (substArg^k)=
      if k≤n then (4:ℂ)^k*(-1:ℂ)^(n-k)*(k.choose (n-k):ℂ) else 0 := by
  have h : substArg^k=PowerSeries.C ((4:ℂ)^k)*(Xₛ^k*(1-Xₛ)^k) := by
    unfold substArg A
    simp only [map_pow]
    have h4 : PowerSeries.C (4:ℂ)=(4:PS) := by simp
    rw [h4]
    ring
  rw [h,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  split_ifs with hk
  · rw [one_sub_power_coeff]
    ring
  · simp

theorem transformed_coeff (n : ℕ) :
    cf n (T hSeries)=
      ∑ k∈Finset.range (n+1),
        cubeCoeff k*(4:ℂ)^k*(-1:ℂ)^(n-k)*(k.choose (n-k):ℂ) := by
  unfold T
  rw [coe_substAlgHom,PowerSeries.coeff_subst' substArg_hasSubst]
  rw [finsum_eq_sum_of_support_subset _ (s:=Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn : k≤n := by have := Finset.mem_range.mp hk; omega
    rw [subst_power_coeff,if_pos hkn]
    simp [hSeries,PowerSeries.coeff_mk,smul_eq_mul]
    ring
  · intro k hk
    rw [Finset.mem_coe,Finset.mem_range]
    by_contra hn
    have hkn : ¬k≤n := by omega
    have hz : cf k hSeries • cf n (substArg^k)=0 := by
      rw [subst_power_coeff,if_neg hkn,smul_zero]
    exact hk hz

theorem normalized_convolution (n : ℕ) :
    (∑ k∈Finset.range (n+1), coeff k*coeff (n-k)) =
      ∑ k∈Finset.range (n+1),
        cubeCoeff k*(4:ℂ)^k*(-1:ℂ)^(n-k)*(k.choose (n-k):ℂ) := by
  have h := congrArg (cf n) formal_clausen
  rw [transformed_coeff,pow_two,PowerSeries.coeff_mul] at h
  simp only [fSeries,PowerSeries.coeff_mk] at h
  simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ] using h

theorem coefficient_scaling_left (n k : ℕ) (hk : k≤n) :
    (16:ℂ)^n*(coeff k*coeff (n-k)) =
      (Nat.centralBinom k:ℂ)^2*(Nat.centralBinom (n-k):ℂ)^2 := by
  rw [coeff_complex_formula,coeff_complex_formula,
    show (16:ℂ)^n=16^k*16^(n-k) by rw [← pow_add]; congr 1; omega]
  field_simp

theorem coefficient_scaling_right (n k : ℕ) (hk : k≤n) :
    (16:ℂ)^n*(cubeCoeff k*(4:ℂ)^k*(-1:ℂ)^(n-k)*(k.choose (n-k):ℂ)) =
      (-16:ℂ)^(n-k)*(k.choose (n-k):ℂ)*(Nat.centralBinom k:ℂ)^3 := by
  unfold cubeCoeff
  rw [show (16:ℂ)^n=16^k*16^(n-k) by rw [← pow_add]; congr 1; omega,
      show (64:ℂ)^k=16^k*4^k by rw [← mul_pow]; norm_num,
      show (-16:ℂ)^(n-k)=(-1:ℂ)^(n-k)*16^(n-k) by rw [← mul_pow]; norm_num]
  field_simp <;> ring

theorem eq259_integer_convolution (n : ℕ) :
    (∑ k∈Finset.range (n+1), (Nat.centralBinom k:ℤ)^2*(Nat.centralBinom (n-k):ℤ)^2) =
      ∑ k∈Finset.range (n+1),
        (-16:ℤ)^(n-k)*(k.choose (n-k):ℤ)*(Nat.centralBinom k:ℤ)^3 := by
  have h := congrArg (fun z:ℂ=>16^n*z) (normalized_convolution n)
  simp only [Finset.mul_sum] at h
  have hL : (∑ k∈Finset.range (n+1), (16:ℂ)^n*(coeff k*coeff (n-k))) =
      ∑ k∈Finset.range (n+1), (Nat.centralBinom k:ℂ)^2*(Nat.centralBinom (n-k):ℂ)^2 := by
    apply Finset.sum_congr rfl
    intro k hk
    exact coefficient_scaling_left n k (by have := Finset.mem_range.mp hk; omega)
  have hR : (∑ k∈Finset.range (n+1), (16:ℂ)^n*(cubeCoeff k*(4:ℂ)^k*(-1:ℂ)^(n-k)*(k.choose (n-k):ℂ))) =
      ∑ k∈Finset.range (n+1), (-16:ℂ)^(n-k)*(k.choose (n-k):ℂ)*(Nat.centralBinom k:ℂ)^3 := by
    apply Finset.sum_congr rfl
    intro k hk
    exact coefficient_scaling_right n k (by have := Finset.mem_range.mp hk; omega)
  rw [hL,hR] at h
  exact_mod_cast h

theorem cubeCoeff_norm (k : ℕ) : ‖cubeCoeff k‖≤1 := by
  unfold cubeCoeff
  rw [norm_div,norm_pow,norm_pow,Complex.norm_natCast,show ‖(64:ℂ)‖=64 by norm_num]
  apply (div_le_one (by positivity)).2
  have h : (Nat.centralBinom k:ℝ)≤4^k := by exact_mod_cast Nat.centralBinom_le_four_pow k
  calc
    _ ≤ ((4:ℝ)^k)^3 := by gcongr
    _ = _ := by rw [← pow_mul,mul_comm k 3,pow_mul]; norm_num

theorem cube_series_summable (w : ℂ) (hw : ‖w‖<1) :
    Summable (fun k:ℕ=>cubeCoeff k*w^k) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw)
  intro k
  rw [norm_mul,norm_pow]
  simpa using mul_le_mul_of_nonneg_right (cubeCoeff_norm k) (pow_nonneg (norm_nonneg w) k)

theorem period_square_cauchy (z : ℂ) (hz : ‖z‖<1) :
    period z^2 = ∑' n:ℕ,
      (∑ k∈Finset.range (n+1), coeff k*coeff (n-k))*z^n := by
  have hnorm : Summable (fun k:ℕ=>‖coeff k*z^k‖) := by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (summable_geometric_of_lt_one (norm_nonneg z) hz)
    intro k
    rw [norm_mul,norm_pow]
    simpa using mul_le_mul_of_nonneg_right (coeff_norm_le_one k) (pow_nonneg (norm_nonneg z) k)
  unfold period
  rw [pow_two,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm]
  apply tsum_congr
  intro n
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k≤n := by have := Finset.mem_range.mp hk; omega
  rw [show z^n=z^k*z^(n-k) by rw [← pow_add]; congr 1; omega]
  ring

theorem period_square_transformed_coefficients (z : ℂ) (hz : ‖z‖<1) :
    period z^2 = ∑' n:ℕ,
      (∑ k∈Finset.range (n+1),
        cubeCoeff k*(4:ℂ)^k*(-1:ℂ)^(n-k)*(k.choose (n-k):ℂ))*z^n := by
  rw [period_square_cauchy z hz]
  exact tsum_congr (fun n=>congrArg (fun a:ℂ=>a*z^n) (normalized_convolution n))

theorem transformed_row_absolute_bound (z : ℂ) (k : ℕ) :
    (∑ j∈Finset.range (k+1),
      ‖cubeCoeff k*(4*z)^k*((-z)^j)*(k.choose j:ℂ)‖) ≤
      (4*‖z‖*(1+‖z‖))^k := by
  calc
    _ ≤ ∑ j∈Finset.range (k+1), (4*‖z‖)^k*‖z‖^j*(k.choose j:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul,norm_pow,norm_neg,Complex.norm_natCast]
      rw [show ‖(4:ℂ)‖=4 by norm_num]
      have h := mul_le_mul_of_nonneg_right (cubeCoeff_norm k) (show 0≤(4*‖z‖)^k by positivity)
      gcongr
      simpa using h
    _ = (4*‖z‖)^k*(1+‖z‖)^k := by
      rw [← Finset.mul_sum]
      congr 1
      rw [add_comm,add_pow]
      apply Finset.sum_congr rfl
      intro j hj
      rw [one_pow,mul_one]
    _ = _ := by rw [mul_pow]

#print axioms Manuscript14PascalClausenAnalytic.one_sub_power
#print axioms Manuscript14PascalClausenAnalytic.one_sub_power_coeff
#print axioms Manuscript14PascalClausenAnalytic.subst_power_coeff
#print axioms Manuscript14PascalClausenAnalytic.transformed_coeff
#print axioms Manuscript14PascalClausenAnalytic.normalized_convolution
#print axioms Manuscript14PascalClausenAnalytic.coefficient_scaling_left
#print axioms Manuscript14PascalClausenAnalytic.coefficient_scaling_right
#print axioms Manuscript14PascalClausenAnalytic.eq259_integer_convolution
#print axioms Manuscript14PascalClausenAnalytic.cubeCoeff_norm
#print axioms Manuscript14PascalClausenAnalytic.cube_series_summable
#print axioms Manuscript14PascalClausenAnalytic.period_square_cauchy
#print axioms Manuscript14PascalClausenAnalytic.period_square_transformed_coefficients
#print axioms Manuscript14PascalClausenAnalytic.transformed_row_absolute_bound
end Manuscript14PascalClausenAnalytic
