import SpecialImaginaryPoint.EulerianQuaternionBetaIdentification
import SpecialImaginaryPoint.EulerianPisotPadeArithmetic
import SpecialImaginaryPoint.EulerianStieltjesJensenBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Explicit remaining printed limits, with no new analytic assumptions.
Equations (315), (325), (326), and (332) of M14.125. -/
namespace M14.EulerianSpin
noncomputable section
open Filter
open scoped Topology

theorem pade_error_normalized (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    |padeIter r n - (1-r)| / r^(n+1) =
      (1-r^2)/(1-(-r)^(n+2)) := by
  have hd := padeDen_pos r hr hr1 n
  have hp : 0 < 1-r^2 := by nlinarith
  rw [padeIter_error r hr hr1 n,abs_div,abs_mul,abs_mul,abs_of_pos hp,
    abs_pow,abs_neg,abs_of_pos hr,abs_of_pos hd]
  rw [pow_succ r n]
  field_simp [hr.ne',hd.ne'] <;> ring

theorem pade_error_normalized_limit (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => |padeIter r n - (1-r)|/r^(n+1)) atTop
      (𝓝 (1-r^2)) := by
  simp_rw [pade_error_normalized r hr hr1]
  have hn : ‖-r‖ < 1 := by rw [Real.norm_eq_abs,abs_neg,abs_of_pos hr]; exact hr1
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  have h1 : Tendsto (fun n : ℕ => (-r)^(n+1)) atTop (𝓝 0) := by
    simpa [pow_succ] using h.mul_const (-r)
  have h2 : Tendsto (fun n : ℕ => (-r)^(n+2)) atTop (𝓝 0) := by
    simpa [pow_succ] using h1.mul_const (-r)
  have hh : Tendsto (fun n : ℕ => (1-r^2)/(1-(-r)^(n+2))) atTop
      (𝓝 ((1-r^2)/(1-0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub h2) (by norm_num)
  simpa using hh

theorem pisot_pade_error_limit (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ =>
      |padeIter (pisotConj m) n -
        haarTransform (2/((m:ℝ)-1))| / (pisotConj m)^(n+1))
      atTop (𝓝 (1-(pisotConj m)^2)) := by
  have h0 := pisot_conj_pos m hm
  have h1 : pisotConj m < 1 := by linarith [pisot_conj_lt_half m hm]
  have he := haarTransform_exact (pisotConj m) h0 h1
  rw [pisot_parameter m hm] at he
  rw [he]
  exact pade_error_normalized_limit _ h0 h1

theorem jacobi_pade_all_nonneg (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    jacobiSpectralScalar (n+1) s = padeIter (haarPadeParameter s) n := by
  rcases eq_or_lt_of_le hs with h|h
  · subst s
    have he : haarPadeParameter 0 = 0 := by norm_num [haarPadeParameter]
    rw [he,padeIter_zero_parameter,jacobi_spectralScalar_zero _ (by omega)]
  · have hr := haarPadeParameter_pos_lt_one s h
    have he := jacobi_pade_exact (haarPadeParameter s) hr.1 hr.2 n
    rwa [haarPadeParameter_inverse s hs] at he

theorem jacobi_matrix_pade_all_nonneg (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ((jacobiShift (n+1) s)⁻¹) ⟨0,by omega⟩ ⟨0,by omega⟩ =
      padeIter (haarPadeParameter s) n := by
  rw [jacobi_resolvent_entry _ _ hs,jacobi_pade_all_nonneg s hs n]

theorem catalan_taylor_succ (j : ℝ) (N : ℕ) :
    catalanSpinTaylor j (N+1) =
      catalanSpinTaylor j N + (-1:ℝ)^(N+1)*catMoment (N+1)/j^(N+1) := by
  unfold catalanSpinTaylor
  rw [Finset.sum_range_succ]
  ring

theorem spin_reference_minus_one_tendsto :
    Tendsto (fun j : ℝ => spinReference j-1) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ)] with j hj
  change j ≤ spinReference j-1
  unfold spinReference
  linarith [Real.sqrt_nonneg (j*(j+1))]

theorem spin_scaled_exponential_majorant (j : ℝ) (hj : 1 ≤ j) (N : ℕ) :
    j^(N+1)*(spinReference j^2/(Real.exp (spinReference j-1)-1)) ≤
      4*((spinReference j-1)^(N+3)/(Real.exp (spinReference j-1)-1)) := by
  let R := spinReference j
  have hR : 4 < R := spinReference_gt_four j (by linarith)
  have hjR : j ≤ R-1 := by
    dsimp [R,spinReference]
    linarith [Real.sqrt_nonneg (j*(j+1))]
  have hden : 0 < Real.exp (R-1)-1 := by
    have h := Real.exp_lt_exp.mpr (show (0:ℝ) < R-1 by linarith)
    rw [Real.exp_zero] at h
    linarith
  have hp : j^(N+1) ≤ (R-1)^(N+1) :=
    pow_le_pow_left₀ (by linarith) hjR _
  have hq : R^2 ≤ 4*(R-1)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ R-2 by linarith)
      (show 0 ≤ 3*R-2 by linarith)]
  have hm := mul_le_mul hp hq (sq_nonneg R) (pow_nonneg (show 0 ≤ R-1 by linarith) _)
  change j^(N+1)*(R^2/(Real.exp (R-1)-1)) ≤
      4*((R-1)^(N+3)/(Real.exp (R-1)-1))
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hden.le
  calc
    j^(N+1)*R^2 ≤ (R-1)^(N+1)*(4*(R-1)^2) := hm
    _ = 4*(R-1)^(N+3) := by rw [show N+3=N+1+2 by omega, pow_add (R-1) (N+1) 2]; ring

theorem spin_scaled_exponential_tendsto (N : ℕ) :
    Tendsto (fun j : ℝ =>
      j^(N+1)*(spinReference j^2/(Real.exp (spinReference j-1)-1)))
      atTop (𝓝 0) := by
  have h := (Real.tendsto_div_pow_mul_exp_add_atTop 1 (-1) (N+3)
    (by norm_num)).comp spin_reference_minus_one_tendsto
  have h' : Tendsto (fun j : ℝ =>
      4*((spinReference j-1)^(N+3)/(Real.exp (spinReference j-1)-1)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def,sub_eq_add_neg] using h.const_mul (4:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with j hj
    have hR := spinReference_gt_four j (by linarith)
    have hd : 0 < Real.exp (spinReference j-1)-1 := by
      have he := Real.exp_lt_exp.mpr (show (0:ℝ)<spinReference j-1 by linarith)
      rw [Real.exp_zero] at he
      linarith
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with j hj
    exact spin_scaled_exponential_majorant j hj N

theorem spin_scaled_next_error (j : ℝ) (hj : 1 ≤ j) (N : ℕ) :
    |j^(N+1)*(spinCritical j-catalanSpinTaylor j (N+1))| ≤
      catMoment (N+2)/j +
      j^(N+1)*(spinReference j^2/(Real.exp (spinReference j-1)-1)) := by
  have hjp : 0 < j := by linarith
  have he := spin_catalan_total_error j (by linarith) (N+1)
  have hp : 0 ≤ j^(N+1) := by positivity
  rw [abs_mul,abs_of_nonneg hp]
  calc
    _ ≤ j^(N+1)*(catMoment (N+2)/j^(N+1+1) +
      spinReference j^2/(Real.exp (spinReference j-1)-1)) :=
      mul_le_mul_of_nonneg_left he.le hp
    _ = _ := by
      rw [mul_add,pow_succ j (N+1)]
      congr 1
      field_simp [hjp.ne'] <;> ring

theorem spin_scaled_next_error_tendsto (N : ℕ) :
    Tendsto (fun j : ℝ => j^(N+1)*(spinCritical j-catalanSpinTaylor j (N+1)))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun j : ℝ => catMoment (N+2)/j) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun j : ℝ => j⁻¹) atTop (𝓝 0)).const_mul (catMoment (N+2))
  have h := h0.add (spin_scaled_exponential_tendsto N)
  have hh : Tendsto (fun j : ℝ => catMoment (N+2)/j +
      j^(N+1)*(spinReference j^2/(Real.exp (spinReference j-1)-1))) atTop (𝓝 0) := by
    simpa using h
  have hl := hh.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hl) hh
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with j hj
    linarith only [(abs_le.mp (spin_scaled_next_error j hj N)).1]
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with j hj
    exact (abs_le.mp (spin_scaled_next_error j hj N)).2

/-- Printed Eq. (315), real spin parameter, not just a subsequence. -/
theorem spin_catalan_signed_asymptotic (N : ℕ) :
    Tendsto (fun j : ℝ => j^(N+1)*(spinCritical j-catalanSpinTaylor j N))
      atTop (𝓝 ((-1:ℝ)^(N+1)*catMoment (N+1))) := by
  have h := (spin_scaled_next_error_tendsto N).add_const ((-1:ℝ)^(N+1)*catMoment (N+1))
  have hh : Tendsto (fun j : ℝ => j^(N+1)*(spinCritical j-catalanSpinTaylor j (N+1))
      + (-1:ℝ)^(N+1)*catMoment (N+1)) atTop
      (𝓝 ((-1:ℝ)^(N+1)*catMoment (N+1))) := by simpa using h
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with j hj
  rw [catalan_taylor_succ]
  have hjp : 0 < j := by linarith
  field_simp [hjp.ne'] <;> ring

#print axioms pade_error_normalized
#print axioms pade_error_normalized_limit
#print axioms pisot_pade_error_limit
#print axioms jacobi_pade_all_nonneg
#print axioms jacobi_matrix_pade_all_nonneg
#print axioms catalan_taylor_succ
#print axioms spin_reference_minus_one_tendsto
#print axioms spin_scaled_exponential_majorant
#print axioms spin_scaled_exponential_tendsto
#print axioms spin_scaled_next_error
#print axioms spin_scaled_next_error_tendsto
#print axioms spin_catalan_signed_asymptotic
end
end M14.EulerianSpin
