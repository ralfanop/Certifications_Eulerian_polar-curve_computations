import Manuscript15.EulerianOctantGolden20261203
import Mathlib.Analysis.Analytic.Binomial

noncomputable section
namespace Manuscript15.EulerianOctantSeries20261204
open Manuscript15.EulerianOctantGolden20261203

theorem central_half_choose (m : ℕ) :
    Ring.choose ((m:ℂ)-1/2) m = (Nat.centralBinom m : ℂ)/4^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Ring.choose_smul_choose ((m:ℂ)+1/2)
      (n := m+1) (k := 1) (by omega)
    rw [Nat.choose_one_right,Nat.add_sub_cancel,Ring.choose_one_right,nsmul_eq_mul] at h
    push_cast at h
    have he : (m:ℂ)+1/2-1=(m:ℂ)-1/2 := by ring
    rw [he,ih] at h
    have hc : ((m:ℂ)+1) * (Nat.centralBinom (m+1):ℂ) =
      2*(2*(m:ℂ)+1)*(Nat.centralBinom m:ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hm : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hp : (4:ℂ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [Nat.cast_succ,show (m:ℂ)+1-1/2=(m:ℂ)+1/2 by ring,pow_succ]
    apply (mul_left_cancel₀ hm)
    rw [h]
    simp only [← mul_div_assoc]
    rw [hc]
    field_simp [hp] <;> ring

theorem central_series (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ => (Nat.centralBinom m : ℂ)/4^m*w^(2*m))
      (1/(1-w^2)^((1/2):ℂ)) := by
  have hnorm : ‖w^2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg w]
  have hb : w^2 ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,dist_zero_right]
    exact hnorm
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1/2:ℂ)).hasSum_sub hb
  have he : (fun m : ℕ => (FormalMultilinearSeries.ofScalars ℂ
      (fun n : ℕ => Ring.choose ((1/2:ℂ)+(n:ℂ)-1) n)) m
      (fun _ => w^2-0)) =
      (fun m : ℕ => (Nat.centralBinom m : ℂ)/4^m*w^(2*m)) := by
    funext m
    have hc : Ring.choose ((2:ℂ)⁻¹ + (m:ℂ) - 1) m =
        (Nat.centralBinom m : ℂ)/4^m := by
      rw [show (2:ℂ)⁻¹ + (m:ℂ) - 1 = (m:ℂ)-1/2 by ring]
      exact central_half_choose m
    simp [FormalMultilinearSeries.ofScalars, pow_mul, smul_eq_mul, hc]
  rw [← he]
  exact h

theorem octant_series (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ => (-1:ℂ)^m/(16:ℂ)^m *
      (Nat.choose (2*m) m : ℂ) * (2*Complex.I*w)^(2*m))
      (1/(1-w^2)^((1/2):ℂ)) := by
  have he : (fun m : ℕ => (-1:ℂ)^m/(16:ℂ)^m *
      (Nat.choose (2*m) m : ℂ) * (2*Complex.I*w)^(2*m)) =
      (fun m : ℕ => (Nat.centralBinom m : ℂ)/4^m*w^(2*m)) := by
    funext m
    rw [catalan_term]
    rfl
  rw [he]
  exact central_series w hw

theorem golden_series :
    HasSum (fun m : ℕ => (-1:ℂ)^m/(16:ℂ)^m *
      (Nat.choose (2*m) m : ℂ) * (2*Complex.I*Complex.sin (thetaStar/2))^(2*m))
      (1/(1-(Complex.sin (thetaStar/2))^2)^((1/2):ℂ)) := by
  apply octant_series
  rw [golden_sine,norm_div,Complex.norm_I]
  norm_num

end Manuscript15.EulerianOctantSeries20261204

#print axioms Manuscript15.EulerianOctantSeries20261204.central_half_choose
#print axioms Manuscript15.EulerianOctantSeries20261204.central_series
#print axioms Manuscript15.EulerianOctantSeries20261204.octant_series
#print axioms Manuscript15.EulerianOctantSeries20261204.golden_series

namespace Manuscript15.EulerianOctantSeries20261204

open Polynomial
open Manuscript15.EulerianOctant20261203
open Manuscript15.EulerianOctantGolden20261203

/-- Literal centred row transform (458); n-1 is the ordinary row centre. -/
def centeredFourier (p : ℂ[X]) (n k : ℕ) (theta : ℂ) : ℂ :=
  Complex.exp (-Complex.I * ((n+k-1:ℕ):ℂ) * theta / 2) *
    (row p k).eval (Complex.exp (Complex.I*theta))

theorem centered_exp_multiplier (theta : ℂ) :
    Complex.exp (-Complex.I*theta/2) * (Complex.exp (Complex.I*theta)-1) =
      2*Complex.I*Complex.sin (theta/2) := by
  have h : Complex.exp (-Complex.I*theta/2)*Complex.exp (Complex.I*theta) =
      Complex.exp (theta/2*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [mul_sub, mul_one, h, Complex.sin]
  rw [show -Complex.I*theta/2 = -(theta/2)*Complex.I by ring]
  linear_combination (Complex.exp (theta/2*Complex.I) -
    Complex.exp (-(theta/2)*Complex.I)) * Complex.I_sq

theorem centered_exp_power (theta : ℂ) (k : ℕ) :
    Complex.exp (-Complex.I*(k:ℂ)*theta/2) =
      Complex.exp (-Complex.I*theta/2)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,show -Complex.I*((k:ℂ)+1)*theta/2 =
      -Complex.I*(k:ℂ)*theta/2 + (-Complex.I*theta/2) by ring,
      Complex.exp_add,ih,pow_succ]

theorem fourier_factor (p : ℂ[X]) (n k : ℕ) (hn : 1 ≤ n) (theta : ℂ) :
    centeredFourier p n k theta =
      (2*Complex.I*Complex.sin (theta/2))^k * centeredFourier p n 0 theta := by
  have hnk : n+k-1 = n-1+k := by omega
  unfold centeredFourier
  rw [hnk, Nat.cast_add, Nat.add_zero, row_eval, row]
  rw [show -Complex.I*(((n-1:ℕ):ℂ)+(k:ℂ))*theta/2 =
    -Complex.I*((n-1:ℕ):ℂ)*theta/2 + -Complex.I*(k:ℂ)*theta/2 by ring,
    Complex.exp_add, centered_exp_power theta k, ← centered_exp_multiplier, mul_pow]
  ring

theorem fourier_quotient (p : ℂ[X]) (n k : ℕ) (hn : 1 ≤ n) (theta : ℂ)
    (hd : centeredFourier p n 0 theta ≠ 0) :
    centeredFourier p n k theta / centeredFourier p n 0 theta =
      (2*Complex.I*Complex.sin (theta/2))^k := by
  rw [fourier_factor p n k hn theta]
  exact mul_div_cancel_right₀ _ hd

theorem fourier_entire_extension (p : ℂ[X]) (n k : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ theta, centeredFourier p n k theta = f theta * centeredFourier p n 0 theta) ∧
      (∀ theta, centeredFourier p n 0 theta ≠ 0 →
        centeredFourier p n k theta / centeredFourier p n 0 theta = f theta) := by
  refine ⟨fun theta => (2*Complex.I*Complex.sin (theta/2))^k, ?_, ?_, ?_⟩
  · fun_prop
  · exact fourier_factor p n k hn
  · exact fourier_quotient p n k hn

theorem fourier_series_extension (theta : ℂ) (hw : ‖Complex.sin (theta/2)‖ < 1) :
    HasSum (fun m : ℕ => (-1:ℂ)^m/(16:ℂ)^m *
      (Nat.choose (2*m) m : ℂ) * (2*Complex.I*Complex.sin (theta/2))^(2*m))
      (1/(1-(Complex.sin (theta/2))^2)^((1/2):ℂ)) :=
  octant_series _ hw

theorem fourier_series_literal (p : ℂ[X]) (n : ℕ) (hn : 1 ≤ n) (theta : ℂ)
    (hd : centeredFourier p n 0 theta ≠ 0) (hw : ‖Complex.sin (theta/2)‖ < 1) :
    HasSum (fun m : ℕ => (-1:ℂ)^m/(16:ℂ)^m *
      (Nat.choose (2*m) m : ℂ) *
      (centeredFourier p n (2*m) theta / centeredFourier p n 0 theta))
      (1/(1-(Complex.sin (theta/2))^2)^((1/2):ℂ)) := by
  simpa only [fourier_quotient p n _ hn theta hd] using fourier_series_extension theta hw

theorem fourier_golden_factor (p : ℂ[X]) (n k : ℕ) (hn : 1 ≤ n) :
    centeredFourier p n k thetaStar = (-1:ℂ)^k * centeredFourier p n 0 thetaStar := by
  rw [fourier_factor p n k hn, golden_multiplier]

end Manuscript15.EulerianOctantSeries20261204

#print axioms Manuscript15.EulerianOctantSeries20261204.centered_exp_multiplier
#print axioms Manuscript15.EulerianOctantSeries20261204.centered_exp_power
#print axioms Manuscript15.EulerianOctantSeries20261204.fourier_factor
#print axioms Manuscript15.EulerianOctantSeries20261204.fourier_quotient
#print axioms Manuscript15.EulerianOctantSeries20261204.fourier_entire_extension
#print axioms Manuscript15.EulerianOctantSeries20261204.fourier_series_extension
#print axioms Manuscript15.EulerianOctantSeries20261204.fourier_series_literal
#print axioms Manuscript15.EulerianOctantSeries20261204.fourier_golden_factor
