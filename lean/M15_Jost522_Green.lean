import M15_Jost522_Minors
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Exact same and opposite half-line decomposition of the outgoing
free Green kernel (2120-series eq:jp-factorisation). -/
noncomputable section
open scoped Interval
namespace M15.Jost522.Fredholm

theorem outgoing_same_half_factorisation (s t : ℝ) :
    Complex.exp (Complex.I * (|s-t| : ℝ)) =
    Complex.exp (Complex.I * ((s+t : ℝ) : ℂ)) *
      (1 - 2*Complex.I * ∫ u : ℝ in (0:ℝ)..(min s t),
        1 / Complex.exp (2*Complex.I*(u:ℂ))) := by
  have hI : (-2*Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hInt : (∫ u : ℝ in (0:ℝ)..(min s t), 1 / Complex.exp (2*Complex.I*(u:ℂ))) =
      (Complex.exp ((-2*Complex.I)*(min s t : ℝ))-1)/(-2*Complex.I) := by
    simp only [one_div, ← Complex.exp_neg, ← neg_mul]
    rw [integral_exp_mul_complex hI]
    simp
  rw [hInt]
  have hm : (1-2*Complex.I*((Complex.exp ((-2*Complex.I)*(min s t : ℝ))-1)/(-2*Complex.I))) =
      Complex.exp ((-2*Complex.I)*(min s t : ℝ)) := by
    field_simp
    ring
  rw [hm, ← Complex.exp_add]
  congr 1
  have hh : |s-t| = s+t-2*min s t := by
    rcases le_total s t with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [hh]
  push_cast
  ring

theorem outgoing_opposite_half_factorisation (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    freeGreen s (-t) = (Complex.I/2) * Complex.exp (Complex.I*(s:ℂ)) *
      Complex.exp (Complex.I*(t:ℂ)) := by
  unfold freeGreen waveKernel
  rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg hs ht), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem wave_abs (s t : ℝ) : ‖waveKernel s t‖ = 1 := by
  unfold waveKernel
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem freeGreen_abs (s t : ℝ) : ‖freeGreen s t‖ = 1/2 := by
  rw [freeGreen,norm_mul,wave_abs,norm_div,Complex.norm_I,mul_one]
  norm_num

end M15.Jost522.Fredholm
