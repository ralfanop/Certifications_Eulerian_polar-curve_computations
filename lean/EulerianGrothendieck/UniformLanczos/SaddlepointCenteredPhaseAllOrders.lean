import Bridge.Saddle.InnerBound
import Bridge.Saddle.AllOrder20261127

noncomputable section
open Complex Set Finset
namespace EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders

/-- Actual centered logarithm, with the constant and linear terms removed,
at arbitrary finite Taylor order. -/
def centeredTaylor (s u : ℝ) (N : ℕ) : ℂ :=
  ∑ j ∈ range N, ac (j+2) s * ((u:ℂ)*I)^(j+2)

theorem centeredTaylor_split (s u : ℝ) (N : ℕ) :
    (∑ j ∈ range (N+2), ac j s * ((u:ℂ)*I)^j) =
      Lc s + (u:ℂ)*I*κc 1 s + centeredTaylor s u N := by
  induction N with
  | zero =>
    simp [centeredTaylor, Finset.sum_range_succ, ac, κc_zero_eq]
    <;> ring
  | succ N ih =>
    rw [show N+1+2 = N+2+1 by omega, Finset.sum_range_succ, ih]
    unfold centeredTaylor
    rw [Finset.sum_range_succ]
    ring

theorem centered_phase_remainder {σ s u : ℝ}
    (hσ : 0 ≤ σ) (hs : |s| ≤ σ) (hu : |u| ≤ Rσ σ/2) (N : ℕ) :
    ‖Ψ s u - centeredTaylor s u N‖ ≤
      2*Bσ σ*(|u|/Rσ σ)^(N+2) := by
  have h := taylor_Lc hσ hs (N+2) (w := (u:ℂ)*I)
    (by rw [norm_uI]; exact hu)
  rw [norm_uI] at h
  change ‖Lc ((s:ℂ)+(u:ℂ)*I) -
    (∑ j ∈ range (N+2), ac j s*((u:ℂ)*I)^j)‖ ≤ _ at h
  rw [centeredTaylor_split] at h
  have he : Ψ s u - centeredTaylor s u N =
      Lc ((s:ℂ)+(u:ℂ)*I) -
        (Lc s+(u:ℂ)*I*κc 1 s+centeredTaylor s u N) := by
    unfold Ψ
    ring
  rw [he]
  exact h

/-- The actual rescaled phase remainder, with an explicit constant
independent of M and s on each compact tilt interval. -/
theorem scaled_centered_phase_remainder {σ s e z : ℝ} {M : ℕ}
    (hσ : 0 ≤ σ) (hs : |s| ≤ σ) (he : 0 < e)
    (hMe : (M:ℝ)*e^2 = 1) (hz : |e*z| ≤ Rσ σ/2) (N : ℕ) :
    ‖(M:ℂ)*Ψ s (e*z) - (M:ℂ)*centeredTaylor s (e*z) N‖ ≤
      2*Bσ σ*e^N*(|z|/Rσ σ)^(N+2) := by
  have h := centered_phase_remainder hσ hs hz N
  have hn : ‖(M:ℂ)‖ = (M:ℝ) := by
    rw [show (M:ℂ) = ((M:ℝ):ℂ) by push_cast <;> rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← mul_sub, norm_mul, hn]
  calc
    _ ≤ (M:ℝ)*(2*Bσ σ*(|e*z|/Rσ σ)^(N+2)) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = 2*Bσ σ*e^N*(|z|/Rσ σ)^(N+2) := by
      rw [abs_mul, abs_of_pos he,
        show e*|z|/Rσ σ = e*(|z|/Rσ σ) by ring,
        mul_pow, pow_add e N 2]
      calc
        _ = ((M:ℝ)*e^2)*(2*Bσ σ*e^N*(|z|/Rσ σ)^(N+2)) := by ring
        _ = _ := by rw [hMe,one_mul]

/-- Exact rescaled characteristic-function representation. No phase
approximation or derivative majorant is assumed here. -/
theorem actual_characteristic_power {σ s u : ℝ} (hσ : 0 ≤ σ)
    (hs : |s| ≤ σ) (hu : |u| ≤ Rσ σ) (M : ℕ) :
    χ s u ^ M = Complex.exp ((M:ℂ)*Ψ s u) := by
  rw [χ_eq_exp hσ hs hu, Complex.exp_nat_mul]

end EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders
#print axioms EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders.centeredTaylor_split
#print axioms EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders.centered_phase_remainder
#print axioms EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders.scaled_centered_phase_remainder
#print axioms EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders.actual_characteristic_power
