import Mathlib

/-!
# M15: deterministic noise and minimax recovery of a Maxwell channel
The calibrated complex transmission multiplier is the actual modal
amplitude. The threshold coefficients and relative remainder of M15
supply its modulus; a modulus alone does not specify its phase.
The radius M and noise bound eps refer to flux-normalised amplitudes.
-/
namespace Manuscript15.MaxwellNoisyMinimax

/-- Exact amplification of additive receiver noise in a calibrated
nonzero transmission channel. -/
theorem inverse_noise_exact (t f n : ℂ) (ht : t ≠ 0) :
    ‖(t*f+n)/t-f‖ = ‖n‖/‖t‖ := by
  have h : (t*f+n)/t-f = n/t := by
    field_simp [ht] <;> ring
  rw [h, Complex.norm_div]

/-- Any single estimate of two opposite admissible inputs incurs an
error at least equal to their common radius for one of those inputs. -/
theorem opposite_inputs_lower (u e : ℂ) (r : ℝ)
    (h₁ : ‖e-u‖ ≤ r) (h₂ : ‖e+u‖ ≤ r) :
    ‖u‖ ≤ r := by
  have h : (2 : ℂ)*u = (e+u)-(e-u) := by ring
  have htri := norm_sub_le (e+u) (e-u)
  rw [← h, norm_mul] at htri
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo] at htri
  linarith

/-- Deterministic minimax lower bound, valid for every estimator,
including nonlinear and discontinuous estimators. -/
theorem minimax_lower (t : ℂ) (ht : t ≠ 0) (M eps r : ℝ)
    (hM : 0 ≤ M) (heps : 0 ≤ eps) (E : ℂ → ℂ)
    (hE : ∀ f n : ℂ, ‖f‖ ≤ M → ‖n‖ ≤ eps →
      ‖E (t*f+n)-f‖ ≤ r) :
    min M (eps/‖t‖) ≤ r := by
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  let d := min M (eps/‖t‖)
  have hd : 0 ≤ d := le_min hM (div_nonneg heps hpos.le)
  let u : ℂ := (d : ℂ)
  have hu : ‖u‖ = d := Complex.norm_of_nonneg hd
  have huM : ‖u‖ ≤ M := by
    rw [hu]
    exact min_le_left _ _
  have hn : ‖t*u‖ ≤ eps := by
    rw [norm_mul, hu, mul_comm]
    exact (le_div_iff₀ hpos).mp (min_le_right M (eps/‖t‖))
  have h₁ := hE u (-(t*u)) huM (by simpa only [norm_neg] using hn)
  have h₂ := hE (-u) (t*u) (by simpa only [norm_neg] using huM) hn
  have hzero : t*(-u)+t*u = 0 := by ring
  rw [add_neg_cancel] at h₁
  rw [hzero, sub_neg_eq_add] at h₂
  have h := opposite_inputs_lower u (E 0) r h₁ h₂
  rwa [hu] at h

/-- The minimax bound is attained: inversion or the zero estimator,
depending on the signal radius and the noise-to-transmission ratio. -/
theorem minimax_attainable (t : ℂ) (ht : t ≠ 0) (M eps : ℝ)
    (hM : 0 ≤ M) (heps : 0 ≤ eps) :
    ∃ E : ℂ → ℂ, ∀ f n : ℂ, ‖f‖ ≤ M → ‖n‖ ≤ eps →
      ‖E (t*f+n)-f‖ ≤ min M (eps/‖t‖) := by
  by_cases h : M ≤ eps/‖t‖
  · refine ⟨fun _ => 0, ?_⟩
    intro f n hf hn
    simpa only [zero_sub, norm_neg, min_eq_left h] using hf
  · refine ⟨fun y => y/t, ?_⟩
    intro f n hf hn
    rw [inverse_noise_exact t f n ht, min_eq_right (le_of_lt (lt_of_not_ge h))]
    exact div_le_div_of_nonneg_right hn (norm_nonneg t)

end Manuscript15.MaxwellNoisyMinimax

#print axioms Manuscript15.MaxwellNoisyMinimax.inverse_noise_exact
#print axioms Manuscript15.MaxwellNoisyMinimax.opposite_inputs_lower
#print axioms Manuscript15.MaxwellNoisyMinimax.minimax_lower
#print axioms Manuscript15.MaxwellNoisyMinimax.minimax_attainable
