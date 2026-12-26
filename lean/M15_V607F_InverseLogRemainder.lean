import M15_V607F_InverseTailBound

/-! An error at inverse-log order L+1 controls every prescribed finite
logarithmic hierarchy whose total exponent is at most L. This is a
separate estimate from the strictly higher radial-order gap. -/
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology
namespace M15.VolterraRemainder

theorem inverse_log_weight_bound (ps : List ℕ) {ell : ℝ} (he : 1 ≤ ell) (L : ℕ)
    (hL : ps.sum ≤ L) (C : ℝ) (hC : 0 ≤ C) :
    logarithmicWeight ps ell*(C/ell^(L+1)) ≤ C/ell := by
  have he0 := zero_lt_one.trans_le he
  have hp : ell^(ps.sum+1) ≤ ell^(L+1) := pow_le_pow_right₀ he (by omega)
  calc
    _ ≤ ell^ps.sum*(C/ell^(L+1)) :=
      mul_le_mul_of_nonneg_right (logarithmicWeight_le ps he) (by positivity)
    _ ≤ ell^ps.sum*(C/ell^(ps.sum+1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC (by positivity) hp) (by positivity)
    _ = C/ell := by field_simp [he0.ne']; ring

theorem inverse_log_mixed_error (ps : List ℕ) (e : ℝ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (L : ℕ) (hL : ps.sum ≤ L)
    (he : ∀ᶠ ell in atTop, |e ell| ≤ C/ell^(L+1)) :
    Tendsto (fun ell => logarithmicWeight ps ell*e ell) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul C
  simp only [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with ell hb hell
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (logarithmicWeight_nonneg _ _)]
  exact ((mul_le_mul_of_nonneg_left hb (logarithmicWeight_nonneg _ _)).trans
    (inverse_log_weight_bound ps hell L hL C hC)).trans_eq (by rw [div_eq_mul_inv])

end M15.VolterraRemainder
