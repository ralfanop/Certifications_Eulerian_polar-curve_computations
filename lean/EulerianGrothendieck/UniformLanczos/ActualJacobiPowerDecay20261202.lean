import UniformLanczos.ActualJacobiBandwidth20261202

noncomputable section
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualJacobiBandwidth20261202
namespace UniformLanczos.ActualJacobiPowerDecay20261202

theorem power_operator_bound (M : ℕ) [Fact (4 ≤ M)] (n : ℕ) :
    ‖(spectralJacobi M)^n‖ ≤ (1/2:ℝ)^n  := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => by simp)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih (jacobi_operator_norm M) (norm_nonneg _) (by positivity))

theorem actual_power_entry_bound (M : ℕ) [Fact (4 ≤ M)] (n i j : ℕ) :
    ‖(((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i‖ ≤ (1/2:ℝ)^n := by
  let v : lp (fun _ : ℕ => ℝ) 2 := lp.single 2 j (1:ℝ)
  have hv : ‖v‖=1 := by
    dsimp [v]
    rw [lp.norm_single (by norm_num)]
    norm_num
  calc
    _ ≤ ‖((spectralJacobi M)^n) v‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖(spectralJacobi M)^n‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖(spectralJacobi M)^n‖ := by rw [hv,mul_one]
    _ ≤ _ := power_operator_bound M n

theorem actual_power_banded_bound (M : ℕ) [Fact (4 ≤ M)] (n i j : ℕ) :
    ‖(((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i‖ ≤
      if n + j < i ∨ n + i < j then 0 else (1/2:ℝ)^n := by
  by_cases h : n + j < i ∨ n + i < j
  · rw [if_pos h]
    rcases h with h | h
    · rw [actual_power_upper_band M n i j h,norm_zero]
    · rw [actual_power_lower_band M n i j h,norm_zero]
  · rw [if_neg h]
    exact actual_power_entry_bound M n i j

end UniformLanczos.ActualJacobiPowerDecay20261202
#print axioms UniformLanczos.ActualJacobiPowerDecay20261202.power_operator_bound
#print axioms UniformLanczos.ActualJacobiPowerDecay20261202.actual_power_entry_bound
#print axioms UniformLanczos.ActualJacobiPowerDecay20261202.actual_power_banded_bound
