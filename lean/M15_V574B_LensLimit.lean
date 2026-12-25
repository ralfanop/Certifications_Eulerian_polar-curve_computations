import M15_V574_LensEnvelope
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
open Set Filter MeasureTheory
open scoped Topology
namespace M15.LensEnvelope
open M15.BrokenStick

def volumeFactor (d : ℝ) := Real.log (2-d)/(1-d)-1/2

theorem Bn_le_one (N : ℕ) : Bn N ≤ 1 := by unfold Bn; exact sub_le_self _ (by positivity)

theorem dn_le_half {N : ℕ} (hN : 3 ≤ N) : dn N ≤ 1/2 := by
  have hh := dn_le_missing hN
  have h : (3:ℝ) ≤ N := by exact_mod_cast hN
  unfold Bn at hh
  have hb : 2/((N:ℝ)+1) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith

theorem factorial_ge_square {N : ℕ} (hN : 4 ≤ N) : N^2 ≤ N.factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.factorial_succ,pow_two]
  exact Nat.mul_le_mul_left _ (factorial_ge_succ (by omega))

theorem scaled_dn_le {N : ℕ} (hN : 4 ≤ N) : ((N:ℝ)+1)*dn N ≤ 3/(N:ℝ) := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hf : (N:ℝ)^2 ≤ (N.factorial:ℝ) := by exact_mod_cast factorial_ge_square hN
  unfold dn
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem scaled_dn_tendsto : Tendsto (fun N : ℕ => ((N:ℝ)+1)*dn N) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity) (dn_positive N).le) _ (tendsto_const_div_atTop_nhds_zero_nat 3)
  filter_upwards [eventually_ge_atTop 4] with N hN
  exact scaled_dn_le hN

theorem log_two_sub_bound {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/2) :
    0 ≤ Real.log 2-Real.log (2-d) ∧ Real.log 2-Real.log (2-d) ≤ d := by
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  · have h := Real.log_le_sub_one_of_pos (show 0 < 2/(2-d) by exact div_pos (by norm_num) (by linarith))
    rw [Real.log_div (by norm_num) (by linarith)] at h
    have hh : 2/(2-d)-1 ≤ d := by
      have hh : 2/(2-d) ≤ d+1 := (div_le_iff₀ (by linarith)).2 (by nlinarith)
      linarith
    linarith

theorem volumeFactor_lipschitz {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 1/2) :
    |volumeFactor d-volumeFactor 0| ≤ 2*(1+Real.log 2)*d := by
  have h := log_two_sub_bound hd hD
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he : volumeFactor d-volumeFactor 0 =
      (Real.log (2-d)-Real.log 2+d*Real.log 2)/(1-d) := by
    unfold volumeFactor
    norm_num
    field_simp [show (1-d) ≠ 0 by linarith]
    <;> ring
  rw [he,abs_div,abs_of_pos (show 0 < 1-d by linarith)]
  apply (div_le_iff₀ (by linarith)).2
  have ha : |Real.log (2-d)-Real.log 2| ≤ d := abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have hb := abs_add_le (Real.log (2-d)-Real.log 2) (d*Real.log 2)
  rw [abs_of_nonneg (mul_nonneg hd hlog)] at hb
  have hc : 0 ≤ (1+Real.log 2)*d := by positivity
  have hmul := mul_nonneg hc (show 0 ≤ 1-2*d by linarith)
  nlinarith

theorem volumeFactor_zero_pos : 0 < volumeFactor 0 := by
  have h := Real.log_lt_sub_one_of_pos (show 0 < (1:ℝ)/2 by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  unfold volumeFactor
  norm_num
  linarith

theorem lens_as_factor : lensVolume = 2*Real.pi*volumeFactor 0 := by
  rw [lens_volume,volumeFactor]
  norm_num
  ring

def scaledCorrection (N : ℕ) : ℝ :=
  ((N:ℝ)+1)*Bn N*(volumeFactor (dn N)-volumeFactor 0)/volumeFactor 0

theorem scaledCorrection_bound {N : ℕ} (hN : 3 ≤ N) :
    |scaledCorrection N| ≤ (2*(1+Real.log 2)/volumeFactor 0)*(((N:ℝ)+1)*dn N) := by
  unfold scaledCorrection
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (N:ℝ)+1 by positivity),
    abs_of_nonneg (Bn_nonneg (by omega)),abs_of_pos volumeFactor_zero_pos]
  apply (div_le_iff₀ volumeFactor_zero_pos).2
  have h1 := mul_le_mul_of_nonneg_left (volumeFactor_lipschitz (dn_positive N).le (dn_le_half hN))
    (show 0 ≤ ((N:ℝ)+1)*Bn N from mul_nonneg (by positivity) (Bn_nonneg (by omega : 1 ≤ N)))
  have h2 : ((N:ℝ)+1)*Bn N ≤ (N:ℝ)+1 := by
    simpa using mul_le_mul_of_nonneg_left (Bn_le_one N) (show 0 ≤ (N:ℝ)+1 by positivity)
  have hh := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2*(1+Real.log 2)*dn N from mul_nonneg (mul_nonneg (by norm_num) (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])) (dn_positive N).le)
  have he : (2*(1+Real.log 2)/volumeFactor 0*(((N:ℝ)+1)*dn N))*volumeFactor 0 =
      ((N:ℝ)+1)*(2*(1+Real.log 2)*dn N) := by field_simp [volumeFactor_zero_pos.ne']; ring
  rw [he]
  exact h1.trans hh

theorem scaledCorrection_tendsto : Tendsto scaledCorrection atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := scaled_dn_tendsto.const_mul (2*(1+Real.log 2)/volumeFactor 0)
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) _ h
  filter_upwards [eventually_ge_atTop 3] with N hN
  simpa [Real.norm_eq_abs] using scaledCorrection_bound hN

theorem scaled_deficit_identity {N : ℕ} (hN : 3 ≤ N) :
    ((N:ℝ)+1)*(lensVolume-volume (Bn N) (dn N))/lensVolume = 2-scaledCorrection N := by
  rw [lens_as_factor,eulerian_volume hN]
  change ((N:ℝ)+1)*(2*Real.pi*volumeFactor 0-2*Real.pi*Bn N*volumeFactor (dn N))/
    (2*Real.pi*volumeFactor 0) = _
  unfold scaledCorrection Bn
  field_simp [Real.pi_ne_zero,volumeFactor_zero_pos.ne',show (N:ℝ)+1 ≠ 0 by positivity]
  <;> ring

theorem scaled_volume_deficit_limit :
    Tendsto (fun N : ℕ => ((N:ℝ)+1)*(lensVolume-volume (Bn N) (dn N))/lensVolume)
      atTop (𝓝 2) := by
  have h := tendsto_const_nhds.sub scaledCorrection_tendsto (a := (2:ℝ))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with N hN
  exact (scaled_deficit_identity hN).symm
end M15.LensEnvelope
