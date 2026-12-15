import UniformLanczos.M12CutoffDiskMajorant
import UniformLanczos.M12FollowupM3

noncomputable section
open Set Finset Complex
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.M12CutoffActualExponentialSeries
open UniformLanczos.M12CutoffDiskMajorant
open UniformLanczos.M12FollowupM3
namespace UniformLanczos.M12CutoffUniformExponentialTail

def cutoffTerm (b : Profiles) (a : ℝ) (Q R : ℕ)
    (w c : ℂ) (i j : ℤ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * entry ((c • cutoffComplexOperator b a Q R w)^n) i j

theorem cutoff_term_hasSum (b : Profiles) (a : ℝ) (Q R : ℕ)
    (w c : ℂ) (i j : ℤ) :
    HasSum (cutoffTerm b a Q R w c i j)
      (entry (NormedSpace.exp ℂ (c • cutoffComplexOperator b a Q R w)) i j) :=
  cutoff_exp_entry_hasSum b a Q R w c i j

theorem cutoff_tail_uniform (b : Profiles) (a r T : ℝ) (Q R L : ℕ)
    (w c : ℂ) (hw : ‖w‖≤r) (hc : ‖c‖≤T) (i j : ℤ) :
    ‖entry (NormedSpace.exp ℂ (c • cutoffComplexOperator b a Q R w)) i j -
      ∑ n∈range L, cutoffTerm b a Q R w c i j n‖ ≤
      ((T*diskBound b a r Q R)^L/(L.factorial:ℝ)) *
      (∑' n : ℕ, (T*diskBound b a r Q R)^n/(n.factorial:ℝ)) := by
  let D := T*diskBound b a r Q R
  let f := cutoffTerm b a Q R w c i j
  have hD : 0≤D := mul_nonneg ((norm_nonneg c).trans hc)
    (disk_bound_nonneg b a r Q R ((norm_nonneg w).trans hw))
  have hmaj (n : ℕ) : ‖f (n+L)‖ ≤
      (D^L/(L.factorial:ℝ))*(D^n/(n.factorial:ℝ)) := by
    rw [Nat.add_comm n L]
    exact (cutoff_disk_exp_majorant b a r T Q R w c hw hc i j (L+n)).trans
      (shifted_factorial_majorant D hD L n)
  have hs := (Real.summable_pow_div_factorial D).mul_left (D^L/(L.factorial:ℝ))
  have hf := Summable.of_nonneg_of_le (fun n => norm_nonneg (f (n+L))) hmaj hs
  have hsum := cutoff_term_hasSum b a Q R w c i j
  have he := hsum.summable.sum_add_tsum_nat_add L
  rw [hsum.tsum_eq] at he
  change ‖entry (NormedSpace.exp ℂ (c • cutoffComplexOperator b a Q R w)) i j -
    ∑ n∈range L,f n‖≤_
  rw [← he,add_sub_cancel_left]
  calc
    _ ≤ ∑' n, ‖f (n+L)‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' n : ℕ, (D^L/(L.factorial:ℝ))*(D^n/(n.factorial:ℝ)) :=
      hf.tsum_le_tsum hmaj hs
    _ = _ := tsum_mul_left

end UniformLanczos.M12CutoffUniformExponentialTail
#print axioms UniformLanczos.M12CutoffUniformExponentialTail.cutoff_term_hasSum
#print axioms UniformLanczos.M12CutoffUniformExponentialTail.cutoff_tail_uniform
