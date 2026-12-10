import UniformLanczos.M12FollowupM3
import UniformLanczos.KreinExactContract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open Finset
open scoped ENNReal
namespace UniformLanczos.M12ActualExponentialTail

/-- Bounded entry functional on the literal bilateral algebra. -/
def entryEvaluation (j k : ℤ) : Op →L[ℂ] ℂ :=
  (show Op →ₗ[ℂ] ℂ from
    { toFun := fun A => entry A j k
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).mkContinuous 1 (fun A => by
        unfold entry
        rw [one_mul]
        calc
          _ ≤ ‖A (lp.single 2 k (1:ℂ))‖ :=
            lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) _ _
          _ ≤ ‖A‖*‖lp.single 2 k (1:ℂ)‖ := A.le_opNorm _
          _ = _ := by rw [lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]; simp)

theorem actual_exp_entry_hasSum (u : Bonds) (c : ℂ) (j k : ℤ) :
    HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ * entry ((c • J u)^n) j k)
      (entry (NormedSpace.exp ℂ (c • J u)) j k) := by
  have h := (NormedSpace.expSeries_summable' (𝕂:=ℂ) (c • J u)).hasSum.mapL
    (entryEvaluation j k)
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact h

theorem actual_exp_term_bound (u : Bonds) (c : ℂ) (j k : ℤ) (n : ℕ) :
    ‖(n.factorial:ℂ)⁻¹ * entry ((c • J u)^n) j k‖ ≤
      ‖c‖^n/(n.factorial:ℝ) := by
  have hentry (A : Op) : ‖entry A j k‖≤‖A‖ := by
    unfold entry
    calc
      _ ≤ ‖A (lp.single 2 k (1:ℂ))‖ :=
        lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) _ _
      _ ≤ ‖A‖*‖lp.single 2 k (1:ℂ)‖ := A.le_opNorm _
      _ = _ := by rw [lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]; simp
  rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖(c • J u)^n‖ := hentry _
    _ ≤ ‖c • J u‖^n := norm_pow_le _ _
    _ = (‖c‖*‖J u‖)^n := by rw [norm_smul]
    _ ≤ (‖c‖*1)^n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (J_norm_le u) (norm_nonneg _)) _
    _ = _ := by rw [mul_one]

/-- The actual exponential tail is bounded uniformly by the same
factorial majorant used for the walk coefficients. -/
theorem actual_exp_entry_tail (u : Bonds) (c : ℂ) (j k : ℤ) (L : ℕ) :
    (∑' n : ℕ, ‖((L+n).factorial:ℂ)⁻¹*entry ((c • J u)^(L+n)) j k‖) ≤
      (‖c‖^L/(L.factorial:ℝ))*(∑' n : ℕ, ‖c‖^n/(n.factorial:ℝ)) := by
  have h (n : ℕ) := (actual_exp_term_bound u c j k (L+n)).trans
    (UniformLanczos.M12FollowupM3.shifted_factorial_majorant ‖c‖ (norm_nonneg _) L n)
  have hmaj := (Real.summable_pow_div_factorial ‖c‖).mul_left (‖c‖^L/(L.factorial:ℝ))
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hmaj
  exact (hs.tsum_le_tsum h hmaj).trans_eq tsum_mul_left

end UniformLanczos.M12ActualExponentialTail
#print axioms UniformLanczos.M12ActualExponentialTail.actual_exp_entry_hasSum
#print axioms UniformLanczos.M12ActualExponentialTail.actual_exp_term_bound
#print axioms UniformLanczos.M12ActualExponentialTail.actual_exp_entry_tail
