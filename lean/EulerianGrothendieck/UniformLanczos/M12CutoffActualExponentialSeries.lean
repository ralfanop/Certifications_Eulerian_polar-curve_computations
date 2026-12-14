import UniformLanczos.M12CutoffComplexOperator
import UniformLanczos.M12ActualExponentialTail

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffOperatorPolynomial
open UniformLanczos.M12CutoffPolynomialPower
open UniformLanczos.M12CutoffOperatorPowerWalk

open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.M12ActualExponentialTail
namespace UniformLanczos.M12CutoffActualExponentialSeries

/-- The actual operator exponential for the bounded cutoff has an
entrywise absolutely convergent power expansion. -/
theorem cutoff_exp_entry_hasSum (b : Profiles) (a : ℝ) (Q R : ℕ)
    (w c : ℂ) (i j : ℤ) :
    HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ *
      entry ((c • cutoffComplexOperator b a Q R w)^n) i j)
      (entry (NormedSpace.exp ℂ (c • cutoffComplexOperator b a Q R w)) i j) := by
  have h := (NormedSpace.expSeries_summable' (𝕂:=ℂ)
    (c • cutoffComplexOperator b a Q R w)).hasSum.mapL (entryEvaluation i j)
  rw [NormedSpace.exp_eq_tsum]
  simpa only [entryEvaluation,map_smul,M12JacobiPropagation.entryMap_apply,smul_eq_mul] using h

theorem cutoff_exp_term_bound (b : Profiles) (a : ℝ) (Q R : ℕ)
    (w c : ℂ) (i j : ℤ) (n : ℕ) :
    ‖(n.factorial:ℂ)⁻¹ * entry ((c • cutoffComplexOperator b a Q R w)^n) i j‖ ≤
      (‖c‖*‖cutoffComplexOperator b a Q R w‖)^n/(n.factorial:ℝ) := by
  rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖(c • cutoffComplexOperator b a Q R w)^n‖ :=
      M12JacobiPropagation.entry_norm_le _ i j
    _ ≤ ‖c • cutoffComplexOperator b a Q R w‖^n := by
      by_cases hn : n = 0
      · subst n
        simp only [pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' _ (Nat.pos_of_ne_zero hn)
    _ = _ := by rw [norm_smul]

end UniformLanczos.M12CutoffActualExponentialSeries
#print axioms UniformLanczos.M12CutoffActualExponentialSeries.cutoff_exp_entry_hasSum
#print axioms UniformLanczos.M12CutoffActualExponentialSeries.cutoff_exp_term_bound
