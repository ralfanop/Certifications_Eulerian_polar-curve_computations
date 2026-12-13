import UniformLanczos.M12SpatialCutoffDefinitions
import UniformLanczos.M12MetricScaledJetBound

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
open UniformLanczos.M12MetricScaledJetBound
namespace UniformLanczos.M12CutoffScaledEvaluation

theorem cutoff_scaled_evaluation_bound (b : Profiles) (a h : ℝ)
    (Q R : ℕ) (hh : 0≤h) (hs : h*((R:ℝ)+1)≤1) (m : ℤ) :
    |(cutBond b a Q R m).eval h|≤((Q:ℝ)+1)*metricJetConstant b a Q := by
  by_cases hm : |(m:ℝ)|≤(R:ℝ)
  · rw [cutBond,if_pos hm]
    have he : (truncatedBond b a Q m).eval h =
      ∑ q∈range (Q+1), h^q*bondJet b a q m := by
      unfold truncatedBond
      simp only [Polynomial.eval_finset_sum,Polynomial.eval_monomial,mul_comm]
    rw [he]
    have hL : 1≤(R:ℝ)+1 := by
      have hn : (0:ℝ)≤(R:ℝ) := Nat.cast_nonneg R
      linarith
    exact scaled_jet_bound b a h ((R:ℝ)+1) Q m hh hL (hm.trans (by linarith)) hs
  · rw [cutBond,if_neg hm,Polynomial.eval_C]
    have hC := metric_jet_constant_ge_one b a Q
    have hbound := metric_jet_constant_bound b a 1 (by norm_num) Q 0
      (Nat.zero_le Q) 0 (by norm_num)
    rw [bond_zero] at hbound
    simp only [pow_zero,mul_one] at hbound
    have hq : (0:ℝ)≤(Q:ℝ) := Nat.cast_nonneg Q
    exact hbound.trans (by nlinarith [mul_nonneg hq (show 0 ≤ metricJetConstant b a Q by linarith)])

end UniformLanczos.M12CutoffScaledEvaluation
#print axioms UniformLanczos.M12CutoffScaledEvaluation.cutoff_scaled_evaluation_bound
