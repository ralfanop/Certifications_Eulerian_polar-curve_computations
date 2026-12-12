import UniformLanczos.M12FixedDegreeProductMajorant

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12WalkAllDegreeMajorant

open UniformLanczos.M12JetPolynomialDegree UniformLanczos.M12FixedDegreeProductMajorant
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
/-- The fixed-degree product bound applies to every coefficient
of the actual closed walk polynomial, including degrees beyond
the desired metric expansion. -/
theorem walk_all_degree_majorant {n : ℕ} (w : Walk n 0)
    (b : Profiles) (a C : ℝ) (Q q : ℕ) (hC : 1≤C)
    (hjet : metricJetConstant b a Q≤C) :
    |(truncatedWalk b a 0 Q w).coeff q| ≤
      (C*((Q:ℝ)+1))^n*((n:ℝ)+1)^q := by
  unfold truncatedWalk
  have hL : 1 ≤ (n:ℝ)+1 := by
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have h := fixed_degree_product_majorant (Finset.univ : Finset (Fin n))
    (fun k => truncatedBond b a Q (walkBondIndex 0 w k)) Q C ((n:ℝ)+1)
    hC hL (fun k => truncated_bond_degree b a Q _)
    (by
      intro k p hp
      unfold truncatedBond
      rw [metric_literal_bond_coeff b a Q p hp]
      exact (metric_jet_constant_bound b a ((n:ℝ)+1) hL
        Q p hp _ (metric_walk_bond_bound w k)).trans
        (mul_le_mul_of_nonneg_right hjet (by positivity))) q
  simpa only [Finset.card_univ,Fintype.card_fin] using h

end UniformLanczos.M12WalkAllDegreeMajorant
#print axioms UniformLanczos.M12WalkAllDegreeMajorant.walk_all_degree_majorant
