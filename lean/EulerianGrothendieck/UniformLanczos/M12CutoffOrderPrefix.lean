import UniformLanczos.M12SpatialCutoff01
import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.M12SpatialCutoffDefinitions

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
open UniformLanczos.M12FollowupM1
namespace UniformLanczos.M12CutoffOrderPrefix

theorem cutoff_order_prefix {n : ℕ} (w : Walk n 0) (b : Profiles)
    (a : ℝ) (Q K q R : ℕ) (hQ : q≤Q) (hK : q≤K) :
    (cutWalk b a Q R w).coeff q = (cutWalk b a K R w).coeff q := by
  unfold cutWalk
  apply product_coeff_prefix Finset.univ _ _ q
  · intro i hi r hr
    by_cases hz : r=0
    · subst r
      rw [cutoff_frozen_coefficient,cutoff_frozen_coefficient]
    · have hpos : 0<r := Nat.pos_of_ne_zero hz
      rw [cutoff_positive_coefficient b a Q R r _ hpos (hr.trans hQ),
        cutoff_positive_coefficient b a K R r _ hpos (hr.trans hK)]
  · exact le_rfl

end UniformLanczos.M12CutoffOrderPrefix
#print axioms UniformLanczos.M12CutoffOrderPrefix.cutoff_order_prefix
