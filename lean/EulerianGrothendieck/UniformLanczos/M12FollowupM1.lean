import UniformLanczos.KreinMetric521Contract
import UniformLanczos.Theorem516WalkCoefficientTransfer20261208

noncomputable section
open Set Finset Polynomial
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Theorem516WalkCoefficientTransfer20261208
open UniformLanczos.KreinMetric521Contract
namespace UniformLanczos.M12FollowupM1

/-- Every coefficient below either truncation is identical for the
literal closed or open walk, at arbitrary order and length. -/
theorem literal_walk_truncation_stable {n : ℕ} {d : ℝ}
    (b : Profiles) (a : ℝ) (start : ℤ) (w : Walk n d)
    (N K q : ℕ) (hN : q≤N) (hK : q≤K) :
    (truncatedWalk b a start N w).coeff q =
      (truncatedWalk b a start K w).coeff q := by
  unfold truncatedWalk
  apply product_coeff_prefix Finset.univ
    (fun i : Fin n => truncatedBond b a N (walkBondIndex start w i))
    (fun i : Fin n => truncatedBond b a K (walkBondIndex start w i)) q _ q le_rfl
  intro i hi j hj
  unfold truncatedBond
  rw [metric_literal_bond_coeff b a N j (hj.trans hN),
    metric_literal_bond_coeff b a K j (hj.trans hK)]

/-- The literal exponential coefficient is independent of the
auxiliary polynomial truncation, permitting a common cutoff. -/
theorem literal_walk_sum_common_cutoff (b : Profiles) (a t : ℝ)
    (q N l : ℕ) (hN : q≤N) :
    walkTerm b a t q l =
      (2*t)^(2*l)/((2*l).factorial:ℝ) *
        ∑ w : Walk (2*l) 0, (truncatedWalk b a 0 N w).coeff q := by
  unfold walkTerm
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  exact literal_walk_truncation_stable b a 0 w q N q le_rfl hN

end UniformLanczos.M12FollowupM1
#print axioms UniformLanczos.M12FollowupM1.literal_walk_truncation_stable
#print axioms UniformLanczos.M12FollowupM1.literal_walk_sum_common_cutoff
