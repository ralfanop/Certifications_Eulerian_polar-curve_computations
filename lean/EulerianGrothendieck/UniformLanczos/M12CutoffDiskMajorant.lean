import UniformLanczos.M12CutoffActualExponentialSeries

noncomputable section
open Set Finset Complex
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.M12CutoffActualExponentialSeries
namespace UniformLanczos.M12CutoffDiskMajorant

/-- A uniform operator bound for the actual complex cutoff polynomial,
on any closed disk of radius r. -/
def diskBound (b : Profiles) (a r : ℝ) (Q R : ℕ) : ℝ :=
  ∑ k ∈ range (Q+1), r^k * ‖cutoffCoeffOp b a Q R k‖

theorem disk_bound_nonneg (b : Profiles) (a r : ℝ) (Q R : ℕ)
    (hr : 0≤r) : 0≤diskBound b a r Q R := by
  unfold diskBound
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hr _) (norm_nonneg _))

theorem cutoff_disk_norm (b : Profiles) (a r : ℝ) (Q R : ℕ)
    (w : ℂ) (hw : ‖w‖≤r) :
    ‖cutoffComplexOperator b a Q R w‖≤diskBound b a r Q R := by
  unfold cutoffComplexOperator diskBound
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw k) (norm_nonneg _)

theorem cutoff_disk_exp_majorant (b : Profiles) (a r T : ℝ) (Q R : ℕ)
    (w c : ℂ) (hw : ‖w‖≤r) (hc : ‖c‖≤T) (i j : ℤ) (n : ℕ) :
    ‖(n.factorial:ℂ)⁻¹ * entry ((c • cutoffComplexOperator b a Q R w)^n) i j‖≤
      (T*diskBound b a r Q R)^n/(n.factorial:ℝ) := by
  have hr : 0≤r := (norm_nonneg w).trans hw
  have hT : 0≤T := (norm_nonneg c).trans hc
  apply (cutoff_exp_term_bound b a Q R w c i j n).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul hc (cutoff_disk_norm b a r Q R w hw) (norm_nonneg _) hT

end UniformLanczos.M12CutoffDiskMajorant
#print axioms UniformLanczos.M12CutoffDiskMajorant.disk_bound_nonneg
#print axioms UniformLanczos.M12CutoffDiskMajorant.cutoff_disk_norm
#print axioms UniformLanczos.M12CutoffDiskMajorant.cutoff_disk_exp_majorant
