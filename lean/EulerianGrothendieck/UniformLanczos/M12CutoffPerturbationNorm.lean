import UniformLanczos.M12CutoffDiskMajorant
noncomputable section
open Set Finset Complex
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffPolynomialPower
open UniformLanczos.M12CutoffComplexOperator

open UniformLanczos.Theorem516FrozenInverse20261205
namespace UniformLanczos.M12CutoffPerturbationNorm

def perturbationBound (b : Profiles) (a : ℝ) (Q R : ℕ) : ℝ :=
  ∑ k∈range Q, ‖cutoffCoeffOp b a Q R (k+1)‖

theorem perturbation_bound_nonneg (b : Profiles) (a : ℝ) (Q R : ℕ) :
    0≤perturbationBound b a Q R :=
  Finset.sum_nonneg (fun k _ => norm_nonneg _)

theorem cutoff_difference_sum (b : Profiles) (a : ℝ) (Q R : ℕ) (w : ℂ) :
    cutoffComplexOperator b a Q R w-cutoffComplexOperator b a Q R 0 =
      ∑ k∈range Q, w^(k+1) • cutoffCoeffOp b a Q R (k+1) := by
  unfold cutoffComplexOperator
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  have hz : (∑ k∈range Q,(0:ℂ)^(k+1) • cutoffCoeffOp b a Q R (k+1))=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp
  rw [hz]
  simp only [pow_zero,one_smul,zero_add,add_sub_cancel_right]

theorem cutoff_difference_norm (b : Profiles) (a : ℝ) (Q R : ℕ) (w : ℂ)
    (hw : ‖w‖≤1) :
    ‖cutoffComplexOperator b a Q R w-cutoffComplexOperator b a Q R 0‖ ≤
      ‖w‖*perturbationBound b a Q R := by
  rw [cutoff_difference_sum]
  unfold perturbationBound
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_smul,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [pow_succ]
  have h : ‖w‖^k≤1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg w) hw k
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (norm_nonneg w)]

/-- A common small disk for all resolvent base points satisfying one
operator-norm bound. The factor 1/2 leaves a genuine Neumann margin. -/
theorem cutoff_neumann_margin (b : Profiles) (a : ℝ) (Q R : ℕ)
    (C : ℝ) (hC : 0≤C) :
    ∃ r : ℝ, 0<r ∧ r≤1 ∧ ∀ w : ℂ, ‖w‖≤r → ∀ A : Op, ‖A‖≤C →
      ‖A*(cutoffComplexOperator b a Q R w-cutoffComplexOperator b a Q R 0)‖≤1/2 := by
  let P := perturbationBound b a Q R
  have hP : 0≤P := perturbation_bound_nonneg b a Q R
  let r : ℝ := min 1 (1/(2*(C*P+1)))
  have hden : 0<2*(C*P+1) := by positivity
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r≤1 := min_le_left _ _
  refine ⟨r,hr,hr1,?_⟩
  intro w hw A hA
  have hnorm := cutoff_difference_norm b a Q R w (hw.trans hr1)
  have hrden : r*(2*(C*P+1))≤1 :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  calc
    _ ≤ ‖A‖*‖cutoffComplexOperator b a Q R w-cutoffComplexOperator b a Q R 0‖ :=
      norm_mul_le _ _
    _ ≤ C*(‖w‖*P) := mul_le_mul hA hnorm (norm_nonneg _) hC
    _ ≤ C*(r*P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hP) hC
    _ ≤ 1/2 := by nlinarith

end UniformLanczos.M12CutoffPerturbationNorm
#print axioms UniformLanczos.M12CutoffPerturbationNorm.perturbation_bound_nonneg
#print axioms UniformLanczos.M12CutoffPerturbationNorm.cutoff_difference_sum
#print axioms UniformLanczos.M12CutoffPerturbationNorm.cutoff_difference_norm
#print axioms UniformLanczos.M12CutoffPerturbationNorm.cutoff_neumann_margin
