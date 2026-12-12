import UniformLanczos.M12BilateralPowerTransfer

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
open UniformLanczos.M12HalfRestriction UniformLanczos.M12HalfExtension UniformLanczos.M12BilateralPowerTransfer
namespace UniformLanczos.M12BilateralExpTransfer

/-- Bounded evaluation on the actual bilateral space followed by restriction. -/
def restrictedEvaluation (x : H) : Op →L[ℂ] Half :=
  (show Op →ₗ[ℂ] Half from
    { toFun := fun A => halfRestrict (A x)
      map_add' A B := by change halfRestrict (A x+B x)=_; rw [map_add]
      map_smul' c A := by change halfRestrict (c • A x)=_; rw [map_smul]; rfl }).mkContinuous ‖x‖
    (fun A => (restrict_norm (A x)).trans (by rw [mul_comm]; exact A.le_opNorm x))

def halfEvaluation (x : Half) : HalfOp →L[ℂ] Half :=
  (show HalfOp →ₗ[ℂ] Half from
    { toFun := fun A => A x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).mkContinuous ‖x‖
    (fun A => by rw [mul_comm]; exact A.le_opNorm x)

theorem actual_exponential_restriction (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (c : ℂ) (x : H) :
    halfRestrict (NormedSpace.exp ℂ (c • J u) x) =
      NormedSpace.exp ℂ (c • complexJacobi M) (halfRestrict x) := by
  let A : Op := c • J u
  let B : HalfOp := c • complexJacobi M
  let F := restrictedEvaluation x
  let G := halfEvaluation (halfRestrict x)
  have hF := (NormedSpace.expSeries_summable' (𝕂:=ℂ) A).hasSum.mapL F
  have hG := (NormedSpace.expSeries_summable' (𝕂:=ℂ) B).hasSum.mapL G
  have hterm : (fun n : ℕ => F ((n.factorial:ℂ)⁻¹ • A^n)) =
      (fun n : ℕ => G ((n.factorial:ℂ)⁻¹ • B^n)) := by
    funext n
    change halfRestrict ((n.factorial:ℂ)⁻¹ • (A^n) x) =
      (n.factorial:ℂ)⁻¹ • (B^n) (halfRestrict x)
    rw [map_smul]
    congr 1
    exact restrict_scaled_power M u hu c n x
  rw [hterm] at hF
  have hs := hF.unique hG
  change halfRestrict ((∑' n : ℕ, (n.factorial:ℂ)⁻¹ • A^n) x) =
    (∑' n : ℕ, (n.factorial:ℂ)⁻¹ • B^n) (halfRestrict x) at hs
  rw [NormedSpace.exp_eq_tsum,NormedSpace.exp_eq_tsum]
  exact hs

theorem zero_basis_restrict :
    halfRestrict (lp.single 2 (0:ℤ) (1:ℂ)) =
      lp.single 2 (0:ℕ) (1:ℂ) := by
  apply lp.ext; funext n
  rw [M12HalfRestriction.restrict_apply]
  by_cases hn : n=0
  · subst n; simp
  · have hzn : (n:ℤ) ≠ 0 := by exact_mod_cast hn
    simp [lp.single_apply,Pi.single_apply,hn,hzn,Ne.symm hn,Ne.symm hzn]

/-- Exact diagonal entry is transferred before evaluating the weighted
Laplace transform. This is the required operator-level bridge for E2. -/
theorem actual_metric_half_entry (M : ℕ) [Fact (4 ≤ M)] (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (t : ℝ) :
    entry (metric u t) 0 0 =
      (NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • complexJacobi M)
        (lp.single 2 (0:ℕ) (1:ℂ))) 0 := by
  rw [contract_metric_diagonal_even]
  have h := actual_exponential_restriction M u hu ((2*t:ℝ):ℂ)
    (lp.single 2 (0:ℤ) (1:ℂ))
  rw [zero_basis_restrict] at h
  exact congrArg (fun v : Half => v 0) h

end UniformLanczos.M12BilateralExpTransfer
#print axioms UniformLanczos.M12BilateralExpTransfer.actual_exponential_restriction
#print axioms UniformLanczos.M12BilateralExpTransfer.zero_basis_restrict
#print axioms UniformLanczos.M12BilateralExpTransfer.actual_metric_half_entry
