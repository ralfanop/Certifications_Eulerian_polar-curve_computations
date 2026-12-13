import UniformLanczos.M12AllOrderLiteralJacobi
import UniformLanczos.KreinExactContract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.KreinExactContract
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderComplexMatrix
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate complex_coordinate_norm)
namespace UniformLanczos.M12AllOrderBondBound

theorem all_order_coordinate_bound (M : ℕ) [Fact (0 < M)] :
    ‖complexJacobi M‖ ≤ 1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let v := (complexUnitary M).symm x
  have hv : complexUnitary M v=x := (complexUnitary M).apply_symm_apply x
  rw [← hv,complex_intertwining]
  simpa only [LinearIsometryEquiv.norm_map] using complex_coordinate_norm M v

theorem all_order_bond_bound (M : ℕ) (hM : 0<M) (k : ℤ) :
    0≤actualBond M k ∧ actualBond M k≤1/2 := by
  letI : Fact (0<M) := ⟨hM⟩
  by_cases hk : k≤0
  · rw [contract_actual_bond_nonpositive M k hk]
    norm_num
  · have hk' : 0<k := lt_of_not_ge hk
    have hn : 0<k.toNat := by omega
    let n := k.toNat-1
    have he : (n:ℤ)+1=k := by dsimp [n]; omega
    have hmat := complex_matrix_adjacent M n
    rw [he] at hmat
    let A : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 := complexJacobi M
    let x : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n (1:ℂ)
    have hx : ‖x‖ = 1 := by
      dsimp only [x]
      rw [lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]
      simp
    have hA : ‖A‖ ≤ 1/2 := all_order_coordinate_bound M
    have hAx : ‖A x‖ ≤ ‖A‖ * ‖x‖ := ContinuousLinearMap.le_opNorm A x
    have hcoord : ‖A x (n+1)‖ ≤ ‖A x‖ :=
      lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (A x) (n+1)
    have hnorm : ‖complexJacobi M (lp.single 2 n (1:ℂ)) (n+1)‖≤1/2 := by
      change ‖A x (n+1)‖ ≤ 1/2
      rw [hx,mul_one] at hAx
      exact hcoord.trans (hAx.trans hA)
    have hnon : 0≤actualBond M k := by
      rw [actualBond,if_pos hk']
      positivity
    rw [hmat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnon] at hnorm
    exact ⟨hnon,hnorm⟩

def allOrderBonds (M : ℕ) (hM : 0<M) : Bonds :=
  ⟨actualBond M,all_order_bond_bound M hM⟩

theorem all_order_bonds_literal (M : ℕ) (hM : 0<M) (k : ℤ) :
    (allOrderBonds M hM).1 k=actualBond M k := rfl

end UniformLanczos.M12AllOrderBondBound
#print axioms UniformLanczos.M12AllOrderBondBound.all_order_coordinate_bound
#print axioms UniformLanczos.M12AllOrderBondBound.all_order_bond_bound
#print axioms UniformLanczos.M12AllOrderBondBound.all_order_bonds_literal
