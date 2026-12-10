import UniformLanczos.M12AllOrderComplexMatrix

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open UniformLanczos.M12AllOrderComplexBasis UniformLanczos.M12AllOrderComplexMatrix
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate complex_coordinate_ae)
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12AllOrderLiteralJacobi

theorem complex_jacobi_apply (M : ℕ) [Fact (0 < M)]
    (x : lp (fun _ : ℕ => ℂ) 2) (i : ℕ) :
    complexJacobi M x i =
      (actualBond M (i:ℤ):ℂ)*x (i-1) +
        (actualBond M ((i:ℤ)+1):ℂ)*x (i+1) := by
  have hx := lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) x
  have hT := hx.mapL (complexJacobi M)
  let ev : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun y => y i
        map_add' := by intro a b; rfl
        map_smul' := by intro c y; rfl } 1
      (by intro y; simpa using lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) y i)
  have he := hT.mapL ev
  have hsingle (j : ℕ) :
      complexJacobi M (lp.single 2 j (x j)) i =
        x j * ((if i=j+1 then (actualBond M (i:ℤ):ℂ) else 0) +
          (if j=i+1 then (actualBond M (j:ℤ):ℂ) else 0)) := by
    have hvec : (lp.single 2 j (x j) : lp (fun _ : ℕ => ℂ) 2) =
        (x j : ℂ) • (lp.single 2 j (1:ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
      ext k
      by_cases h : j=k <;> simp [lp.single_apply,h,eq_comm]
    rw [hvec,map_smul]
    change x j * complexJacobi M (lp.single 2 j (1:ℂ)) i = _
    rw [complex_matrix_column]
  have hsum : HasSum (fun j : ℕ => x j * ((if i=j+1 then (actualBond M (i:ℤ):ℂ) else 0) +
          (if j=i+1 then (actualBond M (j:ℤ):ℂ) else 0))) (complexJacobi M x i) := by
    convert he using 1
    funext j
    exact (hsingle j).symm
  rw [← hsum.tsum_eq]
  by_cases hi : i=0
  · subst i
    rw [tsum_eq_single 1]
    · simp [actualBond, mul_comm]
    · intro j hj
      simp [show ¬ (0 = j+1) by omega, show j ≠ 0+1 by omega]
  · have hi' : 0 < i := Nat.pos_of_ne_zero hi
    have heq : ∀ j : ℕ, (if i=j+1 then (actualBond M (i:ℤ):ℂ) else 0) =
        (if j=i-1 then (actualBond M (i:ℤ):ℂ) else 0) := by
      intro j
      by_cases h : i=j+1
      · simp [h]
      · rw [if_neg h,if_neg (by omega : j ≠ i-1)]
    simp_rw [heq,mul_add,mul_ite,mul_zero]
    rw [tsum_add]
    · rw [tsum_eq_single (i-1), tsum_eq_single (i+1)]
      · push_cast
        simp [mul_comm]
      · intro j hj
        simp [hj]
      · intro j hj
        simp [hj]
    · exact summable_of_ne_finset_zero (s:={i-1}) (by intro j hj; simp_all)
    · exact summable_of_ne_finset_zero (s:={i+1}) (by intro j hj; simp_all)

/-- Literal recurrence in the spectral coordinates of the actual weighted measure. -/
theorem complex_unitary_literal (M : ℕ) [Fact (0 < M)] (v : ComplexH M) (i : ℕ) :
    complexUnitary M (complexCoordinate M v) i =
      (actualBond M (i:ℤ):ℂ)*complexUnitary M v (i-1) +
        (actualBond M ((i:ℤ)+1):ℂ)*complexUnitary M v (i+1) := by
  rw [← complex_intertwining,complex_jacobi_apply]


/-- The integral representation is in the actual weighted complex Hilbert space. -/
theorem complex_unitary_integral (M : ℕ) [Fact (0 < M)] (v : ComplexH M) (i : ℕ) :
    complexUnitary M v i =
      ∫ x : supportInterval, ⟪(complexBasis M i) x, v x⟫_ℂ ∂weightedMeasure M := by
  unfold complexUnitary
  rw [HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def]

theorem complex_jacobi_integral (M : ℕ) [Fact (0 < M)]
    (v : ComplexH M) (i : ℕ) :
    complexJacobi M (complexUnitary M v) i =
      ∫ x : supportInterval, ⟪(complexBasis M i) x, ((x:ℝ):ℂ)*v x⟫_ℂ ∂weightedMeasure M := by
  rw [complex_intertwining, complex_unitary_integral]
  apply integral_congr_ae
  filter_upwards [complex_coordinate_ae M v] with x hx
  change complexCoordinate M v x = _ at hx
  rw [hx]

end UniformLanczos.M12AllOrderLiteralJacobi
#print axioms UniformLanczos.M12AllOrderLiteralJacobi.complex_jacobi_apply
#print axioms UniformLanczos.M12AllOrderLiteralJacobi.complex_unitary_literal
#print axioms UniformLanczos.M12AllOrderLiteralJacobi.complex_unitary_integral
#print axioms UniformLanczos.M12AllOrderLiteralJacobi.complex_jacobi_integral
