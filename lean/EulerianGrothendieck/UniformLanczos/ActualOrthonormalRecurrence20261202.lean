import UniformLanczos.ActualWeightedTailBridge

noncomputable section
open Polynomial Set MeasureTheory
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualParityMultiplication20261130
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualWeightedTailBridge
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem59
open UniformLanczos.Lemma513SupportUniform
namespace UniformLanczos.ActualOrthonormalRecurrence20261202

def bond (M n : ℕ) : ℝ := Real.sqrt (betaM M n)/(M:ℝ)

theorem adjacent_bond (M n : ℕ) :
    actualBond M ((n:ℤ)+1) = bond M (n+1) := by
  have hi : (0:ℤ) < (n:ℤ)+1 := by omega
  have ht : ((n:ℤ)+1).toNat = n+1 := by omega
  simp [actualBond,bond,hi,ht]

/-- The complete tridiagonal matrix entry of multiplication, for the
literal Gram-Schmidt polynomials. -/
theorem multiplication_pair (M : ℕ) (hM : 4 ≤ M) (n j : ℕ) :
    momentFunctional M hM (X*normalized M hM n*normalized M hM j) =
      (if n+1=j then bond M (n+1) else 0) +
        (if n=0 then 0 else if n-1=j then bond M n else 0) := by
  by_cases hu : n+1=j
  · subst j
    rw [normalized_adjacent,adjacent_bond]
    simp [show n+1=n+1 by rfl,show n-1≠n+1 by omega]
  by_cases hd : n=j
  · subst j
    have h := actual_scaled_diagonal_zero M hM n
      (Real.sqrt (normSq M hM n))⁻¹
    change momentFunctional M hM (X*normalized M hM n*normalized M hM n)=0 at h
    rw [h,if_neg hu]
    by_cases hn : n=0
    · simp [hn]
    · simp [hn,show n-1≠n by omega]
  by_cases hl : j+1=n
  · have he : X*normalized M hM n*normalized M hM j =
        X*normalized M hM j*normalized M hM n := by ring
    rw [he,← hl,normalized_adjacent,adjacent_bond]
    simp [show j+1+1≠j by omega,show j+1≠0 by omega]
  have hzero : momentFunctional M hM (X*normalized M hM n*normalized M hM j)=0 := by
    by_cases hj : n+1<j
    · exact normalized_offband M hM n j hj
    · rw [show X*normalized M hM n*normalized M hM j =
          X*normalized M hM j*normalized M hM n by ring]
      exact normalized_offband M hM j n (by omega)
  rw [hzero,if_neg hu]
  by_cases hn : n=0
  · simp [hn]
  · simp [hn,show n-1≠j by omega]

/-- A polynomial orthogonal to every actual normalized polynomial is
zero, by the algebraic span and strict positivity of the moment form. -/
theorem polynomial_pairing_separates (M : ℕ) (hM : 4 ≤ M) (D : ℝ[X])
    (hD : ∀ j, momentFunctional M hM (D*normalized M hM j)=0) : D=0 := by
  let L := momentFunctional M hM
  let T : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun p => L (D*p)
      map_add' := by intro p q; simp [mul_add,map_add]
      map_smul' := by intro a p; simp [mul_smul_comm,map_smul] }
  have hf : ∀ j, family L j ∈ LinearMap.ker T := by
    intro j
    have hn := (Real.sqrt_pos.2 (normSq_pos M hM j)).ne'
    have he : family L j = Real.sqrt (normSq M hM j) • normalized M hM j := by
      unfold normalized P
      rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
    rw [LinearMap.mem_ker,he,map_smul]
    have hz : T (normalized M hM j) = 0 := hD j
    rw [hz,smul_zero]
  have hspan : Submodule.span ℝ (Set.range (family L)) ≤ LinearMap.ker T := by
    apply Submodule.span_le.2
    rintro _ ⟨j,rfl⟩
    exact hf j
  rw [family_span] at hspan
  have hz : T D=0 := LinearMap.mem_ker.mp (hspan (Submodule.mem_top))
  change L (D*D)=0 at hz
  by_contra hd
  exact (ne_of_gt (moment_square_pos M hM D hd)) hz

theorem actual_polynomial_recurrence (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    X*normalized M hM n =
      bond M (n+1) • normalized M hM (n+1) +
        (if n=0 then 0 else bond M n • normalized M hM (n-1)) := by
  let Q : ℝ[X] := bond M (n+1) • normalized M hM (n+1) +
    (if n=0 then 0 else bond M n • normalized M hM (n-1))
  have hz : X*normalized M hM n-Q=0 := by
    apply polynomial_pairing_separates M hM
    intro j
    dsimp [Q]
    rw [sub_mul,map_sub,multiplication_pair,add_mul,map_add]
    simp only [smul_mul_assoc,map_smul,smul_eq_mul,actual_poly_pairing]
    by_cases hn : n=0
    · by_cases h1 : n+1=j <;> simp [hn,h1]
    · simp only [if_neg hn,smul_mul_assoc,map_smul,smul_eq_mul,actual_poly_pairing]
      by_cases h1 : n+1=j <;> by_cases h2 : n-1=j <;> simp [h1,h2]
  exact sub_eq_zero.mp hz

theorem actual_recurrence (M : ℕ) (hM : 4 ≤ M) (n : ℕ) (x : ℝ) :
    x*actualPoly M hM n x =
      (Real.sqrt (betaM M (n+1))/(M:ℝ))*actualPoly M hM (n+1) x +
        (if n=0 then 0 else (Real.sqrt (betaM M n)/(M:ℝ))*actualPoly M hM (n-1) x) := by
  have h := congrArg (Polynomial.eval x) (actual_polynomial_recurrence M hM n)
  by_cases hn : n=0 <;>
    simpa [actualPoly,bond,hn,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_smul] using h

/-- The local first tail now needs only the bond-window estimate. -/
theorem actual_tail_window (M : ℕ) (hM : 4 ≤ M) (k q : ℕ)
    {r₀ s : ℝ} (hs : 0 < s)
    (hbond : ∀ m, k ≤ m+q+1 → m ≤ k+q+1 → |bond M m| ≤ r₀/2) :
    tailMass M (actualPoly M hM k) s ≤ (r₀/s)^(2*q) :=
  actual_tail_from_jacobi_window M hM k q hs (actual_recurrence M hM) hbond

end UniformLanczos.ActualOrthonormalRecurrence20261202
#print axioms UniformLanczos.ActualOrthonormalRecurrence20261202.adjacent_bond
#print axioms UniformLanczos.ActualOrthonormalRecurrence20261202.multiplication_pair
#print axioms UniformLanczos.ActualOrthonormalRecurrence20261202.polynomial_pairing_separates
#print axioms UniformLanczos.ActualOrthonormalRecurrence20261202.actual_polynomial_recurrence
#print axioms UniformLanczos.ActualOrthonormalRecurrence20261202.actual_recurrence
#print axioms UniformLanczos.ActualOrthonormalRecurrence20261202.actual_tail_window
