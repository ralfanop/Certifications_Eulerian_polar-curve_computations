import Manuscript13.EllisTraceNormIdeal20261130

/-! Finite singular systems: exact variational trace norm and the
two-sided ideal bound on operators represented by such systems.
The existence of a singular system for every finite-rank operator,
and the noncommuting determinant estimate, are separate obligations. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace Manuscript13.EllisFiniteSingularSystem20261201
noncomputable section
open Manuscript13.EllisComplexGram20261128 (HC)
open Manuscript13.EllisTraceNorm20261129
open Manuscript13.EllisTraceNormIdeal20261130

theorem traceNorm_sum_rankOne {ι : Type*} (s : Finset ι) (x y : ι → HC) :
    traceNorm (∑ i ∈ s, rankOne (x i) (y i)) ≤
      ∑ i ∈ s, ENNReal.ofReal (‖x i‖ * ‖y i‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm,pairTest]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (traceNorm_add_le _ _).trans (add_le_add (traceNorm_rankOne_le _ _) ih)

def singularSum {n : ℕ} (u v : Fin n → HC) (s : Fin n → ℝ) : Op :=
  ∑ i, rankOne ((s i : ℂ) • u i) (v i)

theorem singularSum_apply {n : ℕ} (u v : Fin n → HC) (s : Fin n → ℝ)
    (hv : Orthonormal ℂ v) (j : Fin n) :
    singularSum u v s (v j) = (s j : ℂ) • u j := by
  classical
  unfold singularSum
  rw [ContinuousLinearMap.sum_apply]
  have he (i : Fin n) :
      rankOne ((s i : ℂ) • u i) (v i) (v j) =
        if i = j then (s j : ℂ) • u j else 0 := by
    change inner ℂ (v i) (v j) • ((s i : ℂ) • u i) = _
    rw [(orthonormal_iff_ite.mp hv) i j]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  simp_rw [he]
  simp [Finset.sum_ite_eq']

theorem singularSum_pairTest {n : ℕ} (u v : Fin n → HC) (s : Fin n → ℝ)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (hs : ∀ i, 0 ≤ s i) :
    pairTest u v (singularSum u v s) = ∑ i, s i := by
  unfold pairTest
  apply Finset.sum_congr rfl
  intro i hi
  rw [singularSum_apply u v s hv,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hu.norm_eq_one]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs i)]

theorem singularSum_traceNorm {n : ℕ} (u v : Fin n → HC) (s : Fin n → ℝ)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (hs : ∀ i, 0 ≤ s i) :
    traceNorm (singularSum u v s) = ENNReal.ofReal (∑ i, s i) := by
  apply le_antisymm
  · unfold singularSum
    have h := traceNorm_sum_rankOne Finset.univ (fun i => (s i : ℂ) • u i) v
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hs _),hu.norm_eq_one,hv.norm_eq_one,mul_one] at h
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hs i)]
    exact h
  · rw [← singularSum_pairTest u v s hu hv hs]
    exact pairTest_le_traceNorm u v hu hv _

theorem comp_rankOne (A : Op) (x y : HC) :
    A.comp (rankOne x y) = rankOne (A x) y := by
  apply ContinuousLinearMap.ext
  intro z
  change A (inner ℂ y z • x) = inner ℂ y z • A x
  exact map_smul A _ _

theorem rankOne_comp (A : Op) (x y : HC) :
    (rankOne x y).comp A = rankOne x (A.adjoint y) := by
  apply ContinuousLinearMap.ext
  intro z
  change inner ℂ y (A z) • x = inner ℂ (A.adjoint y) z • x
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem sandwich_singularSum {n : ℕ} (A B : Op) (u v : Fin n → HC)
    (s : Fin n → ℝ) :
    A.comp ((singularSum u v s).comp B) =
      ∑ i, rankOne ((s i : ℂ) • A (u i)) (B.adjoint (v i)) := by
  apply ContinuousLinearMap.ext
  intro z
  unfold singularSum
  change A ((∑ i, rankOne ((s i : ℂ) • u i) (v i)) (B z)) =
    (∑ i, rankOne ((s i : ℂ) • A (u i)) (B.adjoint (v i))) z
  rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change A (inner ℂ (v i) (B z) • ((s i : ℂ) • u i)) =
    inner ℂ (B.adjoint (v i)) z • ((s i : ℂ) • A (u i))
  rw [ContinuousLinearMap.adjoint_inner_left,map_smul,map_smul]

theorem sandwich_traceNorm_le {n : ℕ} (A B : Op) (u v : Fin n → HC)
    (s : Fin n → ℝ) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hs : ∀ i, 0 ≤ s i) :
    traceNorm (A.comp ((singularSum u v s).comp B)) ≤
      ENNReal.ofReal (‖A‖ * ‖B‖ * ∑ i, s i) := by
  rw [sandwich_singularSum]
  apply (traceNorm_sum_rankOne Finset.univ _ _).trans
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (hs i))]
  apply Finset.sum_le_sum
  intro i hi
  apply ENNReal.ofReal_le_ofReal
  have ha := A.le_opNorm (u i)
  have hb := B.adjoint.le_opNorm (v i)
  rw [hu.norm_eq_one,mul_one] at ha
  rw [hv.norm_eq_one,mul_one] at hb
  have hn : ‖B.adjoint‖ = ‖B‖ := ContinuousLinearMap.adjoint.norm_map B
  rw [hn] at hb
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs i)]
  calc
    s i * ‖A (u i)‖ * ‖B.adjoint (v i)‖ ≤ s i * ‖A‖ * ‖B‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (hs i)) hb (norm_nonneg _)
        (mul_nonneg (hs i) (norm_nonneg A))
    _ = _ := by ring

theorem sandwich_traceNorm_ideal {n : ℕ} (A B : Op) (u v : Fin n → HC)
    (s : Fin n → ℝ) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hs : ∀ i, 0 ≤ s i) :
    traceNorm (A.comp ((singularSum u v s).comp B)) ≤
      ENNReal.ofReal (‖A‖ * ‖B‖) * traceNorm (singularSum u v s) := by
  rw [singularSum_traceNorm u v s hu hv hs,
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact sandwich_traceNorm_le A B u v s hu hv hs

end
end Manuscript13.EllisFiniteSingularSystem20261201
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.traceNorm_sum_rankOne
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.singularSum
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.singularSum_apply
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.singularSum_pairTest
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.singularSum_traceNorm
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.comp_rankOne
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.rankOne_comp
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.sandwich_singularSum
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.sandwich_traceNorm_le
#print axioms Manuscript13.EllisFiniteSingularSystem20261201.sandwich_traceNorm_ideal
