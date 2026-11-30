import Manuscript13.EllisTraceNorm20261129

/-! General (not merely positive or diagonal) variational trace-norm
estimates for arbitrary bounded complex operators. These are needed
when comparing an arbitrary finite-rank approximant to the certified
spectral sections. No arbitrary-determinant continuity is assumed. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace Manuscript13.EllisTraceNormIdeal20261130
noncomputable section
open Manuscript13.EllisComplexGram20261128 (HC)
open Manuscript13.EllisTraceNorm20261129
open Manuscript13.EllisComplexSpectral20261128

theorem pairTest_le_traceNorm {n : ℕ} (u v : Fin n → HC)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (T : Op) :
    ENNReal.ofReal (pairTest u v T) ≤ traceNorm T := by
  unfold traceNorm
  exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le v
    (le_iSup_of_le hu (le_iSup (fun _ : Orthonormal ℂ v =>
      ENNReal.ofReal (pairTest u v T)) hv))))

theorem traceNorm_add_le (S T : Op) :
    traceNorm (S+T) ≤ traceNorm S + traceNorm T := by
  unfold traceNorm
  refine iSup_le fun n => iSup_le fun u => iSup_le fun v =>
    iSup_le fun hu => iSup_le fun hv => ?_
  change ENNReal.ofReal (pairTest u v (S+T)) ≤ traceNorm S + traceNorm T
  calc
    _ ≤ ENNReal.ofReal (pairTest u v S + pairTest u v T) :=
      ENNReal.ofReal_le_ofReal (pairTest_add_le u v S T)
    _ = ENNReal.ofReal (pairTest u v S) + ENNReal.ofReal (pairTest u v T) :=
      ENNReal.ofReal_add (pairTest_nonneg u v S) (pairTest_nonneg u v T)
    _ ≤ _ := add_le_add (pairTest_le_traceNorm u v hu hv S)
      (pairTest_le_traceNorm u v hu hv T)

theorem pairTest_neg {n : ℕ} (u v : Fin n → HC) (T : Op) :
    pairTest u v (-T) = pairTest u v T := by
  unfold pairTest
  apply Finset.sum_congr rfl
  intro i hi
  change ‖inner ℂ (u i) (-T (v i))‖ = _
  rw [inner_neg_right,norm_neg]

theorem traceNorm_neg (T : Op) : traceNorm (-T) = traceNorm T := by
  unfold traceNorm
  simp_rw [pairTest_neg]

theorem traceNorm_sub_swap (S T : Op) :
    traceNorm (S-T) = traceNorm (T-S) := by
  rw [← traceNorm_neg (T-S),neg_sub]

theorem traceNorm_sub_triangle (S T R : Op) :
    traceNorm (S-R) ≤ traceNorm (S-T)+traceNorm (T-R) := by
  have h : S-R = (S-T)+(T-R) := by abel
  rw [h]
  exact traceNorm_add_le _ _

def rankOne (u v : HC) : Op := (innerSL ℂ v).smulRight u

theorem pairTest_rankOne_le {n : ℕ} (u v : Fin n → HC)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (x y : HC) :
    pairTest u v (rankOne x y) ≤ ‖x‖ * ‖y‖ := by
  have hx : (∑ i : Fin n, ‖inner ℂ (u i) x‖^2) ≤ ‖x‖^2 :=
    hu.sum_inner_products_le x
  have hy : (∑ i : Fin n, ‖inner ℂ (v i) y‖^2) ≤ ‖y‖^2 :=
    hv.sum_inner_products_le y
  calc
    _ = ∑ i : Fin n, ‖inner ℂ (u i) x‖ * ‖inner ℂ (v i) y‖ := by
      unfold pairTest
      apply Finset.sum_congr rfl
      intro i hi
      change ‖inner ℂ (u i) (inner ℂ y (v i) • x)‖ = _
      rw [inner_smul_right,norm_mul,norm_inner_symm y (v i),mul_comm]
    _ ≤ Real.sqrt (∑ i : Fin n, ‖inner ℂ (u i) x‖^2) *
          Real.sqrt (∑ i : Fin n, ‖inner ℂ (v i) y‖^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ ≤ ‖x‖ * ‖y‖ := by
      apply mul_le_mul
      · simpa only [Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hx
      · simpa only [Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt hy
      · positivity
      · positivity

theorem traceNorm_rankOne_le (x y : HC) :
    traceNorm (rankOne x y) ≤ ENNReal.ofReal (‖x‖*‖y‖) := by
  unfold traceNorm
  exact iSup_le fun n => iSup_le fun u => iSup_le fun v =>
    iSup_le fun hu => iSup_le fun hv =>
      ENNReal.ofReal_le_ofReal (pairTest_rankOne_le u v hu hv x y)

theorem traceNorm_finite_rankOne_sum_le (s : Finset ℕ) (x y : ℕ → HC) :
    traceNorm (∑ i ∈ s, rankOne (x i) (y i)) ≤
      ∑ i ∈ s, ENNReal.ofReal (‖x i‖*‖y i‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm,pairTest]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (traceNorm_add_le _ _).trans (add_le_add (traceNorm_rankOne_le _ _) ih)

theorem arbitrary_approximant_section_bound (T : Op) (d : PositiveSpectralData T)
    (S : Op) (n : ℕ) :
    traceNorm (S-spectralSection T d n) ≤
      traceNorm (S-T) + ENNReal.ofReal (∑' i, d.eig i - ∑ i ∈ Finset.range n,d.eig i) := by
  have h := traceNorm_sub_triangle S T (spectralSection T d n)
  rwa [traceNorm_tail_exact,tail_mass] at h

theorem arbitrary_approximant_section_tendsto (T : Op) (d : PositiveSpectralData T)
    (S : ℕ → Op) (hS : Tendsto (fun n => traceNorm (S n-T)) atTop (𝓝 0)) :
    Tendsto (fun n => traceNorm (S n-spectralSection T d n)) atTop (𝓝 0) := by
  have htail := traceNorm_section_tendsto T d
  have hadd : Tendsto (fun n => traceNorm (S n-T) +
      traceNorm (T-spectralSection T d n)) atTop (𝓝 0) := by
    simpa using hS.add htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
    (fun _ => bot_le) (fun n => traceNorm_sub_triangle _ _ _)

end
end Manuscript13.EllisTraceNormIdeal20261130
#print axioms Manuscript13.EllisTraceNormIdeal20261130.pairTest_le_traceNorm
#print axioms Manuscript13.EllisTraceNormIdeal20261130.traceNorm_add_le
#print axioms Manuscript13.EllisTraceNormIdeal20261130.pairTest_neg
#print axioms Manuscript13.EllisTraceNormIdeal20261130.traceNorm_neg
#print axioms Manuscript13.EllisTraceNormIdeal20261130.traceNorm_sub_swap
#print axioms Manuscript13.EllisTraceNormIdeal20261130.traceNorm_sub_triangle
#print axioms Manuscript13.EllisTraceNormIdeal20261130.rankOne
#print axioms Manuscript13.EllisTraceNormIdeal20261130.pairTest_rankOne_le
#print axioms Manuscript13.EllisTraceNormIdeal20261130.traceNorm_rankOne_le
#print axioms Manuscript13.EllisTraceNormIdeal20261130.traceNorm_finite_rankOne_sum_le
#print axioms Manuscript13.EllisTraceNormIdeal20261130.arbitrary_approximant_section_bound
#print axioms Manuscript13.EllisTraceNormIdeal20261130.arbitrary_approximant_section_tendsto
