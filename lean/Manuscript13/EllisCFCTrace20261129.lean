import Manuscript13.EllisTraceNorm20261129
import GegenbauerFock.PhyslibTraceBasisIndependence

/-! Reuse the existing generic complex CFC trace-class definition in
GegenbauerFock rather than identify a new trace norm by fiat. The
positive spectral trace and the CFC absolute-value trace agree, and
the concrete spectral truncations converge in this genuine norm. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology ComplexOrder
namespace Manuscript13.EllisCFCTrace20261129
noncomputable section
open Manuscript13.EllisComplexGram20261128 (HC)
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisTraceNorm20261129
open Manuscript13.EllisComplexResolvent20261127 (birmanSchwinger)

theorem diagonal_order_nonneg (T : Op) (d : PositiveSpectralData T) : 0 ≤ T := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex T).mpr
  intro x
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (diagonal_selfAdjoint T d.basis d.eig d.eigen)) x x
  have hc : star (inner ℂ (T x) x) = inner ℂ (T x) x := by
    exact (inner_conj_symm (𝕜 := ℂ) x (T x)).trans hsym.symm
  have hi : (inner ℂ (T x) x).im = 0 := by
    have hh := congrArg Complex.im hc
    change -(inner ℂ (T x) x).im = (inner ℂ (T x) x).im at hh
    linarith
  constructor
  · apply Complex.ext <;> simp [hi]
  · rw [inner_re_symm (𝕜 := ℂ) (T x) x]
    exact diagonal_positive T d.basis d.eig d.eigen d.nonneg x

theorem diagonal_value (T : Op) (d : PositiveSpectralData T) (i : ℕ) :
    (inner ℂ (d.basis i) (T (d.basis i))).re = d.eig i := by
  rw [d.eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,
    d.basis.orthonormal.norm_eq_one]
  simp

/-- The basis indexed by its actual range, as required by the existing
source-compatible CFC trace-class witness. -/
def rangeBasis (e : HilbertBasis ℕ ℂ HC) : HilbertBasis (Set.range (e : ℕ → HC)) ℂ HC := by
  let q := Equiv.ofInjective (e : ℕ → HC) (Orthonormal.linearIndependent e.orthonormal).injective
  let v : Set.range (e : ℕ → HC) → HC := fun i => e (q.symm i)
  have ho : Orthonormal ℂ v := e.orthonormal.comp q.symm q.symm.injective
  have hr : Set.range v = Set.range (e : ℕ → HC) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨q.symm i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨q i,by simp [v]⟩
  have ht : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [hr,← Submodule.orthogonal_closure,e.dense_span,Submodule.top_orthogonal_eq_bot]
  exact HilbertBasis.mkOfOrthogonalEqBot ho ht

theorem rangeBasis_apply (e : HilbertBasis ℕ ℂ HC) (i : Set.range (e : ℕ → HC)) :
    rangeBasis e i = e ((Equiv.ofInjective (e : ℕ → HC) (Orthonormal.linearIndependent e.orthonormal).injective).symm i) := by
  simp [rangeBasis]

theorem diagonal_isTraceClass (T : Op) (d : PositiveSpectralData T) :
    ProbabilisticTheory.IsTraceClass T := by
  apply ProbabilisticTheory.isTraceClass_of_nonneg_of_summable T (diagonal_order_nonneg T d)
    (rangeBasis d.basis)
  simp_rw [rangeBasis_apply,diagonal_value]
  exact ((Equiv.ofInjective (d.basis : ℕ → HC)
    (Orthonormal.linearIndependent d.basis.orthonormal).injective).symm.summable_iff).mpr d.summable

private theorem generic_positive_trace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (T : V →L[ℂ] V)
    (hT : 0 ≤ T) (h : ProbabilisticTheory.IsTraceClass T)
    (e : HilbertBasis ℕ ℂ V) :
    ProbabilisticTheory.traceNorm T h = ∑' i, (inner ℂ (e i) (T (e i))).re := by
  rw [ProbabilisticTheory.traceNorm_eq_of_hilbertBasis h e, CFC.abs_of_nonneg T hT]

theorem cfc_traceNorm_diagonal (T : Op) (d : PositiveSpectralData T)
    (h : ProbabilisticTheory.IsTraceClass T) :
    ProbabilisticTheory.traceNorm T h = ∑' i, d.eig i := by
  rw [generic_positive_trace T (diagonal_order_nonneg T d) h d.basis]
  exact tsum_congr (diagonal_value T d)

theorem cfc_variational_agree (T : Op) (d : PositiveSpectralData T) :
    ENNReal.ofReal (ProbabilisticTheory.traceNorm T (diagonal_isTraceClass T d)) =
      traceNorm T := by
  rw [cfc_traceNorm_diagonal T d,traceNorm_exact T d]

theorem weighted_isTraceClass (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) :
    ProbabilisticTheory.IsTraceClass (birmanSchwinger a κ ha hk) :=
  diagonal_isTraceClass _ (Classical.choice (weighted_spectral_data a κ ha hk))

theorem weighted_cfc_traceNorm (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) :
    ProbabilisticTheory.traceNorm (birmanSchwinger a κ ha hk) (weighted_isTraceClass a κ ha hk) =
      Real.pi/(4*a*κ) := by
  obtain ⟨e,eig,he,hn,hs,ht,_⟩ := complex_spectral_corollary a κ ha hk
  let d : PositiveSpectralData (birmanSchwinger a κ ha hk) := ⟨e,eig,he,hn,hs⟩
  rw [cfc_traceNorm_diagonal _ d]
  exact ht

theorem cfc_tail_norm_tendsto (T : Op) (d : PositiveSpectralData T) :
    Tendsto (fun n : ℕ => ProbabilisticTheory.traceNorm (T - spectralSection T d n)
      (diagonal_isTraceClass _ (tailData T d n))) atTop (𝓝 0) := by
  have h (n : ℕ) : ProbabilisticTheory.traceNorm (T - spectralSection T d n)
      (diagonal_isTraceClass _ (tailData T d n)) =
      (∑' i, d.eig i) - ∑ i ∈ Finset.range n, d.eig i := by
    rw [cfc_traceNorm_diagonal _ (tailData T d n)]
    exact tail_mass T d n
  simp_rw [h]
  have hc : Tendsto (fun _ : ℕ => ∑' i, d.eig i) atTop (𝓝 (∑' i, d.eig i)) := tendsto_const_nhds
  simpa using hc.sub d.summable.hasSum.tendsto_sum_nat

end
end Manuscript13.EllisCFCTrace20261129
#print axioms Manuscript13.EllisCFCTrace20261129.diagonal_order_nonneg
#print axioms Manuscript13.EllisCFCTrace20261129.diagonal_value
#print axioms Manuscript13.EllisCFCTrace20261129.rangeBasis
#print axioms Manuscript13.EllisCFCTrace20261129.rangeBasis_apply
#print axioms Manuscript13.EllisCFCTrace20261129.diagonal_isTraceClass
#print axioms Manuscript13.EllisCFCTrace20261129.cfc_traceNorm_diagonal
#print axioms Manuscript13.EllisCFCTrace20261129.cfc_variational_agree
#print axioms Manuscript13.EllisCFCTrace20261129.weighted_isTraceClass
#print axioms Manuscript13.EllisCFCTrace20261129.weighted_cfc_traceNorm
#print axioms Manuscript13.EllisCFCTrace20261129.cfc_tail_norm_tendsto
