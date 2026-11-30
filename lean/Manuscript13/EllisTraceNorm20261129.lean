import Mathlib
import Manuscript13.EllisComplexSpectral20261128

/-! Variational trace norm (finite orthonormal pairs), exact norm of a
positive summable diagonal operator, and genuine trace-norm convergence
of the spectral finite-rank truncations. No determinant-continuity
theorem is assumed. The extension to arbitrary noncommuting finite-rank
approximants requires a further determinant perturbation estimate. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace Manuscript13.EllisTraceNorm20261129
noncomputable section
open Manuscript13.EllisComplexGram20261128 (HC)
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisComplexResolvent20261127 (birmanSchwinger)

abbrev Op := HC →L[ℂ] HC

def pairTest {n : ℕ} (u v : Fin n → HC) (T : Op) : ℝ :=
  ∑ i, ‖inner ℂ (u i) (T (v i))‖

/-- Standard variational characterization of the extended trace norm.
Both orthonormal families vary independently, even for non-selfadjoint T. -/
def traceNorm (T : Op) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → HC) (v : Fin n → HC) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v),
    ENNReal.ofReal (pairTest u v T)

theorem pairTest_nonneg {n : ℕ} (u v : Fin n → HC) (T : Op) :
    0 ≤ pairTest u v T := by
  unfold pairTest
  positivity

theorem pairTest_continuous {n : ℕ} (u v : Fin n → HC) :
    Continuous (pairTest u v) := by
  unfold pairTest
  apply continuous_finset_sum
  intro i hi
  exact ((innerSL ℂ (u i)).continuous.comp
    (ContinuousLinearMap.apply ℂ HC (v i)).continuous).norm

theorem pairTest_add_le {n : ℕ} (u v : Fin n → HC) (S T : Op) :
    pairTest u v (S+T) ≤ pairTest u v S + pairTest u v T := by
  unfold pairTest
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  change ‖inner ℂ (u i) (S (v i) + T (v i))‖ ≤ _
  rw [inner_add_right]
  exact norm_add_le _ _

theorem pairTest_smul {n : ℕ} (u v : Fin n → HC) (c : ℂ) (T : Op) :
    pairTest u v (c • T) = ‖c‖ * pairTest u v T := by
  unfold pairTest
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change ‖inner ℂ (u i) (c • T (v i))‖ = _
  rw [inner_smul_right,norm_mul]

theorem pairTest_rank_le {n : ℕ} (u v : Fin n → HC)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (w : HC) :
    pairTest u v (complexRank w) ≤ ‖w‖^2 := by
  have h1 : (∑ i : Fin n, ‖inner ℂ (u i) w‖^2) ≤ ‖w‖^2 :=
    hu.sum_inner_products_le w
  have h2 : (∑ i : Fin n, ‖inner ℂ (v i) w‖^2) ≤ ‖w‖^2 :=
    hv.sum_inner_products_le w
  calc
    _ = ∑ i : Fin n, ‖inner ℂ (u i) w‖ * ‖inner ℂ (v i) w‖ := by
      unfold pairTest
      apply Finset.sum_congr rfl
      intro i hi
      change ‖inner ℂ (u i) (inner ℂ w (v i) • w)‖ = _
      rw [inner_smul_right,norm_mul,norm_inner_symm w (v i),mul_comm]
    _ ≤ ∑ i : Fin n, (‖inner ℂ (u i) w‖^2 + ‖inner ℂ (v i) w‖^2)/2 := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [sq_nonneg (‖inner ℂ (u i) w‖ - ‖inner ℂ (v i) w‖)]
    _ = ((∑ i : Fin n, ‖inner ℂ (u i) w‖^2) +
        (∑ i : Fin n, ‖inner ℂ (v i) w‖^2))/2 := by
      simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    _ ≤ _ := by linarith

theorem pairTest_sum_le {n : ℕ} (u v : Fin n → HC) (s : Finset ℕ) (A : ℕ → Op) :
    pairTest u v (∑ i ∈ s, A i) ≤ ∑ i ∈ s, pairTest u v (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairTest]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (pairTest_add_le u v _ _).trans (add_le_add_right ih _)

theorem pairTest_diagonal_le (T : Op) (d : PositiveSpectralData T)
    {n : ℕ} (u v : Fin n → HC) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    pairTest u v T ≤ ∑' i, d.eig i := by
  have hs := (complex_rank_summable d.basis d.eig d.nonneg d.summable).hasSum
  rw [complex_rank_expansion T d.basis d.eig d.eigen d.nonneg d.summable] at hs
  have ht := (pairTest_continuous u v).continuousAt.tendsto.comp hs
  apply le_of_tendsto ht
  filter_upwards [] with s
  apply (pairTest_sum_le u v s _).trans
  calc
    _ ≤ ∑ i ∈ s, d.eig i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pairTest_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (d.nonneg i)]
      have h := pairTest_rank_le u v hu hv (d.basis i)
      rw [d.basis.orthonormal.norm_eq_one i,one_pow] at h
      simpa using mul_le_mul_of_nonneg_left h (d.nonneg i)
    _ ≤ _ := d.summable.sum_le_tsum s (fun i hi => d.nonneg i)

theorem traceNorm_upper (T : Op) (d : PositiveSpectralData T) :
    traceNorm T ≤ ENNReal.ofReal (∑' i, d.eig i) := by
  unfold traceNorm
  apply iSup_le
  intro n
  apply iSup_le
  intro u
  apply iSup_le
  intro v
  apply iSup_le
  intro hu
  apply iSup_le
  intro hv
  exact ENNReal.ofReal_le_ofReal (pairTest_diagonal_le T d u v hu hv)

theorem traceNorm_lower_section (T : Op) (d : PositiveSpectralData T) (n : ℕ) :
    ENNReal.ofReal (∑ i ∈ Finset.range n, d.eig i) ≤ traceNorm T := by
  let u : Fin n → HC := fun i => d.basis i
  have hu : Orthonormal ℂ u := d.basis.orthonormal.comp Fin.val Fin.val_injective
  have h : pairTest u u T = ∑ i ∈ Finset.range n, d.eig i := by
    unfold pairTest
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    change ‖inner ℂ (d.basis i) (T (d.basis i))‖ = d.eig i
    rw [d.eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,
      d.basis.orthonormal.norm_eq_one]
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (d.nonneg i)]
  rw [← h]
  unfold traceNorm
  exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le u
    (le_iSup_of_le hu (le_iSup (fun _ : Orthonormal ℂ u => ENNReal.ofReal (pairTest u u T)) hu))))

theorem traceNorm_exact (T : Op) (d : PositiveSpectralData T) :
    traceNorm T = ENNReal.ofReal (∑' i, d.eig i) := by
  apply le_antisymm (traceNorm_upper T d)
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp d.summable.hasSum.tendsto_sum_nat
  exact le_of_tendsto ht (Eventually.of_forall (traceNorm_lower_section T d))

def spectralSection (T : Op) (d : PositiveSpectralData T) (n : ℕ) : Op :=
  ∑ i ∈ Finset.range n, (d.eig i : ℂ) • complexRank (d.basis i)

theorem spectralSection_eigen (T : Op) (d : PositiveSpectralData T) (n j : ℕ) :
    spectralSection T d n (d.basis j) =
      (if j < n then (d.eig j : ℂ) else 0) • d.basis j := by
  classical
  unfold spectralSection
  rw [ContinuousLinearMap.sum_apply]
  have h (i : ℕ) : ((d.eig i : ℂ) • complexRank (d.basis i)) (d.basis j) =
      if i = j then (d.eig j : ℂ) • d.basis j else 0 := by
    change (d.eig i : ℂ) • (inner ℂ (d.basis i) (d.basis j) • d.basis i) = _
    rw [(orthonormal_iff_ite.mp d.basis.orthonormal) i j]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  simp_rw [h]
  by_cases hj : j < n <;> simp [Finset.sum_ite_eq',Finset.mem_range,apply_ite,hj]

def tailData (T : Op) (d : PositiveSpectralData T) (n : ℕ) :
    PositiveSpectralData (T - spectralSection T d n) where
  basis := d.basis
  eig := fun i => if i < n then 0 else d.eig i
  eigen := by
    intro i
    change T (d.basis i) - spectralSection T d n (d.basis i) = _
    rw [d.eigen,spectralSection_eigen]
    by_cases h : i < n <;> simp [h]
  nonneg := by intro i; split <;> simp [d.nonneg]
  summable := by
    apply Summable.of_nonneg_of_le _ _ d.summable
    · intro i; split <;> simp [d.nonneg]
    · intro i; split <;> simp [d.nonneg]

theorem traceNorm_tail_exact (T : Op) (d : PositiveSpectralData T) (n : ℕ) :
    traceNorm (T - spectralSection T d n) =
      ENNReal.ofReal (∑' i, if i < n then 0 else d.eig i) :=
  traceNorm_exact _ (tailData T d n)

theorem tail_mass (T : Op) (d : PositiveSpectralData T) (n : ℕ) :
    (∑' i, if i < n then 0 else d.eig i) =
      (∑' i, d.eig i) - ∑ i ∈ Finset.range n, d.eig i := by
  let f : ℕ → ℝ := fun i => if i < n then d.eig i else 0
  have hf : (∑' i, f i) = ∑ i ∈ Finset.range n, d.eig i := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [f,Finset.mem_range.mp hi]
    · intro i hi
      simp [f,show ¬ i < n from fun h => hi (Finset.mem_range.mpr h)]
  have hfs : Summable f := by
    apply Summable.of_nonneg_of_le _ _ d.summable
    · intro i; by_cases h : i < n <;> simp [f,h,d.nonneg]
    · intro i; by_cases h : i < n <;> simp [f,h,d.nonneg]
  have he : (fun i => if i < n then 0 else d.eig i) = fun i => d.eig i - f i := by
    funext i
    by_cases h : i < n <;> simp [f,h]
  rw [he,d.summable.tsum_sub hfs,hf]

theorem traceNorm_section_tendsto (T : Op) (d : PositiveSpectralData T) :
    Tendsto (fun n : ℕ => traceNorm (T - spectralSection T d n)) atTop (𝓝 0) := by
  simp_rw [traceNorm_tail_exact,tail_mass]
  have hc : Tendsto (fun _ : ℕ => ∑' i, d.eig i) atTop (𝓝 (∑' i, d.eig i)) := tendsto_const_nhds
  have h := hc.sub d.summable.hasSum.tendsto_sum_nat
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, sub_self, ENNReal.ofReal_zero] using ht

theorem weighted_traceNorm_exact (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) :
    traceNorm (birmanSchwinger a κ ha hk) = ENNReal.ofReal (Real.pi/(4*a*κ)) := by
  obtain ⟨e,eig,he,hn,hs,ht,_⟩ := complex_spectral_corollary a κ ha hk
  let d : PositiveSpectralData (birmanSchwinger a κ ha hk) := ⟨e,eig,he,hn,hs⟩
  rw [traceNorm_exact _ d]
  exact congrArg ENNReal.ofReal ht

/-- Every complete positive spectral realization gives both genuine
trace-norm approximation and the same finite determinant limit. -/
theorem weighted_traceNorm_fredholm (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ)
    (d : PositiveSpectralData (birmanSchwinger a κ ha hk)) :
    Tendsto (fun n : ℕ => traceNorm (birmanSchwinger a κ ha hk -
      spectralSection _ d n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (fredholmSection (birmanSchwinger a κ ha hk) d.basis
      (Finset.range n)).det) atTop
      (𝓝 (positiveFredholmDet _ (weighted_spectral_data a κ ha hk) : ℂ)) := by
  exact ⟨traceNorm_section_tendsto _ d,
    (fredholmSection_limit _ (weighted_spectral_data a κ ha hk) d).comp tendsto_finset_range⟩

/-- Finite complex products admit a dimension-free perturbation
bound. This is a scalar step toward arbitrary finite-rank determinants;
it neither assumes positivity nor commutativity of the original operator. -/
theorem finite_complex_product_bound (s : Finset ℕ) (z : ℕ → ℂ) :
    ‖(∏ i ∈ s, (1 + z i)) - 1‖ ≤
      Real.exp (∑ i ∈ s, ‖z i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Real.exp_add]
    let p : ℂ := ∏ j ∈ s, (1 + z j)
    let a : ℝ := Real.exp (∑ j ∈ s, ‖z j‖)
    change ‖(1 + z i) * p - 1‖ ≤ Real.exp ‖z i‖ * a - 1
    have hp : ‖p‖ ≤ a := by
      calc
        ‖p‖ = ‖(p-1)+1‖ := by congr 1 <;> ring
        _ ≤ ‖p-1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
        _ ≤ a := by
          rw [norm_one]
          change ‖p-1‖ ≤ a-1 at ih
          linarith
    have hq : ‖p-1‖ ≤ a-1 := ih
    calc
      _ = ‖(p-1) + z i * p‖ := by congr 1 <;> ring
      _ ≤ ‖p-1‖ + ‖z i * p‖ := norm_add_le _ _
      _ ≤ a-1 + ‖z i‖ * a := by
        rw [norm_mul]
        exact add_le_add hq (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
      _ = (1+‖z i‖)*a-1 := by ring
      _ ≤ _ := by
        have h := Real.add_one_le_exp ‖z i‖
        have ha : 0 ≤ a := (Real.exp_pos _).le
        have h' := mul_le_mul_of_nonneg_right h ha
        linarith

end
end Manuscript13.EllisTraceNorm20261129
#print axioms Manuscript13.EllisTraceNorm20261129.Op
#print axioms Manuscript13.EllisTraceNorm20261129.pairTest
#print axioms Manuscript13.EllisTraceNorm20261129.traceNorm
#print axioms Manuscript13.EllisTraceNorm20261129.pairTest_nonneg
#print axioms Manuscript13.EllisTraceNorm20261129.pairTest_continuous
#print axioms Manuscript13.EllisTraceNorm20261129.pairTest_add_le
#print axioms Manuscript13.EllisTraceNorm20261129.pairTest_smul
#print axioms Manuscript13.EllisTraceNorm20261129.pairTest_rank_le
#print axioms Manuscript13.EllisTraceNorm20261129.pairTest_sum_le
#print axioms Manuscript13.EllisTraceNorm20261129.pairTest_diagonal_le
#print axioms Manuscript13.EllisTraceNorm20261129.traceNorm_upper
#print axioms Manuscript13.EllisTraceNorm20261129.traceNorm_lower_section
#print axioms Manuscript13.EllisTraceNorm20261129.traceNorm_exact
#print axioms Manuscript13.EllisTraceNorm20261129.spectralSection
#print axioms Manuscript13.EllisTraceNorm20261129.spectralSection_eigen
#print axioms Manuscript13.EllisTraceNorm20261129.tailData
#print axioms Manuscript13.EllisTraceNorm20261129.traceNorm_tail_exact
#print axioms Manuscript13.EllisTraceNorm20261129.tail_mass
#print axioms Manuscript13.EllisTraceNorm20261129.traceNorm_section_tendsto
#print axioms Manuscript13.EllisTraceNorm20261129.weighted_traceNorm_exact
#print axioms Manuscript13.EllisTraceNorm20261129.weighted_traceNorm_fredholm
#print axioms Manuscript13.EllisTraceNorm20261129.finite_complex_product_bound
