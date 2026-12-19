import Manuscript13.EllisCoupledFredholm20261216
/-! Uniform trace-norm truncation of the concrete Ellis coupling ray.
The classical determinant is used only through the already explicit interface. -/
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Manuscript13.EllisCoupledSections20261217
noncomputable section
set_option maxHeartbeats 1200000
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisTraceNorm20261129 (Op spectralSection tailData tail_mass)
open Manuscript13.EllisCFCTrace20261129
open Manuscript13.EllisFredholmApplication20261204
open Manuscript13.EllisCoupledFredholm20261216
open Manuscript13.EllisBirman20261124 (spectralDet)

def ellisSection (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) : TC :=
  sectionClass (ellisTraceClass a k ha hk) (ellisData a k ha hk) n

def ellisSectionData (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    PositiveSpectralData (ellisSection a k ha hk n).1 :=
  sectionData _ (ellisData a k ha hk) n

def ellisTail (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) : TC :=
  ⟨(ellisTraceClass a k ha hk).1 - spectralSection _ (ellisData a k ha hk) n,
    diagonal_isTraceClass _ (tailData _ (ellisData a k ha hk) n)⟩

def ellisTailData (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    PositiveSpectralData (ellisTail a k ha hk n).1 :=
  tailData _ (ellisData a k ha hk) n

def coupledSection (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) : TC :=
  coupledClass (ellisSection a k ha hk n) (ellisSectionData a k ha hk n) c hc

def coupledTail (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) : TC :=
  coupledClass (ellisTail a k ha hk n) (ellisTailData a k ha hk n) c hc

theorem ellisSection_zero (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    ellisSection a k ha hk 0=0 := by
  apply Subtype.ext
  change spectralSection _ (ellisData a k ha hk) 0=0
  simp [spectralSection]

theorem ellisTail_zero (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    ellisTail a k ha hk 0=ellisTraceClass a k ha hk := by
  apply Subtype.ext
  change (ellisTraceClass a k ha hk).1 - spectralSection _ (ellisData a k ha hk) 0 = _
  simp [spectralSection]

theorem ellisTail_norm (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    ‖ellisTail a k ha hk n‖=Real.pi/(4*a*k)-
      ∑ i ∈ Finset.range n, (ellisData a k ha hk).eig i := by
  change ProbabilisticTheory.traceNorm (ellisTail a k ha hk n).1 (ellisTail a k ha hk n).2=_
  rw [cfc_traceNorm_diagonal _ (ellisTailData a k ha hk n)]
  change (∑' i, if i<n then 0 else (ellisData a k ha hk).eig i)=_
  rw [tail_mass _ (ellisData a k ha hk) n,ellisData_mass]

theorem ellisSection_norm (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    ‖ellisSection a k ha hk n‖=∑ i ∈ Finset.range n, (ellisData a k ha hk).eig i := by
  change ProbabilisticTheory.traceNorm (ellisSection a k ha hk n).1 (ellisSection a k ha hk n).2=_
  rw [cfc_traceNorm_diagonal _ (ellisSectionData a k ha hk n)]
  change (∑' i, if i<n then (ellisData a k ha hk).eig i else 0)=_
  rw [tsum_eq_sum (s := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  · intro i hi
    simp [show ¬i<n from fun h=>hi (Finset.mem_range.mpr h)]

theorem ellisSection_tail_norm_sum (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    ‖ellisSection a k ha hk n‖+‖ellisTail a k ha hk n‖=Real.pi/(4*a*k) := by
  rw [ellisSection_norm,ellisTail_norm]
  ring

theorem ellisSection_norm_succ (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    ‖ellisSection a k ha hk (n+1)‖=‖ellisSection a k ha hk n‖+(ellisData a k ha hk).eig n := by
  rw [ellisSection_norm,ellisSection_norm,Finset.sum_range_succ]

theorem ellisTail_norm_succ (a k : ℝ) (ha : 0<a) (hk : 0<k) (n : ℕ) :
    ‖ellisTail a k ha hk (n+1)‖=‖ellisTail a k ha hk n‖-(ellisData a k ha hk).eig n := by
  rw [ellisTail_norm,ellisTail_norm,Finset.sum_range_succ]
  ring

theorem ellisSection_norm_mono (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Monotone (fun n=>‖ellisSection a k ha hk n‖) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ellisSection_norm_succ]
  linarith [(ellisData a k ha hk).nonneg n]

theorem ellisTail_norm_antitone (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Antitone (fun n=>‖ellisTail a k ha hk n‖) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [ellisTail_norm_succ]
  linarith [(ellisData a k ha hk).nonneg n]

theorem ellisTail_norm_tendsto (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Tendsto (fun n=>‖ellisTail a k ha hk n‖) atTop (𝓝 0) := by
  change Tendsto (fun n => ProbabilisticTheory.traceNorm
    ((ellisTraceClass a k ha hk).1 - spectralSection _ (ellisData a k ha hk) n)
    (diagonal_isTraceClass _ (tailData _ (ellisData a k ha hk) n))) atTop (𝓝 0)
  exact cfc_tail_norm_tendsto (ellisTraceClass a k ha hk).1 (ellisData a k ha hk)

theorem coupledSection_norm (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    ‖coupledSection a k c ha hk hc n‖=c*∑ i ∈ Finset.range n, (ellisData a k ha hk).eig i := by
  unfold coupledSection
  rw [coupled_traceNorm,ellisSection_norm]

theorem coupledTail_norm (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    ‖coupledTail a k c ha hk hc n‖=c*‖ellisTail a k ha hk n‖ :=
  coupled_traceNorm _ _ c hc

theorem coupled_section_difference (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    coupledEllis a k c ha hk hc-coupledSection a k c ha hk hc n=
      coupledTail a k c ha hk hc n := by
  apply Subtype.ext
  rw [ProbabilisticTheory.TraceClass.sub_operator]
  change (c:ℂ) • (ellisTraceClass a k ha hk).1-(c:ℂ) • (ellisSection a k ha hk n).1=
    (c:ℂ) • ((ellisTraceClass a k ha hk).1-(ellisSection a k ha hk n).1)
  rw [smul_sub]

theorem coupled_section_error (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    ‖coupledEllis a k c ha hk hc-coupledSection a k c ha hk hc n‖=
      c*‖ellisTail a k ha hk n‖ := by
  rw [coupled_section_difference,coupledTail_norm]

theorem coupled_section_uniform_bound (a k c M : ℝ) (ha : 0<a) (hk : 0<k)
    (hc : 0≤c) (hM : c≤M) (n : ℕ) :
    ‖coupledEllis a k c ha hk hc-coupledSection a k c ha hk hc n‖≤M*‖ellisTail a k ha hk n‖ := by
  rw [coupled_section_error]
  exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)

theorem coupled_section_error_tendsto (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    Tendsto (fun n=>‖coupledEllis a k c ha hk hc-coupledSection a k c ha hk hc n‖) atTop (𝓝 0) := by
  simp_rw [coupled_section_error]
  simpa only [mul_zero] using tendsto_const_nhds.mul (ellisTail_norm_tendsto a k ha hk)

theorem coupled_section_tendsto (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    Tendsto (coupledSection a k c ha hk hc) atTop (𝓝 (coupledEllis a k c ha hk hc)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [norm_sub_rev]
  exact coupled_section_error_tendsto a k c ha hk hc

theorem coupled_section_det_tendsto (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    Tendsto (fun n=>D (coupledSection a k c ha hk hc n)) atTop (𝓝 (D (coupledEllis a k c ha hk hc))) :=
  hD.continuous.continuousAt.tendsto.comp (coupled_section_tendsto a k c ha hk hc)

theorem coupled_section_det_value (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (n : ℕ) :
    D (coupledSection a k c ha hk hc n)=
      (spectralDet (fun i=>if i<n then c*(ellisData a k ha hk).eig i else 0):ℂ) := by
  unfold coupledSection
  rw [coupled_det_value D hD]
  congr 2
  funext i
  change c*(if i<n then (ellisData a k ha hk).eig i else 0)=_
  split <;> simp_all

end
end Manuscript13.EllisCoupledSections20261217
#print axioms Manuscript13.EllisCoupledSections20261217.ellisSection
#print axioms Manuscript13.EllisCoupledSections20261217.ellisSectionData
#print axioms Manuscript13.EllisCoupledSections20261217.ellisTail
#print axioms Manuscript13.EllisCoupledSections20261217.ellisTailData
#print axioms Manuscript13.EllisCoupledSections20261217.coupledSection
#print axioms Manuscript13.EllisCoupledSections20261217.coupledTail
#print axioms Manuscript13.EllisCoupledSections20261217.ellisSection_zero
#print axioms Manuscript13.EllisCoupledSections20261217.ellisTail_zero
#print axioms Manuscript13.EllisCoupledSections20261217.ellisTail_norm
#print axioms Manuscript13.EllisCoupledSections20261217.ellisSection_norm
#print axioms Manuscript13.EllisCoupledSections20261217.ellisSection_tail_norm_sum
#print axioms Manuscript13.EllisCoupledSections20261217.ellisSection_norm_succ
#print axioms Manuscript13.EllisCoupledSections20261217.ellisTail_norm_succ
#print axioms Manuscript13.EllisCoupledSections20261217.ellisSection_norm_mono
#print axioms Manuscript13.EllisCoupledSections20261217.ellisTail_norm_antitone
#print axioms Manuscript13.EllisCoupledSections20261217.ellisTail_norm_tendsto
#print axioms Manuscript13.EllisCoupledSections20261217.coupledSection_norm
#print axioms Manuscript13.EllisCoupledSections20261217.coupledTail_norm
#print axioms Manuscript13.EllisCoupledSections20261217.coupled_section_difference
#print axioms Manuscript13.EllisCoupledSections20261217.coupled_section_error
#print axioms Manuscript13.EllisCoupledSections20261217.coupled_section_uniform_bound
#print axioms Manuscript13.EllisCoupledSections20261217.coupled_section_error_tendsto
#print axioms Manuscript13.EllisCoupledSections20261217.coupled_section_tendsto
#print axioms Manuscript13.EllisCoupledSections20261217.coupled_section_det_tendsto
#print axioms Manuscript13.EllisCoupledSections20261217.coupled_section_det_value
