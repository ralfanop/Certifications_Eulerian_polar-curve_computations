import Manuscript13.EllisCFCTrace20261129
import GegenbauerFock.PhyslibTraceClassNormedGroup

/-! M13 Corollary 4.12: application of the classical Fredholm theorem to
the actual certified Birman--Schwinger operator, using the existing
CFC trace-class type and its genuine norm. Classical inputs (not
reproved, not introduced as axioms): continuity of the ordinary
Fredholm determinant on S1, and its eigenvalue product formula on
positive trace-class operators. Reference: B. Simon, Trace Ideals
and Their Applications, 2nd ed., AMS 2005, Ch. 3,
doi:10.1090/surv/120. The external input is explicit in every
determinant statement below. -/
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Manuscript13.EllisFredholmApplication20261204
noncomputable section
open Manuscript13.EllisComplexGram20261128 (HC)
open Manuscript13.EllisComplexResolvent20261127 (birmanSchwinger)
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisTraceNorm20261129 (Op spectralSection tailData)
open Manuscript13.EllisCFCTrace20261129

abbrev TC := ProbabilisticTheory.TraceClass HC

def ellisTraceClass (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) : TC :=
  ProbabilisticTheory.TraceClass.ofOperator HC (birmanSchwinger a κ ha hk)
    (weighted_isTraceClass a κ ha hk)

theorem ellisTraceClass_norm (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) :
    ‖ellisTraceClass a κ ha hk‖ = Real.pi/(4*a*κ) := by
  change ProbabilisticTheory.traceNorm (birmanSchwinger a κ ha hk)
    (weighted_isTraceClass a κ ha hk) = _
  exact weighted_cfc_traceNorm a κ ha hk

def sectionData (T : Op) (d : PositiveSpectralData T) (n : ℕ) :
    PositiveSpectralData (spectralSection T d n) where
  basis := d.basis
  eig := fun i => if i < n then d.eig i else 0
  eigen := by
    intro i
    rw [Manuscript13.EllisTraceNorm20261129.spectralSection_eigen T d n]
    by_cases hi : i < n <;> simp [hi]
  nonneg := by intro i; split <;> simp [d.nonneg]
  summable := by
    apply Summable.of_nonneg_of_le _ _ d.summable
    · intro i; split <;> simp [d.nonneg]
    · intro i; split <;> simp [d.nonneg]

def sectionClass (T : TC) (d : PositiveSpectralData T.1) (n : ℕ) : TC :=
  ⟨spectralSection T.1 d n, diagonal_isTraceClass _ (sectionData T.1 d n)⟩

theorem sectionClass_tendsto (T : TC) (d : PositiveSpectralData T.1) :
    Tendsto (sectionClass T d) atTop (𝓝 T) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (n : ℕ) : ‖sectionClass T d n - T‖ =
      ProbabilisticTheory.traceNorm (T.1-spectralSection T.1 d n)
        (diagonal_isTraceClass _ (tailData T.1 d n)) := by
    rw [norm_sub_rev]
    change ProbabilisticTheory.traceNorm (T - sectionClass T d n).1
      (T - sectionClass T d n).2 = _
    simp only [ProbabilisticTheory.TraceClass.sub_operator] <;> rfl
  simp_rw [he]
  exact cfc_tail_norm_tendsto T.1 d

/-- The classical Fredholm theorem is an explicit interface on the
actual existing S1 space. No opaque axiom or manufactured determinant. -/
structure ClassicalFredholm (D : TC → ℂ) : Prop where
  continuous : Continuous D
  spectral : ∀ (T : TC) (d : PositiveSpectralData T.1),
    D T = (positiveFredholmDet T.1 ⟨d⟩ : ℂ)

/-- The manuscript-specific value and bounds, obtained by applying the
classical eigenvalue product formula to certified positive spectral data. -/
theorem ellisFredholm_value (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) :
    D (ellisTraceClass a κ ha hk) =
      (positiveFredholmDet (birmanSchwinger a κ ha hk)
        (weighted_spectral_data a κ ha hk) : ℂ) := by
  let d := Classical.choice (weighted_spectral_data a κ ha hk)
  exact hD.spectral (ellisTraceClass a κ ha hk) d

theorem ellisFredholm_bound (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) :
    (D (ellisTraceClass a κ ha hk)).im = 0 ∧
      1 < (D (ellisTraceClass a κ ha hk)).re ∧
      (D (ellisTraceClass a κ ha hk)).re ≤ Real.exp (Real.pi/(4*a*κ)) := by
  rw [ellisFredholm_value D hD a κ ha hk]
  constructor
  · exact Complex.ofReal_im _
  · simpa only [Complex.ofReal_re] using (weighted_fredholm_bound a κ ha hk)

/-- Arbitrary approximants in genuine trace norm, not required to be
positive, normal, commuting or spectral truncations. For finite-rank
approximants D(S n) is the ordinary determinant by the classical
finite-rank restriction property of the Fredholm determinant. -/
theorem ellisFredholm_arbitrary_limit (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) (S : ℕ → TC)
    (hS : Tendsto (fun n => ‖S n - ellisTraceClass a κ ha hk‖) atTop (𝓝 0)) :
    Tendsto (fun n => D (S n)) atTop
      (𝓝 (positiveFredholmDet (birmanSchwinger a κ ha hk)
        (weighted_spectral_data a κ ha hk) : ℂ)) := by
  have ht : Tendsto S atTop (𝓝 (ellisTraceClass a κ ha hk)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hS
  rw [← ellisFredholm_value D hD a κ ha hk]
  exact hD.continuous.continuousAt.tendsto.comp ht

end
end Manuscript13.EllisFredholmApplication20261204
#print axioms Manuscript13.EllisFredholmApplication20261204.TC
#print axioms Manuscript13.EllisFredholmApplication20261204.ellisTraceClass
#print axioms Manuscript13.EllisFredholmApplication20261204.ellisTraceClass_norm
#print axioms Manuscript13.EllisFredholmApplication20261204.sectionData
#print axioms Manuscript13.EllisFredholmApplication20261204.sectionClass
#print axioms Manuscript13.EllisFredholmApplication20261204.sectionClass_tendsto
#print axioms Manuscript13.EllisFredholmApplication20261204.ClassicalFredholm
#print axioms Manuscript13.EllisFredholmApplication20261204.ellisFredholm_value
#print axioms Manuscript13.EllisFredholmApplication20261204.ellisFredholm_bound
#print axioms Manuscript13.EllisFredholmApplication20261204.ellisFredholm_arbitrary_limit
