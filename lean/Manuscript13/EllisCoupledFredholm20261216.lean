import Manuscript13.EllisFredholmApplication20261204
import Manuscript13.EllisTraceNormIdeal20261130

/-! Coupling dependence of the concrete Ellis trace-class operator.
The classical Fredholm determinant remains the explicit imported
interface from the certified application; no classical theorem is
reproved. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace Manuscript13.EllisCoupledFredholm20261216
noncomputable section
open Manuscript13.EllisComplexGram20261128 (HC)
open Manuscript13.EllisComplexResolvent20261127 (birmanSchwinger)
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisTraceNorm20261129 (Op)
open Manuscript13.EllisCFCTrace20261129
open Manuscript13.EllisFredholmApplication20261204
open Manuscript13.EllisBirman20261124 (spectralDet spectral_det_bounds)
open Manuscript13.EllisFredholmProduct20261127 (log_summable)

def coupledData (T : Op) (d : PositiveSpectralData T) (c : ℝ) (hc : 0 ≤ c) :
    PositiveSpectralData ((c : ℂ) • T) where
  basis := d.basis
  eig := fun i => c*d.eig i
  eigen := by
    intro i
    change (c : ℂ) • T (d.basis i) = _
    rw [d.eigen,smul_smul,Complex.ofReal_mul]
  nonneg := fun i => mul_nonneg hc (d.nonneg i)
  summable := d.summable.mul_left c

def coupledClass (T : TC) (d : PositiveSpectralData T.1) (c : ℝ) (hc : 0 ≤ c) : TC :=
  ⟨(c : ℂ) • T.1,diagonal_isTraceClass _ (coupledData T.1 d c hc)⟩

theorem coupled_traceNorm (T : TC) (d : PositiveSpectralData T.1) (c : ℝ) (hc : 0 ≤ c) :
    ‖coupledClass T d c hc‖ = c*‖T‖ := by
  change ProbabilisticTheory.traceNorm ((c : ℂ) • T.1)
    (diagonal_isTraceClass _ (coupledData T.1 d c hc)) =
      c*ProbabilisticTheory.traceNorm T.1 T.2
  rw [cfc_traceNorm_diagonal _ (coupledData T.1 d c hc),cfc_traceNorm_diagonal _ d]
  change (∑' i, c*d.eig i) = _
  rw [tsum_mul_left]

theorem coupled_zero (T : TC) (d : PositiveSpectralData T.1) : coupledClass T d 0 le_rfl = 0 := by
  apply Subtype.ext
  change ((0:ℂ) • T.1) = 0
  simp

theorem coupled_one (T : TC) (d : PositiveSpectralData T.1) : coupledClass T d 1 zero_le_one = T := by
  apply Subtype.ext
  change ((1:ℂ) • T.1) = T.1
  simp

theorem coupled_add (T : TC) (d : PositiveSpectralData T.1) (c e : ℝ)
    (hc : 0 ≤ c) (he : 0 ≤ e) :
    coupledClass T d (c+e) (add_nonneg hc he) = coupledClass T d c hc + coupledClass T d e he := by
  apply Subtype.ext
  change ((↑(c+e) : ℂ) • T.1) = (c : ℂ) • T.1 + (e : ℂ) • T.1
  rw [Complex.ofReal_add,add_smul]

theorem coupled_det_value (D : TC → ℂ) (hD : ClassicalFredholm D)
    (T : TC) (d : PositiveSpectralData T.1) (c : ℝ) (hc : 0 ≤ c) :
    D (coupledClass T d c hc) = (spectralDet (fun i => c*d.eig i) : ℂ) := by
  rw [hD.spectral (coupledClass T d c hc) (coupledData T.1 d c hc)]
  congr 1
  exact positiveFredholmDet_eq _ _ (coupledData T.1 d c hc)

theorem coupled_det_zero (D : TC → ℂ) (hD : ClassicalFredholm D)
    (T : TC) (d : PositiveSpectralData T.1) :
    D (coupledClass T d 0 le_rfl) = 1 := by
  rw [coupled_det_value D hD T d 0 le_rfl]
  simp [spectralDet]

theorem coupled_det_real (D : TC → ℂ) (hD : ClassicalFredholm D)
    (T : TC) (d : PositiveSpectralData T.1) (c : ℝ) (hc : 0 ≤ c) :
    (D (coupledClass T d c hc)).im = 0 := by
  rw [coupled_det_value D hD T d c hc]
  exact Complex.ofReal_im _

theorem coupled_det_nonnegative (D : TC → ℂ) (hD : ClassicalFredholm D)
    (T : TC) (d : PositiveSpectralData T.1) (c : ℝ) (hc : 0 ≤ c) :
    1 ≤ (D (coupledClass T d c hc)).re := by
  rw [coupled_det_value D hD T d c hc,Complex.ofReal_re]
  unfold spectralDet
  calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ _ := Real.exp_le_exp.mpr (tsum_nonneg (fun i => Real.log_nonneg (by have h := mul_nonneg hc (d.nonneg i); dsimp; linarith)))

/-
  apply tsum_nonneg
  intro i
  exact Real.log_nonneg (by linarith [mul_nonneg hc (d.nonneg i)])
-/

theorem coupled_det_monotone (D : TC → ℂ) (hD : ClassicalFredholm D)
    (T : TC) (d : PositiveSpectralData T.1) (c e : ℝ) (hc : 0 ≤ c) (he : c ≤ e) :
    (D (coupledClass T d c hc)).re ≤
      (D (coupledClass T d e (hc.trans he))).re := by
  rw [coupled_det_value D hD T d c hc,coupled_det_value D hD T d e (hc.trans he)]
  simp only [Complex.ofReal_re]
  unfold spectralDet
  apply Real.exp_le_exp.mpr
  apply Summable.tsum_le_tsum
  · intro i
    exact Real.log_le_log (by linarith [mul_nonneg hc (d.nonneg i)])
      (by dsimp; linarith [mul_le_mul_of_nonneg_right he (d.nonneg i)])
  · exact log_summable _ (fun i => mul_nonneg hc (d.nonneg i)) (d.summable.mul_left c)
  · exact log_summable _ (fun i => mul_nonneg (hc.trans he) (d.nonneg i)) (d.summable.mul_left e)

def ellisData (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) :
    PositiveSpectralData (ellisTraceClass a κ ha hk).1 :=
  Classical.choice (weighted_spectral_data a κ ha hk)

def coupledEllis (a κ c : ℝ) (ha : 0 < a) (hk : 0 < κ) (hc : 0 ≤ c) : TC :=
  coupledClass (ellisTraceClass a κ ha hk) (ellisData a κ ha hk) c hc

theorem ellisData_mass (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) :
    (∑' i, (ellisData a κ ha hk).eig i) = Real.pi/(4*a*κ) := by
  let d := ellisData a κ ha hk
  have h := weighted_cfc_traceNorm a κ ha hk
  have h' : ProbabilisticTheory.traceNorm (ellisTraceClass a κ ha hk).1 (ellisTraceClass a κ ha hk).2 = Real.pi/(4*a*κ) := h
  rw [cfc_traceNorm_diagonal _ d] at h'
  exact h'

theorem coupledEllis_norm (a κ c : ℝ) (ha : 0 < a) (hk : 0 < κ) (hc : 0 ≤ c) :
    ‖coupledEllis a κ c ha hk hc‖ = c*Real.pi/(4*a*κ) := by
  unfold coupledEllis
  rw [coupled_traceNorm,ellisTraceClass_norm]
  ring

theorem coupledEllis_det_bound (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a κ c : ℝ) (ha : 0 < a) (hk : 0 < κ) (hc : 0 < c) :
    1 < (D (coupledEllis a κ c ha hk hc.le)).re ∧
      (D (coupledEllis a κ c ha hk hc.le)).re ≤ Real.exp (c*Real.pi/(4*a*κ)) := by
  unfold coupledEllis
  rw [coupled_det_value D hD _ _ _ hc.le,Complex.ofReal_re]
  let d := ellisData a κ ha hk
  have hmass : (∑' i, c*d.eig i) = c*(Real.pi/(4*a*κ)) := by
    rw [tsum_mul_left,ellisData_mass a κ ha hk]
  have hp : 0 < ∑' i, c*d.eig i := by rw [hmass]; positivity
  have h := spectral_det_bounds (fun i => c*d.eig i)
    (fun i => mul_nonneg hc.le (d.nonneg i)) (d.summable.mul_left c) hp
  rw [hmass] at h
  simpa only [mul_div_assoc] using h

theorem coupledEllis_norm_antitone_scale (a b κ c : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hk : 0 < κ) (hc : 0 ≤ c) :
    ‖coupledEllis b κ c (ha.trans_le hab) hk hc‖ ≤ ‖coupledEllis a κ c ha hk hc‖ := by
  rw [coupledEllis_norm,coupledEllis_norm]
  apply div_le_div_of_nonneg_left (by positivity)
  · positivity
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) hk.le]

theorem coupledEllis_norm_antitone_shift (a κ k c : ℝ)
    (ha : 0 < a) (hk : 0 < κ) (hkk : κ ≤ k) (hc : 0 ≤ c) :
    ‖coupledEllis a k c ha (hk.trans_le hkk) hc‖ ≤ ‖coupledEllis a κ c ha hk hc‖ := by
  rw [coupledEllis_norm,coupledEllis_norm]
  apply div_le_div_of_nonneg_left (by positivity)
  · positivity
  · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hkk)]

theorem coupledEllis_norm_fixed_product (a κ b k c : ℝ)
    (ha : 0 < a) (hk : 0 < κ) (hb : 0 < b) (hk' : 0 < k) (hc : 0 ≤ c)
    (h : a*κ = b*k) :
    ‖coupledEllis a κ c ha hk hc‖ = ‖coupledEllis b k c hb hk' hc‖ := by
  rw [coupledEllis_norm,coupledEllis_norm]
  rw [show 4*a*κ = 4*b*k by nlinarith]

theorem coupledEllis_limit (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a κ c : ℝ) (ha : 0 < a) (hk : 0 < κ) (hc : 0 ≤ c)
    (S : ℕ → TC) (hS : Tendsto (fun n => ‖S n-coupledEllis a κ c ha hk hc‖) atTop (𝓝 0)) :
    Tendsto (fun n => D (S n)) atTop
      (𝓝 (spectralDet (fun i => c*(ellisData a κ ha hk).eig i) : ℂ)) := by
  have ht : Tendsto S atTop (𝓝 (coupledEllis a κ c ha hk hc)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hS
  have he : D (coupledEllis a κ c ha hk hc) =
      (spectralDet (fun i => c*(ellisData a κ ha hk).eig i) : ℂ) :=
    coupled_det_value D hD _ _ c hc
  rw [← he]
  exact hD.continuous.continuousAt.tendsto.comp ht

end
end Manuscript13.EllisCoupledFredholm20261216
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledData
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledClass
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_traceNorm
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_zero
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_one
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_add
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_det_value
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_det_zero
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_det_real
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_det_nonnegative
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupled_det_monotone
#print axioms Manuscript13.EllisCoupledFredholm20261216.ellisData
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledEllis
#print axioms Manuscript13.EllisCoupledFredholm20261216.ellisData_mass
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledEllis_norm
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledEllis_det_bound
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledEllis_norm_antitone_scale
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledEllis_norm_antitone_shift
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledEllis_norm_fixed_product
#print axioms Manuscript13.EllisCoupledFredholm20261216.coupledEllis_limit
