import Manuscript13.EllisGaugeKernel20261216
import Manuscript13.EllisMagneticDomain20261216
import Manuscript13.EllisFredholmApplication20261204
/-! Transport of the actual Ellis spectral data under the throat gauge.
Completeness is inherited from the Hilbert basis representation. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Manuscript13.EllisGaugeSpectral20261217
noncomputable section
open Manuscript13.EllisComplexGram20261128 (HC)
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisTraceNorm20261129 (Op spectralSection)
open Manuscript13.EllisCFCTrace20261129
open Manuscript13.EllisFredholmApplication20261204
open Manuscript13.EllisComplexResolvent20261127 (birmanSchwinger)
open Manuscript13.EllisMagneticDomain20261216
open Manuscript13.EllisGaugeKernel20261216
open Manuscript13.MagneticPathGauge20261129 (gaugeUnitary)

def gaugeConjugate (a q : ℝ) (T : Op) : Op :=
  (throatGauge a q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (throatGauge a (-q)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem gaugeConjugate_apply (a q : ℝ) (T : Op) (f : HC) :
    gaugeConjugate a q T f=throatGauge a q (T (throatGauge a (-q) f)) := rfl

theorem gaugeConjugate_intertwines (a q : ℝ) (T : Op) (f : HC) :
    gaugeConjugate a q T (throatGauge a q f)=throatGauge a q (T f) := by
  rw [gaugeConjugate_apply,throatGauge_inverse]

theorem gaugeConjugate_zero_charge (a : ℝ) (T : Op) : gaugeConjugate a 0 T=T := by
  apply ContinuousLinearMap.ext
  intro f
  rw [gaugeConjugate_apply,neg_zero,throatGauge_zero,throatGauge_zero]

theorem gaugeConjugate_add (a q : ℝ) (T S : Op) :
    gaugeConjugate a q (T+S)=gaugeConjugate a q T+gaugeConjugate a q S := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [gaugeConjugate_apply,ContinuousLinearMap.add_apply,map_add]

theorem gaugeConjugate_sub (a q : ℝ) (T S : Op) :
    gaugeConjugate a q (T-S)=gaugeConjugate a q T-gaugeConjugate a q S := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [gaugeConjugate_apply,ContinuousLinearMap.sub_apply,map_sub]

theorem gaugeConjugate_smul (a q : ℝ) (c : ℂ) (T : Op) :
    gaugeConjugate a q (c • T)=c • gaugeConjugate a q T := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [gaugeConjugate_apply,ContinuousLinearMap.smul_apply,map_smul]

theorem gaugeConjugate_comp (a q : ℝ) (T S : Op) :
    gaugeConjugate a q (T.comp S)=(gaugeConjugate a q T).comp (gaugeConjugate a q S) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [gaugeConjugate_apply,ContinuousLinearMap.comp_apply,throatGauge_inverse]

theorem gaugeConjugate_inverse (a q : ℝ) (T : Op) :
    gaugeConjugate a (-q) (gaugeConjugate a q T)=T := by
  apply ContinuousLinearMap.ext
  intro f
  rw [gaugeConjugate_apply,gaugeConjugate_apply,neg_neg,throatGauge_inverse,throatGauge_inverse]

theorem gaugeConjugate_norm (a q : ℝ) (T : Op) : ‖gaugeConjugate a q T‖=‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    rw [gaugeConjugate_apply,(throatGauge a q).norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [(throatGauge a (-q)).norm_map])
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    rw [← (throatGauge a q).norm_map (T f),← gaugeConjugate_intertwines]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [(throatGauge a q).norm_map])

theorem gaugeConjugate_dist (a q : ℝ) (T S : Op) :
    ‖gaugeConjugate a q T-gaugeConjugate a q S‖=‖T-S‖ := by
  rw [← gaugeConjugate_sub,gaugeConjugate_norm]

def gaugeBasis (a q : ℝ) (e : HilbertBasis ℕ ℂ HC) : HilbertBasis ℕ ℂ HC :=
  HilbertBasis.ofRepr ((throatGauge a q).symm.trans e.repr)

theorem gaugeBasis_apply (a q : ℝ) (e : HilbertBasis ℕ ℂ HC) (i : ℕ) :
    gaugeBasis a q e i=throatGauge a q (e i) := by
  rw [← (gaugeBasis a q e).repr_symm_single,← e.repr_symm_single]
  rfl

theorem gaugeBasis_coordinate (a q : ℝ) (e : HilbertBasis ℕ ℂ HC) (f : HC) (i : ℕ) :
    (gaugeBasis a q e).repr (throatGauge a q f) i=e.repr f i := by
  change e.repr ((throatGauge a q).symm (throatGauge a q f)) i=_
  rw [LinearIsometryEquiv.symm_apply_apply]

def gaugeData (a q : ℝ) (T : Op) (d : PositiveSpectralData T) :
    PositiveSpectralData (gaugeConjugate a q T) where
  basis := gaugeBasis a q d.basis
  eig := d.eig
  eigen := by
    intro i
    rw [gaugeBasis_apply,gaugeConjugate_intertwines,d.eigen,map_smul]
  nonneg := d.nonneg
  summable := d.summable

def gaugeTraceClass (a q : ℝ) (T : TC) (d : PositiveSpectralData T.1) : TC :=
  ⟨gaugeConjugate a q T.1,diagonal_isTraceClass _ (gaugeData a q T.1 d)⟩

theorem gaugeTraceClass_norm (a q : ℝ) (T : TC) (d : PositiveSpectralData T.1) :
    ‖gaugeTraceClass a q T d‖=‖T‖ := by
  change ProbabilisticTheory.traceNorm (gaugeConjugate a q T.1) (diagonal_isTraceClass _ (gaugeData a q T.1 d))=ProbabilisticTheory.traceNorm T.1 T.2
  rw [cfc_traceNorm_diagonal _ (gaugeData a q T.1 d),cfc_traceNorm_diagonal _ d]
  rfl

theorem gaugeTraceClass_det (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a q : ℝ) (T : TC) (d : PositiveSpectralData T.1) :
    D (gaugeTraceClass a q T d)=D T := by
  rw [hD.spectral (gaugeTraceClass a q T d) (gaugeData a q T.1 d),hD.spectral T d]
  change (positiveFredholmDet (gaugeConjugate a q T.1) ⟨gaugeData a q T.1 d⟩:ℂ) = (positiveFredholmDet T.1 ⟨d⟩:ℂ)
  rw [positiveFredholmDet_eq _ _ (gaugeData a q T.1 d),positiveFredholmDet_eq _ _ d]
  rfl

theorem gaugeSpectralSection (a q : ℝ) (T : Op) (d : PositiveSpectralData T) (n : ℕ) :
    spectralSection (gaugeConjugate a q T) (gaugeData a q T d) n=
      gaugeConjugate a q (spectralSection T d n) := by
  unfold spectralSection
  apply ContinuousLinearMap.ext
  intro f
  -- Expand the finite spectral sums and transport each rank-one term.
  simp only [ContinuousLinearMap.sum_apply,gaugeConjugate_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (d.eig i:ℂ) • (inner ℂ (gaugeBasis a q d.basis i) f • gaugeBasis a q d.basis i) =
    throatGauge a q ((d.eig i:ℂ) • (inner ℂ (d.basis i) (throatGauge a (-q) f) • d.basis i))
  rw [gaugeBasis_apply,map_smul,map_smul]
  have h := (throatGauge a q).inner_map_map (d.basis i) (throatGauge a (-q) f)
  have h' : throatGauge a q (throatGauge a (-q) f)=f := by
    simpa only [neg_neg] using throatGauge_inverse a (-q) f
  rw [h'] at h
  rw [h]

theorem gauge_positive_det (a q : ℝ) (T : Op) (d : PositiveSpectralData T) :
    positiveFredholmDet (gaugeConjugate a q T) ⟨gaugeData a q T d⟩=
      positiveFredholmDet T ⟨d⟩ := by
  rw [positiveFredholmDet_eq _ _ (gaugeData a q T d),positiveFredholmDet_eq _ _ d]
  rfl

def gaugedEllisClass (a q k : ℝ) (ha : 0<a) (hk : 0<k) : TC :=
  gaugeTraceClass a q (ellisTraceClass a k ha hk)
    (Classical.choice (weighted_spectral_data a k ha hk))

theorem gaugedEllis_norm (a q k : ℝ) (ha : 0<a) (hk : 0<k) :
    ‖gaugedEllisClass a q k ha hk‖=Real.pi/(4*a*k) := by
  rw [gaugedEllisClass,gaugeTraceClass_norm,ellisTraceClass_norm]

theorem gaugedEllis_det (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a q k : ℝ) (ha : 0<a) (hk : 0<k) :
    D (gaugedEllisClass a q k ha hk)=D (ellisTraceClass a k ha hk) :=
  gaugeTraceClass_det D hD a q _ _

theorem gaugedEllis_det_bounds (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a q k : ℝ) (ha : 0<a) (hk : 0<k) :
    (D (gaugedEllisClass a q k ha hk)).im=0 ∧
      1<(D (gaugedEllisClass a q k ha hk)).re ∧
      (D (gaugedEllisClass a q k ha hk)).re≤Real.exp (Real.pi/(4*a*k)) := by
  rw [gaugedEllis_det D hD a q k ha hk]
  exact ellisFredholm_bound D hD a k ha hk

theorem gaugedEllis_operator (a q k : ℝ) (ha : 0<a) (hk : 0<k) :
    (gaugedEllisClass a q k ha hk).1=
      gaugedBirman (throatAngle a) (throatAngle_continuous a) q a k ha hk := by
  apply ContinuousLinearMap.ext
  intro f
  rfl
end
end Manuscript13.EllisGaugeSpectral20261217
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_apply
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_intertwines
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_zero_charge
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_add
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_sub
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_smul
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_comp
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_inverse
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_norm
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeConjugate_dist
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeBasis
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeBasis_apply
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeBasis_coordinate
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeData
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeTraceClass
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeTraceClass_norm
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeTraceClass_det
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugeSpectralSection
#print axioms Manuscript13.EllisGaugeSpectral20261217.gauge_positive_det
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugedEllisClass
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugedEllis_norm
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugedEllis_det
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugedEllis_det_bounds
#print axioms Manuscript13.EllisGaugeSpectral20261217.gaugedEllis_operator
