import Manuscript13.EllisCoupledFredholm20261216
/-! Exact trace-norm distance on the concrete positive coupling ray and
stability of its Fredholm value. -/
open Filter MeasureTheory
open scoped Topology NNReal
namespace Manuscript13.EllisCouplingMetric20261217
noncomputable section
open Manuscript13.EllisFredholmApplication20261204
open Manuscript13.EllisCoupledFredholm20261216
open Manuscript13.EllisComplexSpectral20261128

theorem coupling_diff (T : TC) (d : PositiveSpectralData T.1) (c e : ℝ)
    (hc : 0≤c) (he : c≤e) :
    coupledClass T d e (hc.trans he)-coupledClass T d c hc =
      coupledClass T d (e-c) (sub_nonneg.mpr he) := by
  apply Subtype.ext
  rw [ProbabilisticTheory.TraceClass.sub_operator]
  change (e:ℂ) • T.1 - (c:ℂ) • T.1 = ((e-c:ℝ):ℂ) • T.1
  rw [Complex.ofReal_sub,sub_smul]

theorem coupling_distance_ordered (T : TC) (d : PositiveSpectralData T.1) (c e : ℝ)
    (hc : 0≤c) (he : c≤e) :
    ‖coupledClass T d e (hc.trans he)-coupledClass T d c hc‖ = (e-c)*‖T‖ := by
  rw [coupling_diff T d c e hc he,coupled_traceNorm]

theorem coupling_distance (T : TC) (d : PositiveSpectralData T.1) (c e : ℝ)
    (hc : 0≤c) (he : 0≤e) :
    ‖coupledClass T d e he-coupledClass T d c hc‖ = |e-c| *‖T‖ := by
  rcases le_total c e with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact coupling_distance_ordered T d c e hc h
  · rw [norm_sub_rev,abs_of_nonpos (sub_nonpos.mpr h)]
    rw [coupling_distance_ordered T d e c he h,show -(e-c)=c-e by ring]

theorem coupling_dist (T : TC) (d : PositiveSpectralData T.1) (c e : ℝ)
    (hc : 0≤c) (he : 0≤e) :
    dist (coupledClass T d e he) (coupledClass T d c hc)=|e-c| *‖T‖ := by
  rw [dist_eq_norm,coupling_distance]

def couplingRay (T : TC) (d : PositiveSpectralData T.1) (c : ℝ≥0) : TC :=
  coupledClass T d c c.property

theorem couplingRay_dist (T : TC) (d : PositiveSpectralData T.1) (c e : ℝ≥0) :
    dist (couplingRay T d e) (couplingRay T d c)=|(e:ℝ)-(c:ℝ)| *‖T‖ :=
  coupling_dist T d c e c.property e.property

theorem couplingRay_injective (T : TC) (d : PositiveSpectralData T.1) (hT : 0<‖T‖) :
    Function.Injective (couplingRay T d) := by
  intro c e h
  have he := couplingRay_dist T d c e
  rw [h,dist_self] at he
  have hz : |(e:ℝ)-(c:ℝ)|=0 := (mul_eq_zero.mp he.symm).resolve_right hT.ne'
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm

theorem couplingRay_continuous (T : TC) (d : PositiveSpectralData T.1) :
    Continuous (couplingRay T d) := by
  apply Metric.continuous_iff.mpr
  intro c ε hε
  refine ⟨ε/(‖T‖+1),by positivity,?_⟩
  intro e he
  rw [couplingRay_dist]
  have hdist : dist e c = |(e:ℝ)-(c:ℝ)| := by rfl
  rw [hdist] at he
  have h := (lt_div_iff₀ (show 0<‖T‖+1 by positivity)).1 he
  nlinarith [abs_nonneg ((e:ℝ)-(c:ℝ))]

theorem couplingRay_det_continuous (D : TC → ℂ) (hD : ClassicalFredholm D)
    (T : TC) (d : PositiveSpectralData T.1) :
    Continuous (fun c : ℝ≥0 => D (couplingRay T d c)) :=
  hD.continuous.comp (couplingRay_continuous T d)

def ellisRay (a k : ℝ) (ha : 0<a) (hk : 0<k) (c : ℝ≥0) : TC :=
  coupledEllis a k c ha hk c.property

theorem ellisRay_dist (a k : ℝ) (ha : 0<a) (hk : 0<k) (c e : ℝ≥0) :
    dist (ellisRay a k ha hk e) (ellisRay a k ha hk c)=
      |(e:ℝ)-(c:ℝ)| *(Real.pi/(4*a*k)) := by
  change dist (couplingRay (ellisTraceClass a k ha hk) (ellisData a k ha hk) e)
    (couplingRay (ellisTraceClass a k ha hk) (ellisData a k ha hk) c)=_
  rw [couplingRay_dist,ellisTraceClass_norm]

theorem ellisRay_injective (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Function.Injective (ellisRay a k ha hk) := by
  apply couplingRay_injective
  rw [ellisTraceClass_norm]
  positivity

theorem ellisRay_continuous (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Continuous (ellisRay a k ha hk) :=
  couplingRay_continuous _ _

theorem ellisRay_det_continuous (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Continuous (fun c : ℝ≥0 => D (ellisRay a k ha hk c)) :=
  hD.continuous.comp (ellisRay_continuous a k ha hk)

theorem ellisRay_zero (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    ellisRay a k ha hk 0=0 := coupled_zero (ellisTraceClass a k ha hk) (ellisData a k ha hk)

theorem ellisRay_one (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    ellisRay a k ha hk 1=ellisTraceClass a k ha hk := coupled_one (ellisTraceClass a k ha hk) (ellisData a k ha hk)

theorem ellisRay_add (a k : ℝ) (ha : 0<a) (hk : 0<k) (c e : ℝ≥0) :
    ellisRay a k ha hk (c+e)=ellisRay a k ha hk c+ellisRay a k ha hk e :=
  coupled_add (ellisTraceClass a k ha hk) (ellisData a k ha hk) c e c.property e.property

theorem ellisRay_norm (a k : ℝ) (ha : 0<a) (hk : 0<k) (c : ℝ≥0) :
    ‖ellisRay a k ha hk c‖=(c:ℝ)*Real.pi/(4*a*k) :=
  coupledEllis_norm a k c ha hk c.property

theorem ellisRay_norm_strict (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    StrictMono (fun c : ℝ≥0 => ‖ellisRay a k ha hk c‖) := by
  intro c e h
  change ‖ellisRay a k ha hk c‖ < ‖ellisRay a k ha hk e‖
  rw [ellisRay_norm,ellisRay_norm]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) Real.pi_pos

theorem ellisRay_det_at_zero (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    D (ellisRay a k ha hk 0)=1 := coupled_det_zero D hD (ellisTraceClass a k ha hk) (ellisData a k ha hk)

theorem ellisRay_det_at_one (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    D (ellisRay a k ha hk 1)=(positiveFredholmDet _ (weighted_spectral_data a k ha hk):ℂ) := by
  rw [ellisRay_one,ellisFredholm_value D hD a k ha hk]

theorem ellisRay_det_real (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k : ℝ) (ha : 0<a) (hk : 0<k) (c : ℝ≥0) :
    (D (ellisRay a k ha hk c)).im=0 := coupled_det_real D hD (ellisTraceClass a k ha hk) (ellisData a k ha hk) c c.property

theorem ellisRay_det_mono (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Monotone (fun c : ℝ≥0 => (D (ellisRay a k ha hk c)).re) := by
  intro c e h
  exact coupled_det_monotone D hD (ellisTraceClass a k ha hk) (ellisData a k ha hk) c e c.property (by exact_mod_cast h)

theorem ellisRay_det_limit_zero (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    Tendsto (fun c : ℝ≥0 => D (ellisRay a k ha hk c)) (𝓝 0) (𝓝 1) := by
  have h := (ellisRay_det_continuous D hD a k ha hk).continuousAt (x := 0)
  change Tendsto (fun c : ℝ≥0 => D (ellisRay a k ha hk c)) (𝓝 0) (𝓝 (D (ellisRay a k ha hk 0))) at h
  rwa [ellisRay_det_at_zero D hD a k ha hk] at h

theorem ellisRay_dist_from_zero (a k : ℝ) (ha : 0<a) (hk : 0<k) (c : ℝ≥0) :
    dist (ellisRay a k ha hk c) 0=(c:ℝ)*Real.pi/(4*a*k) := by
  rw [dist_zero_right,ellisRay_norm]
end
end Manuscript13.EllisCouplingMetric20261217
#print axioms Manuscript13.EllisCouplingMetric20261217.coupling_diff
#print axioms Manuscript13.EllisCouplingMetric20261217.coupling_distance_ordered
#print axioms Manuscript13.EllisCouplingMetric20261217.coupling_distance
#print axioms Manuscript13.EllisCouplingMetric20261217.coupling_dist
#print axioms Manuscript13.EllisCouplingMetric20261217.couplingRay
#print axioms Manuscript13.EllisCouplingMetric20261217.couplingRay_dist
#print axioms Manuscript13.EllisCouplingMetric20261217.couplingRay_injective
#print axioms Manuscript13.EllisCouplingMetric20261217.couplingRay_continuous
#print axioms Manuscript13.EllisCouplingMetric20261217.couplingRay_det_continuous
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_dist
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_injective
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_continuous
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_det_continuous
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_zero
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_one
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_add
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_norm
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_norm_strict
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_det_at_zero
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_det_at_one
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_det_real
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_det_mono
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_det_limit_zero
#print axioms Manuscript13.EllisCouplingMetric20261217.ellisRay_dist_from_zero
