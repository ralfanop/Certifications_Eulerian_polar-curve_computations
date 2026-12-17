import Manuscript13.MagneticPathGauge20261129
import Manuscript13.EllisWeakSobolev20261127

/-! Concrete arctangent gauge associated with the square-root Ellis
potential, and transport of the actual closed shifted weak-H2 graph.
The transported domain is defined on L², not a pointwise surrogate. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.EllisMagneticDomain20261216
noncomputable section
open Manuscript13.MagneticPathGauge20261129
open Manuscript13.EllisComplexResolvent20261127 (H weight freeResolvent freeResolvent_graph freeResolvent_graph_unique freeResolvent_norm_le shiftedGraph)
open Manuscript13.EllisWeakSobolev20261127 (weakH2 graph_iff_weakH2)

def throatAngle (a x : ℝ) : ℝ := Real.arctan (x/a)

theorem throatAngle_continuous (a : ℝ) : Continuous (throatAngle a) := by
  unfold throatAngle
  fun_prop

theorem throatAngle_derivative (a x : ℝ) (ha : 0 < a) :
    HasDerivAt (throatAngle a) (a/(x^2+a^2)) x := by
  have h := (Real.hasDerivAt_arctan (x/a)).comp x ((hasDerivAt_id x).div_const a)
  convert h using 1 <;> first | (funext t; rfl) | (field_simp [ha.ne',show x^2+a^2 ≠ 0 by positivity]; ring)

theorem throatAngle_derivative_weight (a x : ℝ) (ha : 0 < a) :
    ((deriv (throatAngle a) x : ℝ) : ℂ) = weight a x := by
  rw [(throatAngle_derivative a x ha).deriv]
  unfold weight Manuscript13.EllisFourier20261124.potential
  rw [← div_pow, Real.sqrt_sq_eq_abs,abs_of_pos (div_pos ha (by positivity))]

theorem throatAngle_odd (a x : ℝ) : throatAngle a (-x) = -throatAngle a x := by
  simp [throatAngle,neg_div,Real.arctan_neg]

theorem throatAngle_scale (a x c : ℝ) (hc : c ≠ 0) :
    throatAngle (c*a) (c*x) = throatAngle a x := by
  unfold throatAngle
  rw [mul_div_mul_left _ _ hc]

theorem throatAngle_strictMono (a : ℝ) (ha : 0 < a) :
    StrictMono (throatAngle a) := by
  intro x y hxy
  exact Real.arctan_strictMono ((div_lt_div_iff_of_pos_right ha).2 hxy)

def throatGauge (a q : ℝ) : H ≃ₗᵢ[ℂ] H :=
  gaugeUnitary (throatAngle a) (throatAngle_continuous a) q

theorem throatGauge_ae (a q : ℝ) (f : H) :
    (fun x => throatGauge a q f x) =ᵐ[volume]
      (fun x => phase (throatAngle a) q x*f x) :=
  gauge_ae (throatAngle a) (throatAngle_continuous a) q f

theorem throatGauge_inverse (a q : ℝ) (f : H) :
    throatGauge a (-q) (throatGauge a q f) = f :=
  gauge_inverse (throatAngle a) (throatAngle_continuous a) q f

theorem throatGauge_zero (a : ℝ) (f : H) : throatGauge a 0 f = f :=
  gauge_zero (throatAngle a) (throatAngle_continuous a) f

theorem throatGauge_composition (a p q : ℝ) (f : H) :
    throatGauge a (p+q) f = throatGauge a p (throatGauge a q f) :=
  gauge_add (throatAngle a) (throatAngle_continuous a) p q f

def magneticResolvent (a q k : ℝ) (hk : 0 < k) : H →L[ℂ] H :=
  (throatGauge a q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((freeResolvent k hk).comp (throatGauge a (-q)).toContinuousLinearEquiv.toContinuousLinearMap)

def magneticShiftedGraph (a q k : ℝ) (u f : H) : Prop :=
  shiftedGraph k (throatGauge a (-q) u) (throatGauge a (-q) f)

theorem magneticGraph_covariance (a q k : ℝ) (u f : H) :
    magneticShiftedGraph a q k (throatGauge a q u) (throatGauge a q f) ↔ shiftedGraph k u f := by
  unfold magneticShiftedGraph
  rw [throatGauge_inverse,throatGauge_inverse]

theorem magneticResolvent_apply (a q k : ℝ) (hk : 0 < k) (f : H) :
    magneticResolvent a q k hk f = throatGauge a q (freeResolvent k hk (throatGauge a (-q) f)) := rfl

theorem magneticResolvent_graph (a q k : ℝ) (hk : 0 < k) (f : H) :
    magneticShiftedGraph a q k (magneticResolvent a q k hk f) f := by
  unfold magneticShiftedGraph
  rw [magneticResolvent_apply,throatGauge_inverse]
  exact freeResolvent_graph k hk _

theorem magneticResolvent_unique (a q k : ℝ) (hk : 0 < k) (u f : H)
    (h : magneticShiftedGraph a q k u f) :
    u = magneticResolvent a q k hk f := by
  have he := freeResolvent_graph_unique k hk _ _ h
  apply (throatGauge a (-q)).injective
  rw [magneticResolvent_apply,throatGauge_inverse]
  exact he

theorem magneticGraph_closed (a q k : ℝ) (hk : 0 < k) :
    IsClosed {p : H × H | magneticShiftedGraph a q k p.1 p.2} := by
  have he : {p : H × H | magneticShiftedGraph a q k p.1 p.2} =
      {p | p.1 = magneticResolvent a q k hk p.2} := by
    ext p
    constructor
    · exact magneticResolvent_unique a q k hk p.1 p.2
    · intro h
      change p.1 = magneticResolvent a q k hk p.2 at h
      change magneticShiftedGraph a q k p.1 p.2
      rw [h]
      exact magneticResolvent_graph a q k hk _
  rw [he]
  exact isClosed_eq continuous_fst ((magneticResolvent a q k hk).continuous.comp continuous_snd)

theorem magneticResolvent_norm_le (a q k : ℝ) (hk : 0 < k) :
    ‖magneticResolvent a q k hk‖ ≤ 1/k^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [magneticResolvent_apply,(throatGauge a q).norm_map]
  calc
    _ ≤ ‖freeResolvent k hk‖*‖throatGauge a (-q) f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by rw [(throatGauge a (-q)).norm_map]; exact mul_le_mul_of_nonneg_right (freeResolvent_norm_le k hk) (norm_nonneg _)

theorem magneticResolvent_zero_charge (a k : ℝ) (hk : 0 < k) :
    magneticResolvent a 0 k hk = freeResolvent k hk := by
  apply ContinuousLinearMap.ext
  intro f
  rw [magneticResolvent_apply,neg_zero,throatGauge_zero,throatGauge_zero]

def magneticWeakDomain (a q : ℝ) : Set H :=
  {u | weakH2 (throatGauge a (-q) u)}

theorem magneticGraph_domain (a q k : ℝ) (u : H) :
    (∃ f, magneticShiftedGraph a q k u f) ↔ u ∈ magneticWeakDomain a q := by
  constructor
  · rintro ⟨f,h⟩
    exact (graph_iff_weakH2 k _).mp ⟨_,h⟩
  · intro h
    obtain ⟨f,hf⟩ := (graph_iff_weakH2 k _).mpr h
    refine ⟨throatGauge a q f,?_⟩
    unfold magneticShiftedGraph
    rw [throatGauge_inverse]
    exact hf

theorem magneticResolvent_range (a q k : ℝ) (hk : 0 < k) :
    Set.range (magneticResolvent a q k hk) = magneticWeakDomain a q := by
  ext u
  constructor
  · rintro ⟨f,rfl⟩
    exact (magneticGraph_domain a q k _).mp ⟨f,magneticResolvent_graph a q k hk f⟩
  · intro h
    obtain ⟨f,hf⟩ := (magneticGraph_domain a q k u).mpr h
    exact ⟨f,(magneticResolvent_unique a q k hk u f hf).symm⟩

theorem magneticWeakDomain_covariance (a q : ℝ) (u : H) :
    throatGauge a q u ∈ magneticWeakDomain a q ↔ weakH2 u := by
  change weakH2 (throatGauge a (-q) (throatGauge a q u)) ↔ _
  rw [throatGauge_inverse]

end
end Manuscript13.EllisMagneticDomain20261216
#print axioms Manuscript13.EllisMagneticDomain20261216.throatAngle
#print axioms Manuscript13.EllisMagneticDomain20261216.throatAngle_continuous
#print axioms Manuscript13.EllisMagneticDomain20261216.throatAngle_derivative
#print axioms Manuscript13.EllisMagneticDomain20261216.throatAngle_derivative_weight
#print axioms Manuscript13.EllisMagneticDomain20261216.throatAngle_odd
#print axioms Manuscript13.EllisMagneticDomain20261216.throatAngle_scale
#print axioms Manuscript13.EllisMagneticDomain20261216.throatAngle_strictMono
#print axioms Manuscript13.EllisMagneticDomain20261216.throatGauge
#print axioms Manuscript13.EllisMagneticDomain20261216.throatGauge_ae
#print axioms Manuscript13.EllisMagneticDomain20261216.throatGauge_inverse
#print axioms Manuscript13.EllisMagneticDomain20261216.throatGauge_zero
#print axioms Manuscript13.EllisMagneticDomain20261216.throatGauge_composition
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticResolvent
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticShiftedGraph
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticGraph_covariance
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticResolvent_apply
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticResolvent_graph
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticResolvent_unique
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticGraph_closed
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticResolvent_norm_le
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticResolvent_zero_charge
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticWeakDomain
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticGraph_domain
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticResolvent_range
#print axioms Manuscript13.EllisMagneticDomain20261216.magneticWeakDomain_covariance
