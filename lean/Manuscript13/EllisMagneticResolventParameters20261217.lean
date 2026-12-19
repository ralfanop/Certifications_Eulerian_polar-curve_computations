import Manuscript13.EllisMagneticDomain20261216
import Manuscript13.EllisResolventParameters20261216
/-! Exact resolvent and charge transport for the actual magnetic weak graph. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.EllisMagneticResolventParameters20261217
noncomputable section
set_option maxHeartbeats 1200000
open Manuscript13.EllisComplexResolvent20261127
open Manuscript13.EllisMagneticDomain20261216
open Manuscript13.EllisResolventParameters20261216

theorem magneticResolvent_intertwines (a q k : ℝ) (hk : 0<k) (f : H) :
    magneticResolvent a q k hk (throatGauge a q f)=throatGauge a q (freeResolvent k hk f) := by
  rw [magneticResolvent_apply,throatGauge_inverse]

theorem magneticResolvent_ungauge (a q k : ℝ) (hk : 0<k) (f : H) :
    throatGauge a (-q) (magneticResolvent a q k hk f)=freeResolvent k hk (throatGauge a (-q) f) := by
  rw [magneticResolvent_apply,throatGauge_inverse]

theorem magneticResolvent_commute (a q k l : ℝ) (hk : 0<k) (hl : 0<l) (f : H) :
    magneticResolvent a q k hk (magneticResolvent a q l hl f)=
      magneticResolvent a q l hl (magneticResolvent a q k hk f) := by
  rw [magneticResolvent_apply,magneticResolvent_ungauge,magneticResolvent_apply,magneticResolvent_ungauge,
    resolvent_commutes k l hk hl]

theorem magneticResolvent_identity (a q k l : ℝ) (hk : 0<k) (hl : 0<l) (f : H) :
    magneticResolvent a q k hk f-magneticResolvent a q l hl f=
      ((l^2-k^2:ℝ):ℂ) • magneticResolvent a q k hk (magneticResolvent a q l hl f) := by
  rw [magneticResolvent_apply,magneticResolvent_apply,← map_sub,
    resolvent_identity_apply k l hk hl,map_smul,magneticResolvent_apply,throatGauge_inverse]

theorem magneticResolvent_identity_map (a q k l : ℝ) (hk : 0<k) (hl : 0<l) :
    magneticResolvent a q k hk-magneticResolvent a q l hl=
      ((l^2-k^2:ℝ):ℂ) • (magneticResolvent a q k hk).comp (magneticResolvent a q l hl) := by
  apply ContinuousLinearMap.ext
  intro f
  exact magneticResolvent_identity a q k l hk hl f

theorem magneticResolvent_difference_norm (a q k l : ℝ) (hk : 0<k) (hl : 0<l) :
    ‖magneticResolvent a q k hk-magneticResolvent a q l hl‖≤|l^2-k^2|/(k^2*l^2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖magneticResolvent a q k hk f-magneticResolvent a q l hl f‖≤_
  rw [magneticResolvent_apply,magneticResolvent_apply,← map_sub,(throatGauge a q).norm_map]
  change ‖(freeResolvent k hk-freeResolvent l hl) (throatGauge a (-q) f)‖≤_
  calc
    _ ≤ ‖freeResolvent k hk-freeResolvent l hl‖*‖throatGauge a (-q) f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by rw [(throatGauge a (-q)).norm_map]; exact mul_le_mul_of_nonneg_right (resolvent_difference_norm k l hk hl) (norm_nonneg f)

theorem magneticResolvent_norm_exact (a q k : ℝ) (hk : 0<k) :
    ‖magneticResolvent a q k hk‖=‖freeResolvent k hk‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    rw [magneticResolvent_apply,(throatGauge a q).norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [(throatGauge a (-q)).norm_map])
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    rw [← (throatGauge a q).norm_map (freeResolvent k hk f),← magneticResolvent_intertwines]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [(throatGauge a q).norm_map])

theorem magneticResolvent_injective (a q k : ℝ) (hk : 0<k) :
    Function.Injective (magneticResolvent a q k hk) := by
  intro f g h
  apply (throatGauge a (-q)).injective
  apply resolvent_injective k hk
  rw [← magneticResolvent_ungauge,← magneticResolvent_ungauge,h]

theorem magneticResolvent_kernel (a q k : ℝ) (hk : 0<k) (f : H) :
    magneticResolvent a q k hk f=0 ↔ f=0 := by
  constructor
  · intro h
    exact magneticResolvent_injective a q k hk (h.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _

theorem magneticGraph_singlevalued (a q k : ℝ) (u f g : H)
    (hf : magneticShiftedGraph a q k u f) (hg : magneticShiftedGraph a q k u g) : f=g := by
  apply (throatGauge a (-q)).injective
  exact shiftedGraph_singlevalued k _ _ _ hf hg

theorem magneticGraph_shift (a q k l : ℝ) (u f : H) (h : magneticShiftedGraph a q k u f) :
    magneticShiftedGraph a q l u (f+((l^2-k^2:ℝ):ℂ) • u) := by
  unfold magneticShiftedGraph at *
  rw [map_add,map_smul]
  exact shiftedGraph_change k l _ _ h

theorem magneticGraph_shift_iff (a q k l : ℝ) (u f : H) :
    magneticShiftedGraph a q k u f ↔ magneticShiftedGraph a q l u (f+((l^2-k^2:ℝ):ℂ) • u) := by
  unfold magneticShiftedGraph
  rw [map_add,map_smul]
  exact shiftedGraph_change_iff k l _ _

theorem magneticResolvent_shift_reconstruct (a q k l : ℝ) (hk : 0<k) (hl : 0<l) (f : H) :
    magneticResolvent a q l hl (f+((l^2-k^2:ℝ):ℂ) • magneticResolvent a q k hk f)=
      magneticResolvent a q k hk f :=
  (magneticResolvent_unique a q l hl _ _
    (magneticGraph_shift a q k l _ _ (magneticResolvent_graph a q k hk f))).symm

theorem magneticGraph_norm_control (a q k : ℝ) (hk : 0<k) (u f : H) (h : magneticShiftedGraph a q k u f) :
    ‖u‖≤‖f‖/k^2 := by
  rw [magneticResolvent_unique a q k hk u f h]
  calc
    _ ≤ ‖magneticResolvent a q k hk‖*‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1/k^2)*‖f‖ := mul_le_mul_of_nonneg_right (magneticResolvent_norm_le a q k hk) (norm_nonneg _)
    _ = _ := by ring

theorem throatGauge_commute (a p q : ℝ) (f : H) :
    throatGauge a p (throatGauge a q f)=throatGauge a q (throatGauge a p f) := by
  rw [← throatGauge_composition,← throatGauge_composition,add_comm]

theorem magneticResolvent_charge_transport (a p q k : ℝ) (hk : 0<k) (f : H) :
    magneticResolvent a (p+q) k hk (throatGauge a p f)=throatGauge a p (magneticResolvent a q k hk f) := by
  rw [magneticResolvent_apply,← throatGauge_composition,show -(p+q)+p = -q by ring,
    throatGauge_composition,magneticResolvent_apply]

theorem magneticGraph_charge_transport (a p q k : ℝ) (u f : H) :
    magneticShiftedGraph a (p+q) k (throatGauge a p u) (throatGauge a p f) ↔ magneticShiftedGraph a q k u f := by
  unfold magneticShiftedGraph
  rw [← throatGauge_composition,← throatGauge_composition,show -(p+q)+p= -q by ring]

theorem magneticDomain_charge_transport (a p q : ℝ) (u : H) :
    throatGauge a p u ∈ magneticWeakDomain a (p+q) ↔ u∈magneticWeakDomain a q := by
  unfold magneticWeakDomain
  change Manuscript13.EllisWeakSobolev20261127.weakH2 (throatGauge a (-(p+q)) (throatGauge a p u)) ↔ _
  rw [← throatGauge_composition,show -(p+q)+p= -q by ring]
  rfl

theorem magneticResolvent_charge_norm (a p q k : ℝ) (hk : 0<k) :
    ‖magneticResolvent a p k hk‖=‖magneticResolvent a q k hk‖ := by
  rw [magneticResolvent_norm_exact,magneticResolvent_norm_exact]

theorem magneticResolvent_common_range (a q k l : ℝ) (hk : 0<k) (hl : 0<l) :
    Set.range (magneticResolvent a q k hk)=Set.range (magneticResolvent a q l hl) := by
  rw [magneticResolvent_range,magneticResolvent_range]

theorem magneticResolvent_difference_apply_bound (a q k l : ℝ) (hk : 0<k) (hl : 0<l) (f : H) :
    ‖magneticResolvent a q k hk f-magneticResolvent a q l hl f‖≤(|l^2-k^2|/(k^2*l^2))*‖f‖ := by
  exact (ContinuousLinearMap.le_opNorm (magneticResolvent a q k hk-magneticResolvent a q l hl) f).trans
    (mul_le_mul_of_nonneg_right (magneticResolvent_difference_norm a q k l hk hl) (norm_nonneg f))

theorem magneticResolvent_difference_local (a q k l δ : ℝ) (hδ : 0<δ) (hk : δ≤k) (hl : δ≤l) :
    ‖magneticResolvent a q k (hδ.trans_le hk)-magneticResolvent a q l (hδ.trans_le hl)‖≤
      |l^2-k^2|/δ^4 := by
  apply (magneticResolvent_difference_norm a q k l (hδ.trans_le hk) (hδ.trans_le hl)).trans
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  have h1 : δ^2≤k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0≤k+δ by linarith)]
  have h2 : δ^2≤l^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤l+δ by linarith)]
  nlinarith only [mul_le_mul h1 h2 (sq_nonneg δ) (sq_nonneg k)]

theorem magneticGraph_difference_control (a q k : ℝ) (hk : 0<k) (u v f g : H)
    (hu : magneticShiftedGraph a q k u f) (hv : magneticShiftedGraph a q k v g) :
    ‖u-v‖≤‖f-g‖/k^2 := by
  rw [magneticResolvent_unique a q k hk u f hu,magneticResolvent_unique a q k hk v g hv,← map_sub]
  calc
    _ ≤ ‖magneticResolvent a q k hk‖*‖f-g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1/k^2)*‖f-g‖ := mul_le_mul_of_nonneg_right (magneticResolvent_norm_le a q k hk) (norm_nonneg _)
    _ = _ := by ring

theorem magneticGraph_zero_source (a q k : ℝ) (hk : 0<k) (u : H) :
    magneticShiftedGraph a q k u 0 ↔ u=0 := by
  constructor
  · intro h
    rw [magneticResolvent_unique a q k hk u 0 h,map_zero]
  · rintro rfl
    simpa using magneticResolvent_graph a q k hk 0

theorem magneticGraph_limit (a q k : ℝ) (hk : 0<k) (u f : ℕ → H) (v g : H)
    (hu : Tendsto u atTop (𝓝 v)) (hf : Tendsto f atTop (𝓝 g))
    (hg : ∀ n, magneticShiftedGraph a q k (u n) (f n)) :
    magneticShiftedGraph a q k v g := by
  have he (n : ℕ) : u n = magneticResolvent a q k hk (f n) :=
    magneticResolvent_unique a q k hk (u n) (f n) (hg n)
  have ht : Tendsto (fun n => magneticResolvent a q k hk (f n)) atTop (𝓝 (magneticResolvent a q k hk g)) :=
    (magneticResolvent a q k hk).continuous.continuousAt.tendsto.comp hf
  have hfun : u = fun n => magneticResolvent a q k hk (f n) := funext he
  rw [← hfun] at ht
  have hv : v = magneticResolvent a q k hk g := tendsto_nhds_unique hu ht
  rw [hv]
  exact magneticResolvent_graph a q k hk g
end
end Manuscript13.EllisMagneticResolventParameters20261217
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_intertwines
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_ungauge
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_commute
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_identity
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_identity_map
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_difference_norm
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_norm_exact
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_injective
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_kernel
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticGraph_singlevalued
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticGraph_shift
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticGraph_shift_iff
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_shift_reconstruct
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticGraph_norm_control
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.throatGauge_commute
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_charge_transport
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticGraph_charge_transport
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticDomain_charge_transport
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_charge_norm
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_common_range
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_difference_apply_bound
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticResolvent_difference_local
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticGraph_difference_control
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticGraph_zero_source
#print axioms Manuscript13.EllisMagneticResolventParameters20261217.magneticGraph_limit
