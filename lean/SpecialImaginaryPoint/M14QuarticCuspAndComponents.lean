import SpecialImaginaryPoint.M14QuarticTopology

/-! M14, author source 96c140365c6327d117dbb516153ffec77500dd1f042fc6959233345da7819ecd.
Equations quartic-local and quartic-morse-components. Explicit analytic-unit
polynomials and topological puncture of the already constructed real
compactification model. No reproof of the classical classification of E6. -/
noncomputable section
namespace Manuscript14.QuarticCuspAndComponents
open Manuscript14.QuarticTopology Set Topology Filter
open scoped OnePoint

def localPoly (u v : ℝ) : ℝ := u^4-u^2*v^2/2+v^4/32+v^3

def unitA (u w : ℝ) : ℝ :=
  1 + u^4/41472-u^2*w/1728-u^2/108+w^2/192+w/12

def unitB (u w : ℝ) : ℝ := 1+u^2/48-w/32

theorem exact_cusp_factorization (u w : ℝ) :
    localPoly u (u^2/6-w)=u^4*unitA u w-w^3*unitB u w := by
  unfold localPoly unitA unitB
  ring

theorem units_at_origin : unitA 0 0=1 ∧ unitB 0 0=1 := by
  norm_num [unitA,unitB]

theorem unitA_smooth (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ => unitA p.1 p.2) := by
  unfold unitA
  fun_prop

theorem unitB_smooth (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ => unitB p.1 p.2) := by
  unfold unitB
  fun_prop

theorem units_positive_near_origin :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), 0 < unitA p.1 p.2 ∧ 0 < unitB p.1 p.2 := by
  have hA : Continuous (fun p : ℝ × ℝ => unitA p.1 p.2) :=
    (unitA_smooth 1).continuous
  have hB : Continuous (fun p : ℝ × ℝ => unitB p.1 p.2) :=
    (unitB_smooth 1).continuous
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), 0 < unitA p.1 p.2 :=
    hA.continuousAt (Ioi_mem_nhds (by change 0 < unitA 0 0; rw [units_at_origin.1]; norm_num))
  have hb : ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), 0 < unitB p.1 p.2 :=
    hB.continuousAt (Ioi_mem_nhds (by change 0 < unitB 0 0; rw [units_at_origin.2]; norm_num))
  exact ha.and hb

def normalU (u w : ℝ) : ℝ := u*Real.sqrt (Real.sqrt (unitA u w))
def normalW (u w : ℝ) : ℝ := w*(unitB u w)^(1/3:ℝ)

theorem normalU_fourth (u w : ℝ) (ha : 0 ≤ unitA u w) :
    normalU u w ^ 4=u^4*unitA u w := by
  unfold normalU
  rw [mul_pow,show (Real.sqrt (Real.sqrt (unitA u w)))^4 =
    ((Real.sqrt (Real.sqrt (unitA u w)))^2)^2 by ring,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt ha]

theorem normalW_cube (u w : ℝ) (hb : 0 ≤ unitB u w) :
    normalW u w ^ 3=w^3*unitB u w := by
  unfold normalW
  rw [mul_pow]
  have he : ((unitB u w)^(1/3:ℝ))^3 = unitB u w := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hb]
    norm_num
  rw [he]

theorem actual_normal_form (u w : ℝ) (ha : 0 ≤ unitA u w) (hb : 0 ≤ unitB u w) :
    localPoly u (u^2/6-w)=normalU u w ^ 4-normalW u w ^ 3 := by
  rw [exact_cusp_factorization,normalU_fourth u w ha,normalW_cube u w hb]

theorem actual_zero_locus_near_origin :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ),
      (localPoly p.1 (p.1^2/6-p.2)=0 ↔ normalU p.1 p.2 ^ 4=normalW p.1 p.2 ^ 3) := by
  filter_upwards [units_positive_near_origin] with p hp
  rw [actual_normal_form p.1 p.2 hp.1.le hp.2.le,sub_eq_zero]

theorem local_branch_sign (u w : ℝ) (ha : 0 < unitA u w) (hb : 0 < unitB u w)
    (he : localPoly u (u^2/6-w)=0) : 0 ≤ w := by
  have h := exact_cusp_factorization u w
  rw [he] at h
  by_contra! hn
  have hneg : w^3 < 0 := by nlinarith [mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero hn.ne)]
  have hp : 0 ≤ u^4*unitA u w := mul_nonneg (by positivity) ha.le
  have hq := mul_neg_of_neg_of_pos hneg hb
  linarith

theorem local_branch_zero (u w : ℝ) (ha : 0 < unitA u w) (hb : 0 < unitB u w)
    (he : localPoly u (u^2/6-w)=0) : u=0 ↔ w=0 := by
  have h := exact_cusp_factorization u w
  rw [he] at h
  constructor
  · intro hu
    rw [hu,zero_pow (by norm_num : (4:ℕ)≠0),zero_mul,zero_sub] at h
    have hh : w^3*unitB 0 w=0 := by linarith
    exact (pow_eq_zero_iff (by norm_num : (3:ℕ)≠0)).1
      ((mul_eq_zero.mp hh).resolve_right (by simpa [hu] using hb.ne'))
  · intro hw
    rw [hw,zero_pow (by norm_num : (3:ℕ)≠0),zero_mul,sub_zero] at h
    exact (pow_eq_zero_iff (by norm_num : (4:ℕ)≠0)).1
      ((mul_eq_zero.mp h.symm).resolve_right (by simpa [hw] using ha.ne'))

abbrev DeletedCompactLine := {p : OnePoint ℝ // p ≠ ∞ ∧ p ≠ (↑(0:ℝ) : OnePoint ℝ)}
abbrev NegRay := {x : ℝ // x < 0}
abbrev PosRay := {x : ℝ // 0 < x}

def punctureMap (x : PuncturedLine) : DeletedCompactLine :=
  ⟨(↑x.val : OnePoint ℝ),OnePoint.coe_ne_infty _,fun h => x.property (OnePoint.coe_injective h)⟩

theorem punctureMap_bijective : Function.Bijective punctureMap := by
  constructor
  · intro x y h
    exact Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h))
  · intro p
    obtain ⟨x,hx⟩ : ∃ x : ℝ, (↑x : OnePoint ℝ)=p.val := by
      by_contra! hn
      exact p.property.1 (OnePoint.notMem_range_coe_iff.mp (by rintro ⟨x,h⟩; exact hn x h))
    have hn : x≠0 := by
      intro hz
      exact p.property.2 (by rw [← hx,hz])
    exact ⟨⟨x,hn⟩,Subtype.ext hx⟩

theorem punctured_line_open : IsOpen {x : ℝ | x≠0} := by
  change IsOpen ({0} : Set ℝ)ᶜ
  exact isClosed_singleton.isOpen_compl

def deletedCompactChart : PuncturedLine ≃ₜ DeletedCompactLine := by
  let e := Equiv.ofBijective punctureMap punctureMap_bijective
  apply e.toHomeomorphOfContinuousOpen
  · exact (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
  · exact (OnePoint.isOpenEmbedding_coe.isOpenMap.comp
      punctured_line_open.isOpenMap_subtype_val).subtype_mk _

def rayMap : NegRay ⊕ PosRay → PuncturedLine :=
  Sum.elim (fun x => ⟨x.val,ne_of_lt x.property⟩)
    (fun x => ⟨x.val,ne_of_gt x.property⟩)

theorem rayMap_bijective : Function.Bijective rayMap := by
  constructor
  · intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : PuncturedLine => p.val) h))
      | inr y =>
        have he : x.val=y.val := congrArg Subtype.val h
        exfalso
        linarith [x.property,y.property]
    | inr x =>
      cases b with
      | inl y =>
        have he : x.val=y.val := congrArg Subtype.val h
        exfalso
        linarith [x.property,y.property]
      | inr y => exact congrArg Sum.inr (Subtype.ext (congrArg (fun p : PuncturedLine => p.val) h))
  · intro x
    rcases lt_or_gt_of_ne x.property with h|h
    · exact ⟨Sum.inl ⟨x.val,h⟩,Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨x.val,h⟩,Subtype.ext rfl⟩

def raysChart : (NegRay ⊕ PosRay) ≃ₜ PuncturedLine := by
  let e := Equiv.ofBijective rayMap rayMap_bijective
  apply e.toHomeomorphOfContinuousOpen
  · apply continuous_sum_dom.mpr
    exact ⟨continuous_subtype_val.subtype_mk _,continuous_subtype_val.subtype_mk _⟩
  · apply isOpenMap_sum.mpr
    exact ⟨(isOpen_Iio : IsOpen (Iio (0:ℝ))).isOpenMap_subtype_val.subtype_mk _,
      (isOpen_Ioi : IsOpen (Ioi (0:ℝ))).isOpenMap_subtype_val.subtype_mk _⟩

/-- Equation quartic-morse-components, in the real one-point
compactification model used by the existing certificate. -/
def deletedCompactRays : DeletedCompactLine ≃ₜ (NegRay ⊕ PosRay) :=
  deletedCompactChart.symm.trans raysChart.symm

theorem ray_images_disjoint : Disjoint (rayMap '' (range (Sum.inl : NegRay → NegRay ⊕ PosRay)))
    (rayMap '' (range (Sum.inr : PosRay → NegRay ⊕ PosRay))) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,⟨x,rfl⟩,ha⟩ := hp
  obtain ⟨b,⟨y,rfl⟩,hb⟩ := hq
  have h : x.val=y.val := congrArg Subtype.val (ha.trans hb.symm)
  linarith [x.property,y.property]

end Manuscript14.QuarticCuspAndComponents

#print axioms Manuscript14.QuarticCuspAndComponents.exact_cusp_factorization
#print axioms Manuscript14.QuarticCuspAndComponents.units_at_origin
#print axioms Manuscript14.QuarticCuspAndComponents.unitA_smooth
#print axioms Manuscript14.QuarticCuspAndComponents.unitB_smooth
#print axioms Manuscript14.QuarticCuspAndComponents.units_positive_near_origin
#print axioms Manuscript14.QuarticCuspAndComponents.normalU_fourth
#print axioms Manuscript14.QuarticCuspAndComponents.normalW_cube
#print axioms Manuscript14.QuarticCuspAndComponents.actual_normal_form
#print axioms Manuscript14.QuarticCuspAndComponents.actual_zero_locus_near_origin
#print axioms Manuscript14.QuarticCuspAndComponents.local_branch_sign
#print axioms Manuscript14.QuarticCuspAndComponents.local_branch_zero
#print axioms Manuscript14.QuarticCuspAndComponents.punctureMap_bijective
#print axioms Manuscript14.QuarticCuspAndComponents.punctured_line_open
#print axioms Manuscript14.QuarticCuspAndComponents.deletedCompactChart
#print axioms Manuscript14.QuarticCuspAndComponents.rayMap_bijective
#print axioms Manuscript14.QuarticCuspAndComponents.raysChart
#print axioms Manuscript14.QuarticCuspAndComponents.deletedCompactRays
#print axioms Manuscript14.QuarticCuspAndComponents.ray_images_disjoint
