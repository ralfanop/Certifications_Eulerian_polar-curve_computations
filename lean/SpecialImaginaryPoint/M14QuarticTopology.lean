import SpecialImaginaryPoint.M14ElementaryEquations

/-! M14.125 (251): actual affine chart of the quartic graph.
The identification of the projective normalization with its one-point
compactification is a separate obligation. -/
noncomputable section
namespace Manuscript14.QuarticTopology
open Set
open Manuscript14.ElementaryEquations

abbrev PuncturedGraph := {p : ℝ × ℝ // p.2 = quartic p.1 ∧ p.1 ≠ 0}
abbrev PuncturedLine := {x : ℝ // x ≠ 0}

theorem quartic_continuous : Continuous quartic := by
  unfold quartic
  fun_prop

def graphChart : PuncturedGraph ≃ₜ PuncturedLine where
  toFun p := ⟨p.1.1, p.2.2⟩
  invFun x := ⟨(x.1, quartic x.1), rfl, x.2⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl p.2.1.symm
  right_inv x := by rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.prodMk (quartic_continuous.comp continuous_subtype_val)).subtype_mk _

theorem actual_punctured_graph_split :
    {p : ℝ × ℝ | p.2 = quartic p.1 ∧ p.1 ≠ 0} =
      (fun x : ℝ => (x, quartic x)) '' Iio 0 ∪
      (fun x : ℝ => (x, quartic x)) '' Ioi 0 := by
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inl ⟨p.1, h, Prod.ext rfl hp.symm⟩
    · exact Or.inr ⟨p.1, h, Prod.ext rfl hp.symm⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨rfl, ne_of_lt hx⟩
    · exact ⟨rfl, ne_of_gt hx⟩

theorem negative_branch_connected :
    IsConnected ((fun x : ℝ => (x, quartic x)) '' Iio 0) :=
  isConnected_Iio.image _ (continuous_id.prodMk quartic_continuous).continuousOn

theorem positive_branch_connected :
    IsConnected ((fun x : ℝ => (x, quartic x)) '' Ioi 0) :=
  isConnected_Ioi.image _ (continuous_id.prodMk quartic_continuous).continuousOn

#print axioms Manuscript14.QuarticTopology.graphChart
#print axioms Manuscript14.QuarticTopology.actual_punctured_graph_split
#print axioms Manuscript14.QuarticTopology.negative_branch_connected
#print axioms Manuscript14.QuarticTopology.positive_branch_connected

open scoped OnePoint
open Projectivization

abbrev AffineGraph := {p : ℝ × ℝ // p.2 = quartic p.1}

def fullGraphChart : AffineGraph ≃ₜ ℝ where
  toFun p := p.1.1
  invFun x := ⟨(x,quartic x),rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk quartic_continuous).subtype_mk _

/-- The one-point compactification of the actual affine graph. -/
def graphCompactification : OnePoint AffineGraph ≃ₜ OnePoint ℝ :=
  fullGraphChart.onePointCongr

theorem compactification_infty :
    graphCompactification (∞ : OnePoint AffineGraph) = ∞ := rfl

theorem compactification_affine (x : ℝ) :
    graphCompactification (↑(fullGraphChart.symm x) : OnePoint AffineGraph) =
      (x : OnePoint ℝ) := by
  change (↑(fullGraphChart (fullGraphChart.symm x)) : OnePoint ℝ) = ↑x
  rw [Homeomorph.apply_symm_apply]

/-- Homogenization of y=x⁴-x²/2+1/32, in ordinary projective
coordinates [X:Y:Z]. No affine restriction is imposed. -/
def homogeneousQuartic (v : Fin 3 → ℝ) : Prop :=
  v 1 * v 2^3 = v 0^4 - v 0^2*v 2^2/2 + v 2^4/32

def affineRepresentative (x : ℝ) : Fin 3 → ℝ := ![x,quartic x,1]
def infinityRepresentative : Fin 3 → ℝ := ![0,1,0]

theorem affineRep_nonzero (x : ℝ) : affineRepresentative x ≠ 0 := by
  intro h
  have h' := congrFun h 2
  norm_num [affineRepresentative] at h'

theorem infinityRep_nonzero : infinityRepresentative ≠ 0 := by
  intro h
  have h' := congrFun h 1
  norm_num [infinityRepresentative] at h'

theorem affineRep_quartic (x : ℝ) : homogeneousQuartic (affineRepresentative x) := by
  simp [homogeneousQuartic,affineRepresentative,quartic]

theorem infinityRep_quartic : homogeneousQuartic infinityRepresentative := by
  norm_num [homogeneousQuartic,infinityRepresentative]

theorem homogeneous_scale (a : ℝ) (v : Fin 3 → ℝ) (hv : homogeneousQuartic v) :
    homogeneousQuartic (a • v) := by
  unfold homogeneousQuartic at hv ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination a^4*hv

theorem quartic_infty_unique (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (hq : homogeneousQuartic v) (hz : v 2 = 0) :
    Projectivization.mk ℝ v hv =
      Projectivization.mk ℝ infinityRepresentative infinityRep_nonzero := by
  have hx4 : v 0^4=0 := by
    unfold homogeneousQuartic at hq
    simpa [hz] using hq.symm
  have hx : v 0=0 := by
    by_contra he
    exact pow_ne_zero _ he hx4
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
  refine ⟨v 1,?_⟩
  funext i
  fin_cases i <;> simp [infinityRepresentative,hx,hz]

theorem quartic_affine_unique (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (hq : homogeneousQuartic v) (hz : v 2 ≠ 0) :
    Projectivization.mk ℝ v hv =
      Projectivization.mk ℝ (affineRepresentative (v 0/v 2))
        (affineRep_nonzero _) := by
  have hy : v 1 = v 2*quartic (v 0/v 2) := by
    unfold homogeneousQuartic at hq
    unfold quartic
    field_simp [hz]
    linear_combination 64*hq
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
  refine ⟨v 2,?_⟩
  funext i
  fin_cases i
  · simp [affineRepresentative,div_eq_mul_inv,mul_comm,mul_left_comm,hz]
  · simpa [affineRepresentative] using hy.symm
  · simp [affineRepresentative]

def projectiveParam : OnePoint ℝ → Projectivization ℝ (Fin 3 → ℝ) :=
  OnePoint.rec (Projectivization.mk ℝ infinityRepresentative infinityRep_nonzero)
    (fun x => Projectivization.mk ℝ (affineRepresentative x) (affineRep_nonzero x))

/-- The actual projective closure has exactly the parametrized points;
in particular there is one, not two, point at infinity. -/
theorem projectiveParam_covers (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (hq : homogeneousQuartic v) :
    ∃ t : OnePoint ℝ, projectiveParam t = Projectivization.mk ℝ v hv := by
  by_cases hz : v 2=0
  · exact ⟨∞,(quartic_infty_unique v hv hq hz).symm⟩
  · exact ⟨(↑(v 0/v 2) : OnePoint ℝ),(quartic_affine_unique v hv hq hz).symm⟩

theorem projectiveParam_injective : Function.Injective projectiveParam := by
  intro x y h
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · rfl
  · exfalso
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    have h1 := congrFun ha 2
    have h2 := congrFun ha 1
    simp [affineRepresentative,infinityRepresentative] at h1 h2
    simp [h1] at h2
  · exfalso
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    have h1 := congrFun ha 2
    simp [affineRepresentative,infinityRepresentative] at h1
  · obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    have h1 := congrFun ha 2
    have h0 := congrFun ha 0
    simp [affineRepresentative] at h1 h0
    simp [h1] at h0
    exact congrArg (fun t : ℝ => (t : OnePoint ℝ)) h0.symm

/-- The literal homogeneous parametrization by the two degree-four
coordinates of the projective line. -/
def homogeneousParam (s t : ℝ) : Fin 3 → ℝ :=
  ![s*t^3,s^4-s^2*t^2/2+t^4/32,t^4]

theorem homogeneousParam_quartic (s t : ℝ) :
    homogeneousQuartic (homogeneousParam s t) := by
  simp [homogeneousQuartic,homogeneousParam]
  ring

theorem homogeneousParam_nonzero (s t : ℝ) (h : s ≠ 0 ∨ t ≠ 0) :
    homogeneousParam s t ≠ 0 := by
  intro he
  have h2 := congrFun he 2
  simp [homogeneousParam] at h2
  have ht : t=0 := by simpa using h2
  have hs : s≠0 := h.resolve_right (not_not_intro ht)
  have h1 := congrFun he 1
  simp [homogeneousParam,ht,hs] at h1

#print axioms Manuscript14.QuarticTopology.fullGraphChart
#print axioms Manuscript14.QuarticTopology.graphCompactification
#print axioms Manuscript14.QuarticTopology.compactification_infty
#print axioms Manuscript14.QuarticTopology.compactification_affine
#print axioms Manuscript14.QuarticTopology.affineRep_nonzero
#print axioms Manuscript14.QuarticTopology.infinityRep_nonzero
#print axioms Manuscript14.QuarticTopology.affineRep_quartic
#print axioms Manuscript14.QuarticTopology.infinityRep_quartic
#print axioms Manuscript14.QuarticTopology.homogeneous_scale
#print axioms Manuscript14.QuarticTopology.quartic_infty_unique
#print axioms Manuscript14.QuarticTopology.quartic_affine_unique
#print axioms Manuscript14.QuarticTopology.projectiveParam_covers
#print axioms Manuscript14.QuarticTopology.projectiveParam_injective
#print axioms Manuscript14.QuarticTopology.homogeneousParam_quartic
#print axioms Manuscript14.QuarticTopology.homogeneousParam_nonzero
end Manuscript14.QuarticTopology
