import SpecialImaginaryPoint.M14HopfAxialMoments
import SpecialImaginaryPoint.EulerianQuaternionBetaIdentification
import SpecialImaginaryPoint.M14FeffermanGlobal
import SpecialImaginaryPoint.GramCommutationTheorem52
import SpecialImaginaryPoint.Section74FriedrichsForm

/-! M14 Theorem 5.6, exact source 14 December. Complete the independent
axial moment calculation by identifying the actual Borel pushforward,
construct J on the literal L² spaces and identify J S J* with the
spatial integral on all of L². This is not the identification with
the global round Sobolev Laplacian. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.ActualHopfGram
open M14.EulerianSpin Manuscript14.HopfAxial
open Manuscript14.FeffermanGlobal (axial)
open Manuscript14Gram.Theorem52 (H ν integral_nu cLp cLp_ae_eq S SFun S_apply_ae)
open MeasureTheory Set Filter
open scoped Quaternion ENNReal Topology InnerProductSpace

local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩
local instance : FiniteDimensional ℝ ℍ :=
  FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
    Quaternion.linearIsometryEquivTuple.injective
local instance : IsFiniteMeasure quaternionHaar :=
  ⟨by rw [quaternionHaar_mass]; norm_num⟩
local instance : CompactSpace Manuscript14.HopfAxial.Q :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℍ) 1)

def uniform01 : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
def Tlaw : Measure ℝ := quaternionHaar.map T

theorem uniform01_mass : uniform01 univ=1 := by
  rw [uniform01,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
  norm_num

theorem Tlaw_mass : Tlaw univ=1 := by
  rw [Tlaw,Measure.map_apply T_cont.measurable MeasurableSet.univ,
    preimage_univ,quaternionHaar_mass]

local instance : IsFiniteMeasure uniform01 := ⟨by rw [uniform01_mass]; norm_num⟩
local instance : IsFiniteMeasure Tlaw := ⟨by rw [Tlaw_mass]; norm_num⟩

theorem Tlaw_support : Tlaw (Icc (0:ℝ) 1)ᶜ=0 := by
  rw [Tlaw,Measure.map_apply T_cont.measurable measurableSet_Icc.compl]
  have he : T ⁻¹' (Icc (0:ℝ) 1)ᶜ=∅ := by
    ext q
    simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false]
    exact iff_false_intro (not_not_intro (T_range q))
  rw [he,measure_empty]

theorem uniform01_support : uniform01 (Icc (0:ℝ) 1)ᶜ=0 := by
  rw [uniform01,Measure.restrict_apply measurableSet_Icc.compl,compl_inter_self,measure_empty]

theorem uniform01_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : (∫ t,g t ∂uniform01)=∫ t in (0:ℝ)..1,g t := by
  rw [uniform01,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    integral_Icc_eq_integral_Ioc]

theorem uniform01_moment (n : ℕ) :
    (∫ t,t^n ∂uniform01)=1/((n:ℝ)+1) := by
  rw [uniform01_integral,integral_pow]
  simp

theorem Tlaw_moment (n : ℕ) : (∫ t,t^n ∂Tlaw)=1/((n:ℝ)+1) := by
  unfold Tlaw
  have hc : Continuous (fun t : ℝ => t^n) := continuous_id.pow n
  have he := integral_map_of_stronglyMeasurable (μ:=quaternionHaar) T_cont.measurable hc.stronglyMeasurable
  change (∫ t : ℝ,t^n ∂quaternionHaar.map T) = (∫ q,T q^n ∂quaternionHaar) at he
  rw [he]
  exact moment_exact n

theorem Tlaw_eq_uniform01 : Tlaw=uniform01 := by
  apply real_compact_moment_determinacy _ _ Tlaw_support uniform01_support
  intro n
  rw [Tlaw_moment,uniform01_moment]

theorem axial_affine (q : Manuscript14.HopfAxial.Q) : axial q=2*T q-1 := by
  unfold axial T
  linarith [quaternion_unit_coordinates q]

theorem axial_measurable : Measurable axial := by
  have h : axial=fun q : Manuscript14.HopfAxial.Q=>2*T q-1 := funext axial_affine
  rw [h]
  exact (continuous_const.mul T_cont |>.sub continuous_const).measurable

theorem axial_measure_map :
    quaternionHaar.map axial = uniform01.map (fun t : ℝ=>2*t-1) := by
  rw [← Tlaw_eq_uniform01,Tlaw,Measure.map_map]
  · congr 1
    exact funext axial_affine
  · fun_prop
  · exact T_cont.measurable

theorem sphere_axial_integral (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ q,g (axial q) ∂quaternionHaar)=∫ t,g t ∂ν := by
  have h1 := integral_map_of_stronglyMeasurable (μ:=quaternionHaar)
    axial_measurable hg.stronglyMeasurable
  rw [axial_measure_map] at h1
  rw [integral_map_of_stronglyMeasurable (μ:=uniform01)
    (show Measurable (fun t : ℝ=>2*t-1) by fun_prop) hg.stronglyMeasurable,
    uniform01_integral] at h1
  rw [← h1,integral_nu]
  have he := intervalIntegral.integral_comp_mul_sub g (a:=0) (b:=1)
    (c:=2) (by norm_num : (2:ℝ)≠0) 1
  norm_num [Complex.real_smul] at he ⊢ <;> first | exact he | rfl

theorem axial_law_eq : quaternionHaar.map axial=ν := by
  have hfinite : IsFiniteMeasure (quaternionHaar.map axial) := by infer_instance
  letI := hfinite
  let μf : FiniteMeasure ℝ := ⟨quaternionHaar.map axial,inferInstance⟩
  let νf : FiniteMeasure ℝ := ⟨ν,inferInstance⟩
  have he : μf=νf := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro g
    have hg : Continuous (fun t : ℝ=>(g t:ℂ)) := Complex.continuous_ofReal.comp g.continuous
    have hh := sphere_axial_integral (fun t : ℝ=>(g t:ℂ)) hg
    rw [← integral_map_of_stronglyMeasurable axial_measurable hg.stronglyMeasurable] at hh
    rw [integral_complex_ofReal,integral_complex_ofReal] at hh
    exact_mod_cast hh
  exact congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) he

theorem axial_preserving : MeasurePreserving axial quaternionHaar ν :=
  ⟨axial_measurable,axial_law_eq⟩

abbrev SphereH := Lp ℂ 2 quaternionHaar

def lift : H →ₗᵢ[ℂ] SphereH :=
  Lp.compMeasurePreservingₗᵢ ℂ axial axial_preserving

theorem lift_rep (f : H) : (lift f : Manuscript14.HopfAxial.Q → ℂ) =ᵐ[quaternionHaar] f ∘ axial :=
  Lp.coeFn_compMeasurePreserving f axial_preserving

theorem lift_inner (f g : H) : ⟪lift f,lift g⟫_ℂ=⟪f,g⟫_ℂ :=
  lift.inner_map_map f g

def JL : H →L[ℂ] SphereH := lift.toContinuousLinearMap

theorem lift_adjoint_left (f : H) : JL.adjoint (JL f)=f := by
  apply ext_inner_left ℂ
  intro g
  rw [JL.adjoint_inner_right]
  exact lift_inner g f

def projection : SphereH →L[ℂ] SphereH := JL.comp JL.adjoint

theorem projection_idempotent (F : SphereH) : projection (projection F)=projection F := by
  change JL (JL.adjoint (JL (JL.adjoint F)))=JL (JL.adjoint F)
  rw [lift_adjoint_left]

theorem projection_range : Set.range projection=Set.range JL := by
  ext F
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨JL.adjoint g,rfl⟩
  · rintro ⟨f,rfl⟩
    refine ⟨JL f,?_⟩
    change JL (JL.adjoint (JL f))=JL f
    rw [lift_adjoint_left]

theorem projection_selfAdjoint : IsSelfAdjoint projection :=
  Manuscript14.FriedrichsForm.resolvent_selfAdjoint JL

def spatialGram (c : ℝ) (hc : 0 < c) : SphereH →L[ℂ] SphereH :=
  JL.comp ((S c hc).comp JL.adjoint)

theorem gram_intertwines (c : ℝ) (hc : 0 < c) (f : H) :
    spatialGram c hc (JL f)=JL (S c hc f) := by
  change JL (S c hc (JL.adjoint (JL f)))=_
  rw [lift_adjoint_left]

theorem gram_projection_left (c : ℝ) (hc : 0 < c) (F : SphereH) :
    projection (spatialGram c hc F)=spatialGram c hc F := by
  change JL (JL.adjoint (JL (S c hc (JL.adjoint F))))=_
  rw [lift_adjoint_left]
  rfl

theorem gram_projection_right (c : ℝ) (hc : 0 < c) (F : SphereH) :
    spatialGram c hc (projection F)=spatialGram c hc F := by
  change JL (S c hc (JL.adjoint (JL (JL.adjoint F))))=_
  rw [lift_adjoint_left]
  rfl

theorem gram_vanishes_perp (c : ℝ) (hc : 0 < c) (F : SphereH)
    (hF : ∀ f : H,⟪JL f,F⟫_ℂ=0) : spatialGram c hc F=0 := by
  have hzero : JL.adjoint F=0 := by
    apply ext_inner_left ℂ
    intro f
    rw [inner_zero_right,JL.adjoint_inner_right]
    exact hF f
  change JL (S c hc (JL.adjoint F))=0
  rw [hzero,map_zero,map_zero]

def row (c u : ℝ) : H :=
  cLp (fun t : ℝ=>(Real.exp (c*u*t):ℂ)) (by fun_prop)

theorem row_rep (c u : ℝ) : (row c u : ℝ → ℂ) =ᵐ[ν] fun t=>(Real.exp (c*u*t):ℂ) :=
  cLp_ae_eq _ _

theorem row_pairing (c u : ℝ) (f : H) :
    ⟪row c u,f⟫_ℂ=SFun c (f : ℝ → ℂ) u := by
  rw [L2.inner_def]
  unfold SFun
  apply integral_congr_ae
  filter_upwards [row_rep c u] with t ht
  rw [RCLike.inner_apply,ht]
  simp only [Complex.conj_ofReal]
  ring

theorem lifted_row_rep (c u : ℝ) :
    (JL (row c u) : Manuscript14.HopfAxial.Q → ℂ) =ᵐ[quaternionHaar]
      fun q=>(Real.exp (c*u*axial q):ℂ) := by
  have he := axial_preserving.quasiMeasurePreserving.ae_eq_comp (row_rep c u)
  exact (lift_rep (row c u)).trans he

theorem actual_integral_row (c u : ℝ) (F : SphereH) :
    SFun c (JL.adjoint F : ℝ → ℂ) u =
      ∫ q,(Real.exp (c*u*axial q):ℂ)*F q ∂quaternionHaar := by
  rw [← row_pairing,JL.adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lifted_row_rep c u] with q hq
  rw [RCLike.inner_apply,hq]
  simp only [Complex.conj_ofReal]
  ring

theorem actual_spatial_kernel (c : ℝ) (hc : 0 < c) (F : SphereH) :
    (spatialGram c hc F : Manuscript14.HopfAxial.Q → ℂ) =ᵐ[quaternionHaar]
      fun q=>∫ r,(Real.exp (c*axial q*axial r):ℂ)*F r ∂quaternionHaar := by
  have h := (lift_rep (S c hc (JL.adjoint F))).trans
    (axial_preserving.quasiMeasurePreserving.ae_eq_comp (S_apply_ae c hc (JL.adjoint F)))
  filter_upwards [h] with q hq
  exact hq.trans (actual_integral_row c (axial q) F)

end Manuscript14.ActualHopfGram

#print axioms Manuscript14.ActualHopfGram.uniform01
#print axioms Manuscript14.ActualHopfGram.Tlaw
#print axioms Manuscript14.ActualHopfGram.uniform01_mass
#print axioms Manuscript14.ActualHopfGram.Tlaw_mass
#print axioms Manuscript14.ActualHopfGram.Tlaw_support
#print axioms Manuscript14.ActualHopfGram.uniform01_support
#print axioms Manuscript14.ActualHopfGram.uniform01_integral
#print axioms Manuscript14.ActualHopfGram.uniform01_moment
#print axioms Manuscript14.ActualHopfGram.Tlaw_moment
#print axioms Manuscript14.ActualHopfGram.Tlaw_eq_uniform01
#print axioms Manuscript14.ActualHopfGram.axial_affine
#print axioms Manuscript14.ActualHopfGram.axial_measurable
#print axioms Manuscript14.ActualHopfGram.axial_measure_map
#print axioms Manuscript14.ActualHopfGram.sphere_axial_integral
#print axioms Manuscript14.ActualHopfGram.axial_law_eq
#print axioms Manuscript14.ActualHopfGram.axial_preserving
#print axioms Manuscript14.ActualHopfGram.lift
#print axioms Manuscript14.ActualHopfGram.lift_rep
#print axioms Manuscript14.ActualHopfGram.lift_inner
#print axioms Manuscript14.ActualHopfGram.JL
#print axioms Manuscript14.ActualHopfGram.lift_adjoint_left
#print axioms Manuscript14.ActualHopfGram.projection
#print axioms Manuscript14.ActualHopfGram.projection_idempotent
#print axioms Manuscript14.ActualHopfGram.projection_range
#print axioms Manuscript14.ActualHopfGram.projection_selfAdjoint
#print axioms Manuscript14.ActualHopfGram.spatialGram
#print axioms Manuscript14.ActualHopfGram.gram_intertwines
#print axioms Manuscript14.ActualHopfGram.gram_projection_left
#print axioms Manuscript14.ActualHopfGram.gram_projection_right
#print axioms Manuscript14.ActualHopfGram.gram_vanishes_perp
#print axioms Manuscript14.ActualHopfGram.row
#print axioms Manuscript14.ActualHopfGram.row_rep
#print axioms Manuscript14.ActualHopfGram.row_pairing
#print axioms Manuscript14.ActualHopfGram.lifted_row_rep
#print axioms Manuscript14.ActualHopfGram.actual_integral_row
#print axioms Manuscript14.ActualHopfGram.actual_spatial_kernel
