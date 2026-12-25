import M15_Jost540_ClosedQuadratic
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A bounded symmetric shifted resolvent on the full L² space, constructed by
Lax–Milgram on the Hilbert graph. No existence assumption about the operator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal
namespace M15.ClosedForm

abbrev HProd := WithLp 2 (H × H)

def forgetProd : HProd ≃L[ℝ] H × H :=
  WithLp.prodContinuousLinearEquiv 2 ℝ H H

def hilbertGraph : Submodule ℝ HProd :=
  closedGraph.comap forgetProd.toLinearEquiv.toLinearMap

theorem hilbertGraph_closed : IsClosed (hilbertGraph : Set HProd) :=
  closedGraph_isClosed.preimage forgetProd.continuous

instance : CompleteSpace hilbertGraph := hilbertGraph_closed.completeSpace_coe

def graphPair (z : hilbertGraph) : H × H := forgetProd z.1

theorem graphPair_mem (z : hilbertGraph) : graphPair z ∈ closedGraph := z.property

def graphLift (z : H × H) (hz : z ∈ closedGraph) : hilbertGraph :=
  ⟨forgetProd.symm z, by
    change forgetProd (forgetProd.symm z) ∈ closedGraph
    simpa using hz⟩

theorem graphPair_lift (z : H × H) (hz : z ∈ closedGraph) :
    graphPair (graphLift z hz) = z := forgetProd.apply_symm_apply z

def j : hilbertGraph →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H H).comp (forgetProd.toContinuousLinearMap.comp hilbertGraph.subtypeL)

def d : hilbertGraph →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ H H).comp (forgetProd.toContinuousLinearMap.comp hilbertGraph.subtypeL)

theorem j_eq (z : hilbertGraph) : j z = (graphPair z).1 := rfl
theorem d_eq (z : hilbertGraph) : d z = (graphPair z).2 := rfl

theorem j_injective : Function.Injective j := by
  intro z w hw
  apply Subtype.ext
  apply forgetProd.injective
  exact Prod.ext hw (closedGraph_derivative_unique
    (show (j z,d z) ∈ closedGraph from graphPair_mem z)
    (show (j z,d w) ∈ closedGraph from hw.symm ▸ graphPair_mem w))

theorem j_dense : DenseRange j := by
  have hsub : (formDomain : Set H) ⊆ range j := by
    rintro f ⟨z,hz,hf⟩
    exact ⟨graphLift z hz, by rw [j_eq,graphPair_lift]; exact hf⟩
  exact form_domain_dense.mono hsub

theorem j_range_eq_domain : range j = (formDomain : Set H) := by
  ext f
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨graphPair z,graphPair_mem z,rfl⟩
  · rintro ⟨z,hz,hf⟩
    exact ⟨graphLift z hz, by rw [j_eq,graphPair_lift]; exact hf⟩

theorem graph_norm_sq (z : hilbertGraph) :
    ‖z‖^2 = ‖j z‖^2+‖d z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  rfl

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

def formB : hilbertGraph →L[ℝ] hilbertGraph →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp d d +
    (innerSL ℝ).bilinearComp j ((multiplier V C hV hC).comp j)

theorem formB_apply (z w : hilbertGraph) :
    formB V C hV hC z w = bilinear V C hV hC (graphPair z) (graphPair w) := rfl

theorem formB_symm (z w : hilbertGraph) :
    formB V C hV hC z w = formB V C hV hC w z := by
  rw [formB_apply,formB_apply,bilinear_symm]

def massB : hilbertGraph →L[ℝ] hilbertGraph →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp j j

def shiftedB : hilbertGraph →L[ℝ] hilbertGraph →L[ℝ] ℝ :=
  formB V C hV hC+(C+1) • massB

theorem shiftedB_apply (z w : hilbertGraph) :
    shiftedB V C hV hC z w = formB V C hV hC z w+(C+1)*⟪j z,j w⟫_ℝ := rfl

theorem shiftedB_symm (z w : hilbertGraph) :
    shiftedB V C hV hC z w = shiftedB V C hV hC w z := by
  rw [shiftedB_apply,shiftedB_apply,formB_symm,real_inner_comm (j w) (j z)]

theorem shiftedB_diag (z : hilbertGraph) :
    shiftedB V C hV hC z z = shiftedEnergy V C hV hC (graphPair z) := by
  rw [shiftedB_apply,formB_apply,bilinear_diag,real_inner_self_eq_norm_sq]
  rfl

theorem shiftedB_coercive : IsCoercive (shiftedB V C hV hC) := by
  refine ⟨1,zero_lt_one,fun z => ?_⟩
  rw [one_mul,← pow_two,graph_norm_sq,shiftedB_diag,j_eq,d_eq]
  have h := shiftedEnergy_lower V C hV hC (graphPair z)
  linarith

def solveGraph : H →L[ℝ] hilbertGraph :=
  (shiftedB_coercive V C hV hC).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp j.adjoint

theorem solveGraph_spec (f : H) (w : hilbertGraph) :
    shiftedB V C hV hC (solveGraph V C hV hC f) w = ⟪f,j w⟫_ℝ := by
  rw [← (shiftedB_coercive V C hV hC).continuousLinearEquivOfBilin_apply]
  change ⟪(shiftedB_coercive V C hV hC).continuousLinearEquivOfBilin
      ((shiftedB_coercive V C hV hC).continuousLinearEquivOfBilin.symm (j.adjoint f)),w⟫_ℝ = _
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.adjoint_inner_left]

theorem solveGraph_unique (f : H) (z : hilbertGraph)
    (hz : ∀ w : hilbertGraph, shiftedB V C hV hC z w = ⟪f,j w⟫_ℝ) :
    z = solveGraph V C hV hC f := by
  apply (shiftedB_coercive V C hV hC).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro w
  simp only [(shiftedB_coercive V C hV hC).continuousLinearEquivOfBilin_apply,hz,solveGraph_spec]

def resolvent : H →L[ℝ] H := j.comp (solveGraph V C hV hC)

theorem resolvent_symm (f g : H) :
    ⟪f,resolvent V C hV hC g⟫_ℝ = ⟪resolvent V C hV hC f,g⟫_ℝ := by
  change ⟪f,j (solveGraph V C hV hC g)⟫_ℝ = ⟪j (solveGraph V C hV hC f),g⟫_ℝ
  rw [real_inner_comm g,← solveGraph_spec V C hV hC f,
    ← solveGraph_spec V C hV hC g,shiftedB_symm]

theorem resolvent_nonneg (f : H) : 0 ≤ ⟪f,resolvent V C hV hC f⟫_ℝ := by
  change 0 ≤ ⟪f,j (solveGraph V C hV hC f)⟫_ℝ
  rw [← solveGraph_spec,shiftedB_diag]
  exact (sq_nonneg _).trans (shiftedEnergy_norm_lower V C hV hC _)

theorem resolvent_injective : Function.Injective (resolvent V C hV hC) := by
  intro f g hfg
  have hs : solveGraph V C hV hC f = solveGraph V C hV hC g := j_injective hfg
  apply form_domain_dense.eq_of_inner_left
  intro z
  obtain ⟨w,hw⟩ : (z:H) ∈ range j := by rw [j_range_eq_domain]; exact z.property
  rw [← hw,← solveGraph_spec V C hV hC f,← solveGraph_spec V C hV hC g,hs]

theorem resolvent_dense : DenseRange (resolvent V C hV hC) := by
  let S := LinearMap.range (resolvent V C hV hC).toLinearMap
  have hS : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    have he : resolvent V C hV hC f = 0 := by
      apply ext_inner_left ℝ
      intro g
      rw [inner_zero_right, resolvent_symm]
      exact (S.mem_orthogonal f).mp hf _ ⟨g,rfl⟩
    apply resolvent_injective V C hV hC
    rw [map_zero]
    exact he
  change Dense (S : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_orthogonal_eq_closure,
    hS,Submodule.bot_orthogonal_eq_top]

end M15.ClosedForm
