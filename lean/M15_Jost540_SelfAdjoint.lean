import M15_Jost540_LaxResolvent
import M15_Jost540_ShiftedInverse

/-! The real L² self-adjoint realization of the bounded-potential Schrödinger
form. Its construction identifies the operator and its weak differential action,
with the operator threshold inherited from the dense form domain. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace M15.ClosedForm

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

def schrodinger : H →ₗ.[ℝ] H :=
  M15.ShiftedInverse.operator (resolvent V C hV hC)
    (resolvent_injective V C hV hC) (C+1)

theorem schrodinger_selfadjoint : IsSelfAdjoint (schrodinger V C hV hC) :=
  M15.ShiftedInverse.operator_selfadjoint _ _ _ (resolvent_symm V C hV hC)
    (resolvent_dense V C hV hC)

theorem schrodinger_dense : Dense ((schrodinger V C hV hC).domain : Set H) :=
  resolvent_dense V C hV hC

theorem schrodinger_closed : IsClosed ((schrodinger V C hV hC).graph : Set (H × H)) :=
  M15.ShiftedInverse.operator_graph_closed _ _ _

def resolventDomain (f : H) : (schrodinger V C hV hC).domain :=
  M15.ShiftedInverse.onRange _ _ _ f

theorem resolventDomain_val (f : H) : (resolventDomain V C hV hC f : H) =
    resolvent V C hV hC f := rfl

theorem schrodinger_resolvent (f : H) :
    schrodinger V C hV hC (resolventDomain V C hV hC f) =
      f-(C+1) • resolvent V C hV hC f :=
  M15.ShiftedInverse.operator_onRange _ _ _ f

theorem schrodinger_shift_surjective (f : H) :
    ∃ z : (schrodinger V C hV hC).domain,
      schrodinger V C hV hC z+(C+1) • (z:H) = f :=
  ⟨resolventDomain V C hV hC f,M15.ShiftedInverse.operator_shift_onRange _ _ _ f⟩

theorem schrodinger_shift_left_inverse (z : (schrodinger V C hV hC).domain) :
    resolvent V C hV hC (schrodinger V C hV hC z+(C+1) • (z:H)) = (z:H) :=
  M15.ShiftedInverse.operator_shift_inverse _ _ _ z

def graphOfDomain (z : (schrodinger V C hV hC).domain) : hilbertGraph :=
  solveGraph V C hV hC (schrodinger V C hV hC z+(C+1) • (z:H))

theorem graphOfDomain_val (z : (schrodinger V C hV hC).domain) :
    j (graphOfDomain V C hV hC z) = (z:H) :=
  schrodinger_shift_left_inverse V C hV hC z

theorem graphOfDomain_weak (z : (schrodinger V C hV hC).domain) (w : hilbertGraph) :
    formB V C hV hC (graphOfDomain V C hV hC z) w =
      ⟪schrodinger V C hV hC z,j w⟫_ℝ := by
  have h := solveGraph_spec V C hV hC
      (schrodinger V C hV hC z+(C+1) • (z:H)) w
  change shiftedB V C hV hC (graphOfDomain V C hV hC z) w = _ at h
  rw [shiftedB_apply,graphOfDomain_val,inner_add_left,real_inner_smul_left] at h
  linarith

theorem schrodinger_form_identity (z : (schrodinger V C hV hC).domain) :
    ⟪schrodinger V C hV hC z,(z:H)⟫_ℝ =
      quadratic V C hV hC (graphPair (graphOfDomain V C hV hC z)) := by
  rw [← graphOfDomain_val V C hV hC z,← graphOfDomain_weak V C hV hC,
    formB_apply,bilinear_diag]

theorem graphOfDomain_resolvent (f : H) :
    graphOfDomain V C hV hC (resolventDomain V C hV hC f) = solveGraph V C hV hC f := by
  unfold graphOfDomain
  rw [schrodinger_resolvent,resolventDomain_val,sub_add_cancel]

theorem solveGraph_dense : DenseRange (solveGraph V C hV hC) := by
  let S := LinearMap.range (solveGraph V C hV hC).toLinearMap
  have hS : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    let e := (shiftedB_coercive V C hV hC).continuousLinearEquivOfBilin
    let a := e.symm w
    have ha : e a = w := e.apply_symm_apply w
    have hz : j a = 0 := by
      apply ext_inner_left ℝ
      intro f
      rw [inner_zero_right,← solveGraph_spec V C hV hC f,shiftedB_symm,
        ← (shiftedB_coercive V C hV hC).continuousLinearEquivOfBilin_apply]
      change ⟪e a,solveGraph V C hV hC f⟫_ℝ = _
      rw [ha,real_inner_comm]
      exact (S.mem_orthogonal w).mp hw _ ⟨f,rfl⟩
    have ha0 : a = 0 := j_injective (by simpa using hz)
    rw [← ha,ha0,map_zero]
  change Dense (S : Set hilbertGraph)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_orthogonal_eq_closure,
    hS,Submodule.bot_orthogonal_eq_top]

theorem schrodinger_nonnegative_iff_form :
    (∀ z : (schrodinger V C hV hC).domain, 0 ≤ ⟪schrodinger V C hV hC z,(z:H)⟫_ℝ) ↔
      (∀ z ∈ closedGraph, 0 ≤ quadratic V C hV hC z) := by
  constructor
  · intro h z hz
    have hc : IsClosed {w : hilbertGraph | 0 ≤ quadratic V C hV hC (graphPair w)} :=
      isClosed_le continuous_const ((quadratic_cont V C hV hC).comp
        (forgetProd.continuous.comp continuous_subtype_val))
    have hsub : range (solveGraph V C hV hC) ⊆
        {w : hilbertGraph | 0 ≤ quadratic V C hV hC (graphPair w)} := by
      rintro _ ⟨f,rfl⟩
      have hh := h (resolventDomain V C hV hC f)
      rw [schrodinger_form_identity,graphOfDomain_resolvent] at hh
      exact hh
    have hmem : graphLift z hz ∈ closure (range (solveGraph V C hV hC)) :=
      (solveGraph_dense V C hV hC).closure_eq ▸ mem_univ _
    have hh := closure_minimal hsub hc hmem
    change 0 ≤ quadratic V C hV hC (graphPair (graphLift z hz)) at hh
    rwa [graphPair_lift] at hh
  · intro h z
    rw [schrodinger_form_identity]
    exact h _ (graphPair_mem _)

theorem schrodinger_lower_bound (z : (schrodinger V C hV hC).domain) :
    -C * ‖(z:H)‖^2 ≤ ⟪schrodinger V C hV hC z,(z:H)⟫_ℝ := by
  rw [schrodinger_form_identity,← graphOfDomain_val V C hV hC z]
  have hh := quadratic_lower V C hV hC (graphPair (graphOfDomain V C hV hC z))
  rw [← j_eq,← d_eq] at hh
  linarith [sq_nonneg ‖d (graphOfDomain V C hV hC z)‖]

theorem schrodinger_weak_expression (z : (schrodinger V C hV hC).domain)
    (b : CoreTest) :
    ⟪d (graphOfDomain V C hV hC z),b.pair.2⟫_ℝ +
      ⟪(z:H),multiplier V C hV hC b.pair.1⟫_ℝ =
      ⟪schrodinger V C hV hC z,b.pair.1⟫_ℝ := by
  have h := graphOfDomain_weak V C hV hC z (graphLift b.pair (pair_mem_closed b))
  rw [formB_apply,graphPair_lift] at h
  unfold bilinear at h
  rw [← j_eq,← d_eq,graphOfDomain_val] at h
  rwa [j_eq,graphPair_lift] at h

end M15.ClosedForm

namespace M15.Jost522.Fredholm.Eulerian
open M15.ClosedForm

def eulerianSchrodinger (c : ℝ) : H →ₗ.[ℝ] H :=
  schrodinger (boundedPotential c) (2+8*|c|) (boundedPotential_cont c) (potential_uniform_bound c)

theorem eulerianSchrodinger_selfadjoint (c : ℝ) :
    IsSelfAdjoint (eulerianSchrodinger c) :=
  schrodinger_selfadjoint _ _ _ _

theorem eulerianSchrodinger_dense (c : ℝ) :
    Dense ((eulerianSchrodinger c).domain : Set H) :=
  schrodinger_dense _ _ _ _

theorem eulerianSchrodinger_closed (c : ℝ) :
    IsClosed ((eulerianSchrodinger c).graph : Set (H × H)) :=
  schrodinger_closed _ _ _ _

theorem eulerianSchrodinger_lower (c : ℝ) (z : (eulerianSchrodinger c).domain) :
    -(2+8*|c|)*‖(z:H)‖^2 ≤ ⟪eulerianSchrodinger c z,(z:H)⟫_ℝ :=
  schrodinger_lower_bound _ _ _ _ z

theorem eulerianSchrodinger_exact_threshold (c : ℝ) :
    (∀ z : (eulerianSchrodinger c).domain, 0 ≤ ⟪eulerianSchrodinger c z,(z:H)⟫_ℝ) ↔
      c ≤ staticCritical :=
  (schrodinger_nonnegative_iff_form _ _ _ _).trans (eulerian_closed_threshold_iff c)

theorem eulerianSchrodinger_supercritical (c : ℝ) (hc : staticCritical < c) :
    ∃ z : (eulerianSchrodinger c).domain, ⟪eulerianSchrodinger c z,(z:H)⟫_ℝ < 0 := by
  by_contra! h
  exact (not_le_of_gt hc) ((eulerianSchrodinger_exact_threshold c).mp h)

end M15.Jost522.Fredholm.Eulerian
