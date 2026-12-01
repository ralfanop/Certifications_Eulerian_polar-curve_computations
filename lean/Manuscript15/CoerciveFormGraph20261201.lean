import Mathlib

/-! Abstract Hilbert-space construction for M15 grav-antipodal-form and S.
The energy Hilbert space E and pivot H must still be identified with the
actual periodic weighted Sobolev and L2 spaces. The inverse and its
maximal adjoint graph are constructed, not postulated. -/
noncomputable section
open scoped InnerProductSpace
namespace Manuscript15.CoerciveFormGraph20261201

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

def inverse (J : E →L[ℂ] H) : H →L[ℂ] H :=
  J.comp J.adjoint

theorem inverse_adjoint (J : E →L[ℂ] H) :
    (inverse J).adjoint = inverse J := by
  unfold inverse
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem inverse_symmetric (J : E →L[ℂ] H) (f g : H) :
    ⟪inverse J f, g⟫_ℂ = ⟪f, inverse J g⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, inverse_adjoint]

theorem weak_solution (J : E →L[ℂ] H) (f : H) (v : E) :
    ⟪J.adjoint f, v⟫_ℂ = ⟪f, J v⟫_ℂ :=
  J.adjoint_inner_left v f

theorem weak_solution_unique (J : E →L[ℂ] H) (f : H) (u : E)
    (hu : ∀ v : E, ⟪u,v⟫_ℂ = ⟪f,J v⟫_ℂ) :
    u = J.adjoint f := by
  apply ext_inner_right ℂ
  intro v
  rw [hu, weak_solution]

theorem adjoint_kernel_zero (J : E →L[ℂ] H)
    (hd : J.range.topologicalClosure = ⊤) :
    J.adjoint.ker = ⊥ := by
  rw [← J.orthogonal_range, ← Submodule.orthogonal_closure, hd,
    Submodule.top_orthogonal_eq_bot]

theorem inverse_injective (J : E →L[ℂ] H)
    (hd : J.range.topologicalClosure = ⊤) :
    Function.Injective (inverse J) := by
  apply J.self_comp_adjoint_injective_iff.mpr
  apply LinearMap.ker_eq_bot.mp
  exact adjoint_kernel_zero J hd

theorem inverse_dense_range (J : E →L[ℂ] H)
    (hd : J.range.topologicalClosure = ⊤) :
    (inverse J).range.topologicalClosure = ⊤ := by
  have hk : (inverse J).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (inverse_injective J hd)
  have h := (inverse J).orthogonal_ker
  rw [inverse_adjoint, hk] at h
  simpa using h.symm

def graph (J : E →L[ℂ] H) (x y : H) : Prop := x = inverse J y

theorem graph_single_valued (J : E →L[ℂ] H)
    (hd : J.range.topologicalClosure = ⊤) {x y z : H}
    (hy : graph J x y) (hz : graph J x z) : y=z :=
  inverse_injective J hd (hy.symm.trans hz)

theorem graph_adjoint_iff (J : E →L[ℂ] H) (x y : H) :
    (∀ u v : H, graph J u v → ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ) ↔ graph J x y := by
  constructor
  · intro h
    have he : ∀ v : H, ⟪v,x⟫_ℂ = ⟪v,inverse J y⟫_ℂ := by
      intro v
      exact (h (inverse J v) v rfl).trans (inverse_symmetric J v y)
    change x = inverse J y
    have hz := he (x-inverse J y)
    have hh : ⟪x-inverse J y,x-inverse J y⟫_ℂ = 0 := by
      rw [inner_sub_right, hz, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  · intro h u v huv
    change x = inverse J y at h
    change u = inverse J v at huv
    rw [h, huv, inverse_symmetric]

theorem graph_closed (J : E →L[ℂ] H) :
    IsClosed {p : H × H | graph J p.1 p.2} := by
  exact isClosed_eq continuous_fst ((inverse J).continuous.comp continuous_snd)

theorem graph_weak_form (J : E →L[ℂ] H) (x f : H) :
    graph J x f ↔ ∃ u : E, J u = x ∧ ∀ v : E, ⟪u,v⟫_ℂ = ⟪f,J v⟫_ℂ := by
  constructor
  · intro h
    exact ⟨J.adjoint f, h.symm, weak_solution J f⟩
  · rintro ⟨u,hu,hw⟩
    change x = inverse J f
    rw [← hu, weak_solution_unique J f u hw]
    rfl

end Manuscript15.CoerciveFormGraph20261201

#print axioms Manuscript15.CoerciveFormGraph20261201.inverse_adjoint
#print axioms Manuscript15.CoerciveFormGraph20261201.inverse_symmetric
#print axioms Manuscript15.CoerciveFormGraph20261201.weak_solution
#print axioms Manuscript15.CoerciveFormGraph20261201.weak_solution_unique
#print axioms Manuscript15.CoerciveFormGraph20261201.adjoint_kernel_zero
#print axioms Manuscript15.CoerciveFormGraph20261201.inverse_injective
#print axioms Manuscript15.CoerciveFormGraph20261201.inverse_dense_range
#print axioms Manuscript15.CoerciveFormGraph20261201.graph_single_valued
#print axioms Manuscript15.CoerciveFormGraph20261201.graph_adjoint_iff
#print axioms Manuscript15.CoerciveFormGraph20261201.graph_closed
#print axioms Manuscript15.CoerciveFormGraph20261201.graph_weak_form
