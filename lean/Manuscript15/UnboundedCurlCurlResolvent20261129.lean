import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Closed-form realization through the inverse of the graph-form resolvent.
No finite-dimensional assumption. The physical identification of the
form domain and its norm is a separate obligation. -/
noncomputable section
open scoped InnerProductSpace
namespace Manuscript15.UnboundedCurlCurlResolvent20261129

variable {E V F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def resolventGraph (R : E →L[ℂ] E) : Submodule ℂ (E × E) :=
  (R.toLinearMap.prod (LinearMap.id - R.toLinearMap)).range

theorem mem_resolventGraph (R : E →L[ℂ] E) (u v : E) :
    (u,v) ∈ resolventGraph R ↔ ∃ x : E, R x=u ∧ x-R x=v := by
  simp [resolventGraph,LinearMap.mem_range,Prod.mk.injEq]

theorem resolventGraph_single_valued (R : E →L[ℂ] E)
    (hinj : Function.Injective R) (x : E × E)
    (hx : x ∈ resolventGraph R) (h0 : x.1=0) : x.2=0 := by
  obtain ⟨y,hy,hv⟩ := (mem_resolventGraph R x.1 x.2).1 hx
  have hy0 : y=0 := hinj (by rw [hy,h0,map_zero])
  simpa [hy0] using hv.symm

def unboundedFromResolvent (R : E →L[ℂ] E) : E →ₗ.[ℂ] E :=
  (resolventGraph R).toLinearPMap

theorem unbounded_graph_eq (R : E →L[ℂ] E) (hinj : Function.Injective R) :
    (unboundedFromResolvent R).graph=resolventGraph R :=
  Submodule.toLinearPMap_graph_eq _ (resolventGraph_single_valued R hinj)

theorem unbounded_domain_eq (R : E →L[ℂ] E) :
    (unboundedFromResolvent R).domain=R.range := by
  ext x
  rw [unboundedFromResolvent,Submodule.toLinearPMap_domain,Submodule.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,hm,he⟩
    obtain ⟨y,hy,_⟩ := (mem_resolventGraph R u v).1 hm
    exact ⟨y,hy.trans he⟩
  · rintro ⟨y,rfl⟩
    exact ⟨(R y,y-R y),(mem_resolventGraph R _ _).2 ⟨y,rfl,rfl⟩,rfl⟩

theorem dense_of_orthogonal_bot (S : Submodule ℂ E) (h : Sᗮ=⊥) :
    Dense (S : Set E) := by
  have hc : S.topologicalClosure=⊤ := by
    rw [← S.orthogonal_orthogonal_eq_closure,h,Submodule.bot_orthogonal_eq_top]
  rw [dense_iff_closure_eq]
  change (S.topologicalClosure : Set E)=Set.univ
  rw [hc,Submodule.top_coe]

theorem selfadjoint_resolvent_dense (R : E →L[ℂ] E)
    (hR : R.adjoint=R) (hinj : Function.Injective R) :
    Dense (R.range : Set E) := by
  apply dense_of_orthogonal_bot
  rw [R.orthogonal_range,hR]
  ext x
  simp only [LinearMap.mem_ker,Submodule.mem_bot]
  exact ⟨fun h => hinj (by simpa using h),fun h => by simp [h]⟩

theorem resolvent_inner (R : E →L[ℂ] E) (hR : R.adjoint=R) (x y : E) :
    inner ℂ (R x) y=inner ℂ x (R y) := by
  calc
    inner ℂ (R x) y = inner ℂ x (R.adjoint y) := (ContinuousLinearMap.adjoint_inner_right R x y).symm
    _ = _ := by rw [hR]

theorem resolventGraph_adjoint_eq (R : E →L[ℂ] E) (hR : R.adjoint=R) :
    (resolventGraph R).adjoint=resolventGraph R := by
  ext ⟨u,v⟩
  rw [Submodule.mem_adjoint_iff,mem_resolventGraph]
  constructor
  · intro h
    have he : u=R (u+v) := by
      apply ext_inner_left ℂ
      intro x
      have hx := h (R x) (x-R x) ((mem_resolventGraph R _ _).2 ⟨x,rfl,rfl⟩)
      have hx' : inner ℂ (x-R x) u=inner ℂ (R x) v := sub_eq_zero.mp hx
      rw [inner_sub_left] at hx'
      rw [← resolvent_inner R hR,inner_add_right]
      exact (sub_eq_iff_eq_add.mp hx').trans (add_comm _ _)
    exact ⟨u+v,he.symm,by rw [← he]; abel⟩
  · rintro ⟨x,rfl,rfl⟩ a b hab
    obtain ⟨y,rfl,rfl⟩ := (mem_resolventGraph R a b).1 hab
    rw [inner_sub_left,inner_sub_right, resolvent_inner R hR y x]
    abel

theorem unboundedFromResolvent_selfadjoint (R : E →L[ℂ] E)
    (hR : R.adjoint=R) (hinj : Function.Injective R) :
    IsSelfAdjoint (unboundedFromResolvent R) := by
  have hd : Dense ((unboundedFromResolvent R).domain : Set E) := by
    rw [unbounded_domain_eq]
    exact selfadjoint_resolvent_dense R hR hinj
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd,unbounded_graph_eq R hinj,
    resolventGraph_adjoint_eq R hR]

def formResolvent (J : V →L[ℂ] E) : E →L[ℂ] E := J.comp J.adjoint

theorem formResolvent_adjoint (J : V →L[ℂ] E) :
    (formResolvent J).adjoint=formResolvent J := by
  simp [formResolvent,ContinuousLinearMap.adjoint_comp]

theorem formResolvent_injective (J : V →L[ℂ] E) (hd : DenseRange J) :
    Function.Injective (formResolvent J) := by
  have hj : J.adjoint.ker=⊥ := by
    rw [← J.orthogonal_range]
    rw [← Submodule.orthogonal_closure]
    have hc : J.range.topologicalClosure=⊤ := by
      ext x
      change x ∈ closure (Set.range J) ↔ x ∈ (⊤ : Submodule ℂ E)
      rw [hd.closure_range]
      simp
    rw [hc,Submodule.top_orthogonal_eq_bot]
  have hk : (formResolvent J).ker=⊥ := by
    rw [formResolvent,J.ker_self_comp_adjoint,hj]
  exact LinearMap.ker_eq_bot.mp hk

theorem closed_form_selfadjoint (J : V →L[ℂ] E) (hd : DenseRange J) :
    IsSelfAdjoint (unboundedFromResolvent (formResolvent J)) :=
  unboundedFromResolvent_selfadjoint _ (formResolvent_adjoint J)
    (formResolvent_injective J hd)

/-- If V is the energy graph space and J,K are its field and weighted
curl maps, the operator defined above has exactly the variational graph
of the curl energy, rather than just an abstract self-adjoint extension. -/
theorem form_graph_iff (J : V →L[ℂ] E) (K : V →L[ℂ] F)
    (henergy : ∀ x y : V, inner ℂ x y =
      inner ℂ (J x) (J y)+inner ℂ (K x) (K y))
    (u v : E) :
    (u,v) ∈ resolventGraph (formResolvent J) ↔
      ∃ w : V, J w=u ∧ ∀ z : V, inner ℂ (K z) (K w)=inner ℂ (J z) v := by
  rw [mem_resolventGraph]
  constructor
  · rintro ⟨f,hf,hv⟩
    refine ⟨J.adjoint f,hf,?_⟩
    intro z
    have hh := henergy z (J.adjoint f)
    rw [ContinuousLinearMap.adjoint_inner_right] at hh
    change inner ℂ (J z) f =
      inner ℂ (J z) (formResolvent J f)+inner ℂ (K z) (K (J.adjoint f)) at hh
    rw [← hv,inner_sub_right]
    rw [hh]
    abel
  · rintro ⟨w,hw,hform⟩
    have h : J.adjoint (u+v)=w := by
      apply ext_inner_left ℂ
      intro z
      rw [ContinuousLinearMap.adjoint_inner_right,inner_add_right,henergy,hw,hform]
    have hr : formResolvent J (u+v)=u := by
      change J (J.adjoint (u+v))=u
      rw [h,hw]
    exact ⟨u+v,hr,by rw [hr]; abel⟩

end Manuscript15.UnboundedCurlCurlResolvent20261129

#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.mem_resolventGraph
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.resolventGraph_single_valued
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.unbounded_graph_eq
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.unbounded_domain_eq
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.dense_of_orthogonal_bot
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.selfadjoint_resolvent_dense
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.resolvent_inner
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.resolventGraph_adjoint_eq
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.unboundedFromResolvent_selfadjoint
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.formResolvent_adjoint
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.formResolvent_injective
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.closed_form_selfadjoint
#print axioms Manuscript15.UnboundedCurlCurlResolvent20261129.form_graph_iff
