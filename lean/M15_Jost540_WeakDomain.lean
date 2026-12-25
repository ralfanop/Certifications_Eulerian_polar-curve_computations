import M15_Jost540_SelfAdjoint

/-! Identification of the operator domain by a graph-closed first derivative
and a distributional second derivative. The operator action is the actual
weak differential expression, with no formal integration-by-parts hypothesis. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace M15.ClosedForm

def WeakDerivative (f df : H) : Prop :=
  ∀ b : CoreTest, ⟪b.pair.1,df⟫_ℝ + ⟪b.pair.2,f⟫_ℝ = 0

theorem closedGraph_weak {z : H × H} (hz : z ∈ closedGraph) :
    WeakDerivative z.1 z.2 := by
  intro b
  exact (weakFunctional_apply b z) ▸ closed_weak_zero b hz

theorem weakDerivative_unique {f df dg : H}
    (hf : WeakDerivative f df) (hg : WeakDerivative f dg) : df = dg := by
  have h : df-dg = 0 := by
    apply annihilate_tests_eq_zero
    intro b
    rw [inner_sub_right]
    linarith [hf b,hg b]
  exact sub_eq_zero.mp h

theorem weakDerivative_all_graph {f df : H} (hf : WeakDerivative f df)
    {w : H × H} (hw : w ∈ closedGraph) :
    ⟪w.1,df⟫_ℝ+⟪w.2,f⟫_ℝ = 0 := by
  have hcont : Continuous (fun z : H × H =>
      ⟪z.1,df⟫_ℝ+⟪z.2,f⟫_ℝ) :=
    (continuous_inner.comp (continuous_fst.prodMk continuous_const)).add
      (continuous_inner.comp (continuous_snd.prodMk continuous_const))
  have hclosed : IsClosed {z : H × H | ⟪z.1,df⟫_ℝ+⟪z.2,f⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  have hsub : (coreGraph : Set (H × H)) ⊆
      {z : H × H | ⟪z.1,df⟫_ℝ+⟪z.2,f⟫_ℝ = 0} := by
    rintro _ ⟨b,rfl⟩
    exact hf b
  exact closure_minimal hsub hclosed hw

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

theorem schrodinger_first_weak (u : (schrodinger V C hV hC).domain) :
    WeakDerivative (u:H) (d (graphOfDomain V C hV hC u)) := by
  have h := closedGraph_weak (graphPair_mem (graphOfDomain V C hV hC u))
  rwa [← j_eq,← d_eq,graphOfDomain_val] at h

theorem schrodinger_second_weak (u : (schrodinger V C hV hC).domain) :
    WeakDerivative (d (graphOfDomain V C hV hC u))
      (multiplier V C hV hC (u:H)-schrodinger V C hV hC u) := by
  intro b
  rw [inner_sub_right,real_inner_comm (multiplier V C hV hC (u:H)) b.pair.1,
    ← multiplier_symm V C hV hC (u:H) b.pair.1,
    real_inner_comm (schrodinger V C hV hC u) b.pair.1,
    real_inner_comm (d (graphOfDomain V C hV hC u)) b.pair.2]
  have h := schrodinger_weak_expression V C hV hC u b
  linarith

theorem schrodinger_member_of_two_derivatives (f df ddf : H)
    (hfd : (f,df) ∈ closedGraph) (hdd : WeakDerivative df ddf) :
    ∃ h : f ∈ (schrodinger V C hV hC).domain,
      schrodinger V C hV hC ⟨f,h⟩ = -ddf+multiplier V C hV hC f := by
  let z := graphLift (f,df) hfd
  let rhs := -ddf+multiplier V C hV hC f+(C+1) • f
  have hzj : j z = f := by rw [j_eq,graphPair_lift]
  have hzd : d z = df := by rw [d_eq,graphPair_lift]
  have hz : z = solveGraph V C hV hC rhs := by
    apply solveGraph_unique
    intro w
    have h := weakDerivative_all_graph hdd (graphPair_mem w)
    rw [← j_eq,← d_eq] at h
    rw [shiftedB_apply,formB_apply]
    unfold bilinear
    rw [← j_eq,← d_eq,← j_eq,← d_eq,hzj,hzd]
    unfold rhs
    rw [inner_add_left,inner_add_left,inner_neg_left,real_inner_smul_left,
      ← multiplier_symm V C hV hC f (j w)]
    rw [real_inner_comm ddf (j w),real_inner_comm df (d w)] at h
    linarith
  have hres : resolvent V C hV hC rhs = f := by
    change j (solveGraph V C hV hC rhs) = f
    rw [← hz,hzj]
  let hu : f ∈ (schrodinger V C hV hC).domain := ⟨rhs,hres⟩
  refine ⟨hu,?_⟩
  have hsub : (⟨f,hu⟩ : (schrodinger V C hV hC).domain) =
      resolventDomain V C hV hC rhs := Subtype.ext hres.symm
  rw [hsub,schrodinger_resolvent,hres]
  unfold rhs
  rw [add_sub_cancel_right]

theorem schrodinger_domain_iff_two_derivatives (f : H) :
    f ∈ (schrodinger V C hV hC).domain ↔
      ∃ df ddf : H, (f,df) ∈ closedGraph ∧ WeakDerivative df ddf := by
  constructor
  · intro hf
    let u : (schrodinger V C hV hC).domain := ⟨f,hf⟩
    refine ⟨d (graphOfDomain V C hV hC u),
      multiplier V C hV hC f-schrodinger V C hV hC u, ?_,
      schrodinger_second_weak V C hV hC u⟩
    have hz := graphPair_mem (graphOfDomain V C hV hC u)
    change (j _,d _) ∈ closedGraph at hz
    rwa [graphOfDomain_val] at hz
  · rintro ⟨df,ddf,hfd,hdd⟩
    exact (schrodinger_member_of_two_derivatives V C hV hC f df ddf hfd hdd).choose

theorem schrodinger_compact_C2 (a b : CoreTest) (hab : a.df = b.f) :
    ∃ h : a.pair.1 ∈ (schrodinger V C hV hC).domain,
      schrodinger V C hV hC ⟨a.pair.1,h⟩ =
        -b.pair.2+multiplier V C hV hC a.pair.1 := by
  apply schrodinger_member_of_two_derivatives V C hV hC a.pair.1 a.pair.2 b.pair.2 (pair_mem_closed a)
  have h := closedGraph_weak (pair_mem_closed b)
  have he : a.pair.2 = b.pair.1 := by
    unfold CoreTest.pair
    apply Lp.ext
    filter_upwards [testLp_ae a.df a.dcont a.dsupp,testLp_ae b.f b.cont b.supp] with x h1 h2
    rw [h1,h2,hab]
  rwa [he]

end M15.ClosedForm
