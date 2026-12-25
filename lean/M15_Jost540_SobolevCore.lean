import M15_Jost540_PotentialBound
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Projection

/-! The L² derivative graph of compact C¹ test functions and its closed extension.
Uniqueness is proved using the distributional fundamental lemma, not assumed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ContDiff
namespace M15.ClosedForm

abbrev Hilbert := Lp ℝ 2 (volume : Measure ℝ)

structure CoreTest where
  f : ℝ → ℝ
  df : ℝ → ℝ
  deriv : ∀ x, HasDerivAt f (df x) x
  dcont : Continuous df
  supp : HasCompactSupport f
  dsupp : HasCompactSupport df

theorem CoreTest.cont (a : CoreTest) : Continuous a.f :=
  continuous_iff_continuousAt.mpr fun x => (a.deriv x).continuousAt

def testLp (f : ℝ → ℝ) (hc : Continuous f) (hs : HasCompactSupport f) : Hilbert :=
  (hc.memLp_of_hasCompactSupport hs).toLp f

theorem testLp_ae (f : ℝ → ℝ) (hc : Continuous f) (hs : HasCompactSupport f) :
    testLp f hc hs =ᵐ[volume] f :=
  (hc.memLp_of_hasCompactSupport hs).coeFn_toLp

def CoreTest.pair (a : CoreTest) : Hilbert × Hilbert :=
  (testLp a.f a.cont a.supp, testLp a.df a.dcont a.dsupp)

def CoreTest.zero : CoreTest where
  f := 0
  df := 0
  deriv := fun x => hasDerivAt_const x (0:ℝ)
  dcont := continuous_const
  supp := HasCompactSupport.zero
  dsupp := HasCompactSupport.zero

def CoreTest.add (a b : CoreTest) : CoreTest where
  f := a.f+b.f
  df := a.df+b.df
  deriv := fun x => (a.deriv x).add (b.deriv x)
  dcont := a.dcont.add b.dcont
  supp := a.supp.add b.supp
  dsupp := a.dsupp.add b.dsupp

def CoreTest.smul (c : ℝ) (a : CoreTest) : CoreTest where
  f := c • a.f
  df := c • a.df
  deriv := fun x => (a.deriv x).const_smul c
  dcont := a.dcont.const_smul c
  supp := a.supp.smul_left
  dsupp := a.dsupp.smul_left

theorem testLp_zero : testLp (0 : ℝ → ℝ) continuous_const HasCompactSupport.zero = 0 := by
  apply Lp.ext
  exact (testLp_ae _ _ _).trans (Lp.coeFn_zero _ _ _).symm

theorem testLp_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    testLp (f+g) (hf.add hg) (hfs.add hgs) = testLp f hf hfs + testLp g hg hgs := by
  exact MemLp.toLp_add _ _

theorem testLp_smul (c : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hfs : HasCompactSupport f) :
    testLp (c • f) (hf.const_smul c) hfs.smul_left = c • testLp f hf hfs := by
  exact MemLp.toLp_const_smul c _

theorem CoreTest.pair_zero : CoreTest.zero.pair = 0 := by
  apply Prod.ext <;> exact testLp_zero

theorem CoreTest.pair_add (a b : CoreTest) : (a.add b).pair = a.pair+b.pair := by
  apply Prod.ext
  · exact testLp_add a.f b.f a.cont b.cont a.supp b.supp
  · exact testLp_add a.df b.df a.dcont b.dcont a.dsupp b.dsupp

theorem CoreTest.pair_smul (c : ℝ) (a : CoreTest) : (a.smul c).pair = c • a.pair := by
  apply Prod.ext
  · exact testLp_smul c a.f a.cont a.supp
  · exact testLp_smul c a.df a.dcont a.dsupp

def coreGraph : Submodule ℝ (Hilbert × Hilbert) where
  carrier := range CoreTest.pair
  zero_mem' := ⟨CoreTest.zero, CoreTest.pair_zero⟩
  add_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a.add b,CoreTest.pair_add a b⟩
  smul_mem' := by
    rintro c x ⟨a,rfl⟩
    exact ⟨a.smul c,CoreTest.pair_smul c a⟩

def closedGraph : Submodule ℝ (Hilbert × Hilbert) := coreGraph.topologicalClosure

theorem pair_mem_core (a : CoreTest) : a.pair ∈ coreGraph := ⟨a,rfl⟩

theorem pair_mem_closed (a : CoreTest) : a.pair ∈ closedGraph :=
  coreGraph.le_topologicalClosure (pair_mem_core a)

theorem closedGraph_isClosed : IsClosed (closedGraph : Set (Hilbert × Hilbert)) :=
  coreGraph.isClosed_topologicalClosure

instance : CompleteSpace closedGraph :=
  Submodule.topologicalClosure.completeSpace coreGraph

theorem inner_test (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (has : HasCompactSupport a) (hbs : HasCompactSupport b) :
    ⟪testLp a ha has,testLp b hb hbs⟫_ℝ = ∫ x, a x*b x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testLp_ae a ha has,testLp_ae b hb hbs] with x h1 h2
  simp only [RCLike.inner_apply',RCLike.conj_to_real]
  rw [h1,h2]

theorem inner_test_left (a : ℝ → ℝ) (ha : Continuous a)
    (has : HasCompactSupport a) (b : Hilbert) :
    ⟪testLp a ha has,b⟫_ℝ = ∫ x, a x * b x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testLp_ae a ha has] with x h
  simp only [RCLike.inner_apply',RCLike.conj_to_real]
  rw [h]

theorem core_integration_by_parts (a b : CoreTest) :
    ⟪b.pair.1,a.pair.2⟫_ℝ + ⟪b.pair.2,a.pair.1⟫_ℝ = 0 := by
  unfold CoreTest.pair
  simp only [inner_test]
  have H := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable b.deriv a.deriv
    ((b.cont.mul a.dcont).integrable_of_hasCompactSupport (b.supp.mul_right))
    ((b.dcont.mul a.cont).integrable_of_hasCompactSupport (b.dsupp.mul_right))
    ((b.cont.mul a.cont).integrable_of_hasCompactSupport (b.supp.mul_right))
  change (∫ x, b.f x*a.df x) = - ∫ x, b.df x*a.f x at H
  linarith

def weakFunctional (b : CoreTest) : Hilbert × Hilbert →L[ℝ] ℝ :=
  (innerSL ℝ b.pair.1).comp (ContinuousLinearMap.snd ℝ Hilbert Hilbert) +
  (innerSL ℝ b.pair.2).comp (ContinuousLinearMap.fst ℝ Hilbert Hilbert)

theorem weakFunctional_apply (b : CoreTest) (z : Hilbert × Hilbert) :
    weakFunctional b z = ⟪b.pair.1,z.2⟫_ℝ + ⟪b.pair.2,z.1⟫_ℝ := rfl

theorem core_weak_zero (b : CoreTest) {z : Hilbert × Hilbert} (hz : z ∈ coreGraph) :
    weakFunctional b z = 0 := by
  obtain ⟨a,rfl⟩ := hz
  rw [weakFunctional_apply]
  exact core_integration_by_parts a b

theorem closed_weak_zero (b : CoreTest) {z : Hilbert × Hilbert} (hz : z ∈ closedGraph) :
    weakFunctional b z = 0 := by
  have hs : coreGraph ≤ LinearMap.ker (weakFunctional b) :=
    fun _ hz => core_weak_zero b hz
  exact coreGraph.topologicalClosure_minimal hs (ContinuousLinearMap.isClosed_ker (weakFunctional b)) hz

def smoothTest (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) : CoreTest where
  f := g
  df := deriv g
  deriv := fun x => (hg.differentiable (by simp) x).hasDerivAt
  dcont := hg.continuous_deriv (by simp)
  supp := hgs
  dsupp := hgs.deriv

theorem annihilate_tests_eq_zero (a : Hilbert)
    (ha : ∀ b : CoreTest, ⟪b.pair.1,a⟫_ℝ = 0) : a = 0 := by
  apply Lp.ext
  have ha0 : ∀ᵐ x ∂volume, a x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp a).locallyIntegrable (by norm_num)) ?_
  · filter_upwards [ha0, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx h0
    exact hx.trans h0.symm
  ·
    intro g hg hgs
    have hh := ha (smoothTest g hg hgs)
    change ⟪testLp g hg.continuous hgs,a⟫_ℝ = 0 at hh
    simpa only [inner_test_left,smul_eq_mul] using hh

theorem closedGraph_vertical_zero {a : Hilbert} (ha : (0,a) ∈ closedGraph) : a = 0 := by
  apply annihilate_tests_eq_zero
  intro b
  have h := closed_weak_zero b ha
  simpa [weakFunctional_apply] using h

theorem closedGraph_derivative_unique {f d e : Hilbert}
    (hd : (f,d) ∈ closedGraph) (he : (f,e) ∈ closedGraph) : d = e := by
  have h := closedGraph.sub_mem hd he
  change (f-f,d-e) ∈ closedGraph at h
  rw [sub_self] at h
  exact sub_eq_zero.mp (closedGraph_vertical_zero h)

theorem closedGraph_fst_injective : Function.Injective (fun z : closedGraph => z.1.1) := by
  intro a b hab
  apply Subtype.ext
  apply Prod.ext hab
  change a.1.1 = b.1.1 at hab
  have h : (b.1.1,b.1.2) ∈ closedGraph := b.property
  rw [← hab] at h
  exact closedGraph_derivative_unique a.property h

end M15.ClosedForm
