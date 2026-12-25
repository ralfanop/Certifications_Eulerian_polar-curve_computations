import M15_Jost540_WeakMaximal

/-! The maximal weak derivative tested by C∞ compactly supported functions
is exactly the graph closure of compact C¹ derivatives. This identifies
the conventional distributional Sobolev spaces, without a regularity assumption. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace M15.ClosedForm

def SmoothWeakDerivative (f df : H) : Prop :=
  ∀ b : CoreTest, ContDiff ℝ ∞ b.f →
    ⟪b.pair.1,df⟫_ℝ + ⟪b.pair.2,f⟫_ℝ = 0

theorem weak_to_smooth {f df : H} (hf : WeakDerivative f df) :
    SmoothWeakDerivative f df := fun b _ => hf b

theorem CoreTest.reflectTranslate_smooth (b : CoreTest) (s : ℝ) (h : ContDiff ℝ ∞ b.f) :
    ContDiff ℝ ∞ (b.reflectTranslate s).f :=
  h.comp (contDiff_const.sub contDiff_id)

theorem smooth_weak_pairing_deriv (f df : H) (h : SmoothWeakDerivative f df)
    (b : CoreTest) (hb : ContDiff ℝ ∞ b.f) (s : ℝ) :
    HasDerivAt (smoothPairing f b) (smoothPairing df b s) s := by
  have hh := smoothPairing_deriv f b s
  have hw := h (b.reflectTranslate s) (b.reflectTranslate_smooth s hb)
  rw [← smoothPairing_apply df b s] at hw
  have he : ⟪(b.reflectTranslate s).pair.2,f⟫_ℝ = -(∫ x, f x*b.df (s-x)) := by
    rw [CoreTest.pair,inner_test_left,← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by change -b.df (s-x)*f x = -(f x*b.df (s-x)); ring
  rw [he] at hw
  convert hh using 1
  linarith

theorem annihilate_smooth_tests_eq_zero (a : H)
    (ha : ∀ b : CoreTest, ContDiff ℝ ∞ b.f → ⟪b.pair.1,a⟫_ℝ = 0) : a = 0 := by
  apply Lp.ext
  have ha0 : ∀ᵐ x ∂volume, a x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp a).locallyIntegrable (by norm_num)) ?_
  · filter_upwards [ha0, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx h0
    exact hx.trans h0.symm
  · intro g hg hgs
    have hh := ha (smoothTest g hg hgs) hg
    change ⟪testLp g hg.continuous hgs,a⟫_ℝ = 0 at hh
    simpa only [inner_test_left,smul_eq_mul] using hh

theorem smooth_weak_exponential_eigen_zero (f : H) (c : ℝ) (hc : c ≠ 0)
    (h : SmoothWeakDerivative f (c • f)) : f = 0 := by
  apply annihilate_smooth_tests_eq_zero
  intro b hb
  let a := b.reflectTranslate 0
  have ha : ContDiff ℝ ∞ a.f := b.reflectTranslate_smooth 0 hb
  have hz := bounded_exp_eigen_zero (smoothPairing f a) c
    (‖a.pair.1‖*‖f‖) hc
    (fun s => by simpa only [smoothPairing_smul] using
      smooth_weak_pairing_deriv f (c • f) h a ha s)
    (smoothPairing_bound f a) 0
  rw [smoothPairing_apply] at hz
  have hpair : (a.reflectTranslate 0).pair.1 = b.pair.1 := by
    apply Lp.ext
    unfold CoreTest.pair
    filter_upwards [testLp_ae (a.reflectTranslate 0).f (a.reflectTranslate 0).cont
      (a.reflectTranslate 0).supp,testLp_ae b.f b.cont b.supp] with x hx hy
    rw [hx,hy]
    change b.f (0-(0-x)) = b.f x
    simp
  rwa [hpair] at hz

theorem smoothWeak_add {f g df dg : H} (hf : SmoothWeakDerivative f df)
    (hg : SmoothWeakDerivative g dg) : SmoothWeakDerivative (f+g) (df+dg) := by
  intro b hb
  simp only [inner_add_right]
  linarith [hf b hb,hg b hb]

theorem smoothWeak_sub {f g df dg : H} (hf : SmoothWeakDerivative f df)
    (hg : SmoothWeakDerivative g dg) : SmoothWeakDerivative (f-g) (df-dg) := by
  intro b hb
  simp only [inner_sub_right]
  linarith [hf b hb,hg b hb]

theorem smoothWeak_swap_zero {a b : H} (ha : SmoothWeakDerivative a b)
    (hb : SmoothWeakDerivative b a) : a = 0 ∧ b = 0 := by
  have hp := smoothWeak_add ha hb
  have hm := smoothWeak_sub ha hb
  have hp' : SmoothWeakDerivative (a+b) ((1:ℝ) • (a+b)) := by
    simpa [add_comm] using hp
  have hm' : SmoothWeakDerivative (a-b) ((-1:ℝ) • (a-b)) := by
    rw [neg_one_smul,neg_sub]
    exact hm
  have he := smooth_weak_exponential_eigen_zero (a+b) 1 one_ne_zero hp'
  have he' := smooth_weak_exponential_eigen_zero (a-b) (-1) (by norm_num) hm'
  have hab : a = b := sub_eq_zero.mp he'
  have ha0 : a = 0 := by
    rw [← hab] at he
    have h2 : (2:ℝ) • a = 0 := by simpa [two_smul] using he
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨ha0,hab ▸ ha0⟩

theorem smooth_weak_mem_closedGraph {f df : H} (h : SmoothWeakDerivative f df) :
    (f,df) ∈ closedGraph := by
  let z := forgetProd.symm (f,df)
  let p := hilbertGraph.orthogonalProjection z
  let w := z-(p:HProd)
  have hw : w ∈ hilbertGraphᗮ := Submodule.sub_orthogonalProjection_mem_orthogonal z
  have hp := weak_to_smooth (closedGraph_weak (graphPair_mem p))
  have hz : SmoothWeakDerivative (forgetProd z).1 (forgetProd z).2 := by
    simpa [z] using h
  have hwp : SmoothWeakDerivative (forgetProd w).1 (forgetProd w).2 := by
    simp only [w,map_sub,Prod.fst_sub,Prod.snd_sub]
    exact smoothWeak_sub hz hp
  have hh := smoothWeak_swap_zero hwp
    (weak_to_smooth (hilbertGraph_orthogonal_weak w hw))
  have hw0 : w = 0 := by
    apply forgetProd.injective
    rw [map_zero]
    exact Prod.ext hh.1 hh.2
  have hzp : z = (p:HProd) := sub_eq_zero.mp hw0
  have hzmem : z ∈ hilbertGraph := hzp.symm ▸ p.property
  have hzz : forgetProd z ∈ closedGraph := hzmem
  simpa [z] using hzz

theorem weak_iff_smooth (f df : H) :
    WeakDerivative f df ↔ SmoothWeakDerivative f df :=
  ⟨weak_to_smooth,fun h => closedGraph_weak (smooth_weak_mem_closedGraph h)⟩

theorem closedGraph_iff_smooth (f df : H) :
    (f,df) ∈ closedGraph ↔ SmoothWeakDerivative f df :=
  (closedGraph_iff_weak f df).trans (weak_iff_smooth f df)

theorem smooth_weak_iff_integrals (f df : H) :
    SmoothWeakDerivative f df ↔ ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, g x*df x) + (∫ x, deriv g x*f x) = 0 := by
  constructor
  · intro h g hg hs
    have hh := h (smoothTest g hg hs) hg
    simpa only [smoothTest,CoreTest.pair,inner_test_left] using hh
  · intro h b hb
    have he : deriv b.f = b.df := funext fun x => (b.deriv x).deriv
    have hh := h b.f hb b.supp
    rw [he] at hh
    simpa only [CoreTest.pair,inner_test_left] using hh

end M15.ClosedForm
