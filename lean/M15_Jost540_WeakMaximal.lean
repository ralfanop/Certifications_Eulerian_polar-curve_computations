import M15_Jost540_EulerianOperators
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-! The compact-test derivative graph is maximal on the whole real line.
A bounded convolution of a weak exponential eigenfunction vanishes.
Orthogonal decomposition then identifies the closure with the weak H¹ graph. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace M15.ClosedForm

def CoreTest.reflectTranslate (b : CoreTest) (s : ℝ) : CoreTest where
  f := fun x => b.f (s-x)
  df := fun x => -b.df (s-x)
  deriv := fun x => by
    convert (b.deriv (s-x)).comp x ((hasDerivAt_const x s).sub (hasDerivAt_id x)) using 1;
      simp [Function.comp_def]
  dcont := (b.dcont.comp (continuous_const.sub continuous_id)).neg
  supp := by
    simpa [Function.comp_def,sub_eq_add_neg,add_comm] using
      b.supp.comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addRight s))
  dsupp := by
    have h := b.dsupp.comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addRight s))
    have hh : HasCompactSupport (fun x => b.df (s-x)) := by
      simpa [Function.comp_def,sub_eq_add_neg,add_comm] using h
    unfold HasCompactSupport tsupport at *
    rw [show Function.support (fun x => -b.df (s-x)) =
      Function.support (fun x => b.df (s-x)) by ext x; simp [Function.mem_support]]
    exact hh

theorem CoreTest.contDiff_one (b : CoreTest) : ContDiff ℝ 1 b.f := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (b.deriv x).differentiableAt, by
    have h : _root_.deriv b.f = b.df := funext fun x => (b.deriv x).deriv
    rw [h]
    exact b.dcont⟩

def smoothPairing (f : H) (b : CoreTest) : ℝ → ℝ :=
  MeasureTheory.convolution (f : ℝ → ℝ) b.f (ContinuousLinearMap.mul ℝ ℝ) volume

theorem smoothPairing_apply (f : H) (b : CoreTest) (s : ℝ) :
    smoothPairing f b s = ⟪(b.reflectTranslate s).pair.1,f⟫_ℝ := by
  rw [smoothPairing,convolution_def]
  change (∫ x, f x*b.f (s-x)) = ⟪(b.reflectTranslate s).pair.1,f⟫_ℝ
  rw [CoreTest.pair,inner_test_left]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_comm _ _

theorem smoothPairing_deriv (f : H) (b : CoreTest) (s : ℝ) :
    HasDerivAt (smoothPairing f b) (∫ x, f x*b.df (s-x)) s := by
  have hh := b.supp.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    ((Lp.memLp f).locallyIntegrable (by norm_num)) b.contDiff_one s
  have he : deriv b.f = b.df := funext fun x => (b.deriv x).deriv
  rw [he,convolution_def] at hh
  exact hh

theorem reflectTranslate_norm (b : CoreTest) (s : ℝ) :
    ‖(b.reflectTranslate s).pair.1‖ = ‖b.pair.1‖ := by
  have h : ‖(b.reflectTranslate s).pair.1‖^2 = ‖b.pair.1‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [CoreTest.pair,inner_test]
    exact integral_sub_left_eq_self (fun x => b.f x*b.f x) volume s
  nlinarith [norm_nonneg (b.reflectTranslate s).pair.1,norm_nonneg b.pair.1]

theorem smoothPairing_bound (f : H) (b : CoreTest) (s : ℝ) :
    |smoothPairing f b s| ≤ ‖b.pair.1‖*‖f‖ := by
  rw [smoothPairing_apply,← Real.norm_eq_abs,← reflectTranslate_norm b s]
  exact norm_inner_le_norm _ _

theorem smoothPairing_weak_deriv (f df : H) (h : WeakDerivative f df)
    (b : CoreTest) (s : ℝ) :
    HasDerivAt (smoothPairing f b) (smoothPairing df b s) s := by
  have hh := smoothPairing_deriv f b s
  have hw := h (b.reflectTranslate s)
  rw [← smoothPairing_apply df b s] at hw
  have he : ⟪(b.reflectTranslate s).pair.2,f⟫_ℝ = -(∫ x, f x*b.df (s-x)) := by
    rw [CoreTest.pair,inner_test_left,← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by change -b.df (s-x)*f x = -(f x*b.df (s-x)); ring
  rw [he] at hw
  convert hh using 1
  linarith

theorem smoothPairing_smul (c : ℝ) (f : H) (b : CoreTest) (s : ℝ) :
    smoothPairing (c • f) b s = c*smoothPairing f b s := by
  simp [smoothPairing_apply,real_inner_smul_right]

theorem bounded_exp_eigen_zero (F : ℝ → ℝ) (c M : ℝ) (hc : c ≠ 0)
    (hd : ∀ x, HasDerivAt F (c*F x) x) (hb : ∀ x, |F x| ≤ M) :
    ∀ x, F x = 0 := by
  let G := fun x => Real.exp (-c*x)*F x
  have hG (x : ℝ) : HasDerivAt G 0 x := by
    have h := ((Real.hasDerivAt_exp (-c*x)).comp x
      ((hasDerivAt_id x).const_mul (-c))).mul (hd x)
    convert h using 1; simp [G,Function.comp_def]; ring
  have he (x : ℝ) : G x = G 0 :=
    is_const_of_deriv_eq_zero (fun x => (hG x).differentiableAt)
      (fun x => (hG x).deriv) x 0
  have hform (x : ℝ) : F x = Real.exp (c*x)*F 0 := by
    have h := he x
    change Real.exp (-c*x)*F x = Real.exp (-c*0)*F 0 at h
    rw [mul_zero,Real.exp_zero,one_mul,neg_mul,Real.exp_neg] at h
    calc
      F x = Real.exp (c*x)*((Real.exp (c*x))⁻¹*F x) := by
        rw [← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]
      _ = _ := by rw [h]
  have h0 : F 0 = 0 := by
    by_contra hn
    have hp : 0 < |F 0| := abs_pos.mpr hn
    obtain ⟨t,ht⟩ : ∃ t : ℝ, M/|F 0| < Real.exp t :=
      (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop _)).exists
    have hk := hb (t/c)
    rw [hform,abs_mul,abs_of_pos (Real.exp_pos _),mul_div_cancel₀] at hk
    · exact (not_lt_of_ge hk) ((div_lt_iff₀ hp).mp ht)
    · exact hc
  intro x
  simp [hform x,h0]

theorem weak_exponential_eigen_zero (f : H) (c : ℝ) (hc : c ≠ 0)
    (h : WeakDerivative f (c • f)) : f = 0 := by
  apply annihilate_tests_eq_zero
  intro b
  let a := b.reflectTranslate 0
  have hz := bounded_exp_eigen_zero (smoothPairing f a) c
    (‖a.pair.1‖*‖f‖) hc
    (fun s => by simpa only [smoothPairing_smul] using smoothPairing_weak_deriv f (c • f) h a s)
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

theorem weakDerivative_add {f g df dg : H} (hf : WeakDerivative f df)
    (hg : WeakDerivative g dg) : WeakDerivative (f+g) (df+dg) := by
  intro b
  simp only [inner_add_right]
  linarith [hf b,hg b]

theorem weakDerivative_sub {f g df dg : H} (hf : WeakDerivative f df)
    (hg : WeakDerivative g dg) : WeakDerivative (f-g) (df-dg) := by
  intro b
  simp only [inner_sub_right]
  linarith [hf b,hg b]

theorem weakDerivative_smul {f df : H} (hf : WeakDerivative f df) (c : ℝ) :
    WeakDerivative (c • f) (c • df) := by
  intro b
  simp only [real_inner_smul_right]
  linear_combination c * hf b

theorem weakDerivative_swap_zero {a b : H} (ha : WeakDerivative a b)
    (hb : WeakDerivative b a) : a = 0 ∧ b = 0 := by
  have hp := weakDerivative_add ha hb
  have hm := weakDerivative_sub ha hb
  have hp' : WeakDerivative (a+b) ((1:ℝ) • (a+b)) := by
    simpa [add_comm] using hp
  have hm' : WeakDerivative (a-b) ((-1:ℝ) • (a-b)) := by
    rw [neg_one_smul,neg_sub]
    exact hm
  have he := weak_exponential_eigen_zero (a+b) 1 one_ne_zero hp'
  have he' := weak_exponential_eigen_zero (a-b) (-1) (by norm_num) hm'
  have hab : a = b := sub_eq_zero.mp he'
  have ha0 : a = 0 := by
    rw [← hab] at he
    have h2 : (2:ℝ) • a = 0 := by simpa [two_smul] using he
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨ha0,hab ▸ ha0⟩

theorem hilbertGraph_orthogonal_weak (z : HProd) (hz : z ∈ hilbertGraphᗮ) :
    WeakDerivative (forgetProd z).2 (forgetProd z).1 := by
  intro b
  have h := (hilbertGraph.mem_orthogonal z).mp hz
    ((graphLift b.pair (pair_mem_closed b) : hilbertGraph) : HProd)
    (graphLift b.pair (pair_mem_closed b)).property
  rw [WithLp.prod_inner_apply] at h
  exact h

theorem weak_mem_closedGraph {f df : H} (h : WeakDerivative f df) :
    (f,df) ∈ closedGraph := by
  let z := forgetProd.symm (f,df)
  let p := hilbertGraph.orthogonalProjection z
  let w := z-(p:HProd)
  have hw : w ∈ hilbertGraphᗮ := Submodule.sub_orthogonalProjection_mem_orthogonal z
  have hp := closedGraph_weak (graphPair_mem p)
  have hz : WeakDerivative (forgetProd z).1 (forgetProd z).2 := by simpa [z] using h
  have hwp : WeakDerivative (forgetProd w).1 (forgetProd w).2 := by
    simp only [w,map_sub,Prod.fst_sub,Prod.snd_sub]
    exact weakDerivative_sub hz hp
  have hh := weakDerivative_swap_zero hwp (hilbertGraph_orthogonal_weak w hw)
  have hw0 : w = 0 := by
    apply forgetProd.injective
    rw [map_zero]
    exact Prod.ext hh.1 hh.2
  have hzp : z = (p:HProd) := sub_eq_zero.mp hw0
  have hzmem : z ∈ hilbertGraph := hzp.symm ▸ p.property
  have hzz : forgetProd z ∈ closedGraph := hzmem
  simpa [z] using hzz

theorem closedGraph_iff_weak (f df : H) :
    (f,df) ∈ closedGraph ↔ WeakDerivative f df :=
  ⟨closedGraph_weak,weak_mem_closedGraph⟩

theorem weak_first_domain_iff (f : H) :
    f ∈ formDomain ↔ ∃ df : H, WeakDerivative f df := by
  constructor
  · intro hf
    obtain ⟨df,hdf,_⟩ := form_domain_has_unique_derivative f hf
    exact ⟨df,closedGraph_weak hdf⟩
  · rintro ⟨df,hdf⟩
    exact ⟨(f,df),weak_mem_closedGraph hdf,rfl⟩

theorem weak_second_domain_iff (f : H) :
    f ∈ secondDerivativeDomain ↔
      ∃ df ddf : H, WeakDerivative f df ∧ WeakDerivative df ddf := by
  unfold secondDerivativeDomain
  simp only [Set.mem_setOf_eq,closedGraph_iff_weak]

theorem schrodinger_maximal_weak_domain (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V)
    (hC : ∀ x, |V x| ≤ C) (f : H) :
    f ∈ (schrodinger V C hV hC).domain ↔
      ∃ df ddf : H, WeakDerivative f df ∧ WeakDerivative df ddf := by
  rw [schrodinger_domain_iff_two_derivatives]
  simp only [closedGraph_iff_weak]

end M15.ClosedForm
