import M15_Jost540_ComplexOperator
import M15_Jost540_SmoothWeak

/-! Conventional distributional H², tested against smooth compact functions.
The complex weak derivative admits the literal integral formulation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace M15.ClosedForm

theorem complex_real_test_inner (g : ℝ → ℝ) (hg : Continuous g)
    (hs : HasCompactSupport g) (f : HC) :
    ⟪ofRealL (testLp g hg hs),f⟫_ℂ = ∫ x, (g x : ℂ)*f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ofRealL_ae (testLp g hg hs),testLp_ae g hg hs] with x h1 h2
  rw [h1,h2,RCLike.inner_apply']
  simp

theorem complex_real_test_integrable (g : ℝ → ℝ) (hg : Continuous g)
    (hs : HasCompactSupport g) (f : HC) :
    Integrable (fun x => (g x : ℂ)*f x) volume := by
  apply (L2.integrable_inner (𝕜 := ℂ) (ofRealL (testLp g hg hs)) f).congr
  filter_upwards [ofRealL_ae (testLp g hg hs),testLp_ae g hg hs] with x h1 h2
  rw [h1,h2,RCLike.inner_apply']
  simp

theorem weakDerivativeC_iff_smooth_tests (f df : HC) :
    WeakDerivativeC f df ↔ ∀ b : CoreTest, ContDiff ℝ ∞ b.f →
      ⟪ofRealL b.pair.1,df⟫_ℂ + ⟪ofRealL b.pair.2,f⟫_ℂ = 0 := by
  constructor
  · intro h b _
    exact h b
  · intro h
    rw [weakDerivativeC_iff,weak_iff_smooth,weak_iff_smooth]
    constructor
    · intro b hb
      have h' := congrArg Complex.re (h b hb)
      simpa [Complex.add_re,inner_re_split,reL_ofReal,imL_ofReal] using h'
    · intro b hb
      have h' := congrArg Complex.im (h b hb)
      simpa [Complex.add_im,inner_im_split,reL_ofReal,imL_ofReal] using h'

theorem weakDerivativeC_iff_smooth_real_integrals (f df : HC) :
    WeakDerivativeC f df ↔ ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, (g x : ℂ)*df x) + (∫ x, ((deriv g x : ℝ) : ℂ)*f x) = 0 := by
  rw [weakDerivativeC_iff_smooth_tests]
  constructor
  · intro h g hg hs
    have hh := h (smoothTest g hg hs) hg
    simpa only [smoothTest,CoreTest.pair,complex_real_test_inner] using hh
  · intro h b hb
    have he : deriv b.f = b.df := funext fun x => (b.deriv x).deriv
    have hh := h b.f hb b.supp
    rw [he] at hh
    simpa only [CoreTest.pair,complex_real_test_inner] using hh

theorem smooth_complex_re (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => (g x).re) := Complex.reCLM.contDiff.comp hg
theorem smooth_complex_im (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => (g x).im) := Complex.imCLM.contDiff.comp hg

theorem smooth_complex_re_support (g : ℝ → ℂ) (hs : HasCompactSupport g) :
    HasCompactSupport (fun x => (g x).re) := hs.comp_left Complex.zero_re
theorem smooth_complex_im_support (g : ℝ → ℂ) (hs : HasCompactSupport g) :
    HasCompactSupport (fun x => (g x).im) := hs.comp_left Complex.zero_im

theorem deriv_re_test (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    deriv (fun y => (g y).re) x = (deriv g x).re := by
  have h := (hasDerivAt_const x Complex.reCLM).clm_apply
    ((hg.differentiable (by simp) x).hasDerivAt)
  simpa using h.deriv

theorem deriv_im_test (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    deriv (fun y => (g y).im) x = (deriv g x).im := by
  have h := (hasDerivAt_const x Complex.imCLM).clm_apply
    ((hg.differentiable (by simp) x).hasDerivAt)
  simpa using h.deriv

theorem complex_test_integral_split (g : ℝ → ℂ) (hg : Continuous g)
    (hs : HasCompactSupport g) (f : HC) :
    (∫ x, g x*f x) =
      (∫ x, ((g x).re : ℂ)*f x) + Complex.I*(∫ x, ((g x).im : ℂ)*f x) := by
  have hr := complex_real_test_integrable _ (Complex.reCLM.continuous.comp hg)
    (smooth_complex_re_support g hs) f
  have hi := complex_real_test_integrable _ (Complex.imCLM.continuous.comp hg)
    (smooth_complex_im_support g hs) f
  change Integrable (fun x => ((g x).re:ℂ)*f x) volume at hr
  change Integrable (fun x => ((g x).im:ℂ)*f x) volume at hi
  rw [← integral_const_mul,← integral_add hr (hi.const_mul Complex.I)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change g x*f x = ((g x).re:ℂ)*f x + Complex.I*(((g x).im:ℂ)*f x)
    conv_lhs => rw [← Complex.re_add_im (g x)]
    ring

theorem weakDerivativeC_iff_distribution (f df : HC) :
    WeakDerivativeC f df ↔ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, g x*df x) + (∫ x, deriv g x*f x) = 0 := by
  rw [weakDerivativeC_iff_smooth_real_integrals]
  constructor
  · intro h g hg hs
    have hr := h _ (smooth_complex_re g hg) (smooth_complex_re_support g hs)
    have hi := h _ (smooth_complex_im g hg) (smooth_complex_im_support g hs)
    simp only [deriv_re_test g hg,deriv_im_test g hg] at hr hi
    rw [complex_test_integral_split g hg.continuous hs,
      complex_test_integral_split (deriv g) (hg.continuous_deriv (by simp)) hs.deriv]
    linear_combination hr + Complex.I * hi
  · intro h g hg hs
    let G := fun x => (g x : ℂ)
    have hg' : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
    have hs' : HasCompactSupport G := hs.comp_left Complex.ofReal_zero
    have h' := h G hg' hs'
    have hd (x : ℝ) : deriv G x = ((deriv g x : ℝ) : ℂ) := by
      have hh := (hasDerivAt_const x Complex.ofRealCLM).clm_apply
        ((hg.differentiable (by simp) x).hasDerivAt)
      simpa [G] using hh.deriv
    simp only [hd,G] at h'
    exact h'

theorem schrodingerC_distribution_domain (V : ℝ → ℝ) (C : ℝ)
    (hV : Continuous V) (hC : ∀ x, |V x| ≤ C) (f : HC) :
    f ∈ (schrodingerC V C hV hC).domain ↔
    ∃ df ddf : HC,
      (∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∫ x, g x*df x) + (∫ x, deriv g x*f x) = 0) ∧
      (∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∫ x, g x*ddf x) + (∫ x, deriv g x*df x) = 0) := by
  change f ∈ ((schrodingerC V C hV hC).domain : Set HC) ↔ _
  rw [schrodingerC_domain_H2]
  unfold SobolevH2C
  simp only [Set.mem_setOf_eq,weakDerivativeC_iff_distribution]

end M15.ClosedForm
