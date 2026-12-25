import M15_Jost540_NoNodeLiteral

/-! The whole-line form threshold is the same for complex-valued compact
tests. The complex form is the sum of its real and imaginary parts. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.FormThreshold

theorem compact_comp_zero {A B : Type*} [Zero A] [Zero B] {f : ℝ → A}
    (hf : HasCompactSupport f) {g : A → B} (hg : g 0=0) :
    HasCompactSupport (g ∘ f) := by
  apply HasCompactSupport.intro' hf (isClosed_tsupport f)
  intro x hx
  simp [Function.comp_def,image_eq_zero_of_nmem_tsupport hx,hg]

theorem real_form_compact (V W : ℝ → ℝ) (s : ℝ) {g dg : ℝ → ℝ}
    (hg : HasCompactSupport g) (hdg : HasCompactSupport dg) :
    HasCompactSupport (formIntegrand V W s g dg) := by
  apply HasCompactSupport.intro' (hg.union hdg) ((isClosed_tsupport g).union (isClosed_tsupport dg))
  intro x hx
  have h1 : g x=0 := image_eq_zero_of_nmem_tsupport (fun h => hx (Or.inl h))
  have h2 : dg x=0 := image_eq_zero_of_nmem_tsupport (fun h => hx (Or.inr h))
  simp [formIntegrand,h1,h2]

theorem real_form_integrable (V W : ℝ → ℝ) (hV : Continuous V) (hW : Continuous W)
    (s : ℝ) {g dg : ℝ → ℝ} (hg : Continuous g) (hdg : Continuous dg)
    (hgK : HasCompactSupport g) (hdgK : HasCompactSupport dg) :
    Integrable (formIntegrand V W s g dg) :=
  (formIntegrand_cont V W hV hW s hg hdg).integrable_of_hasCompactSupport
    (real_form_compact V W s hgK hdgK)

def complexFormIntegrand (V W : ℝ → ℝ) (s : ℝ) (g dg : ℝ → ℂ) (x : ℝ) :=
  ‖dg x‖^2+potential V W s x*‖g x‖^2

theorem complex_form_split (V W : ℝ → ℝ) (s : ℝ) (g dg : ℝ → ℂ) (x : ℝ) :
    complexFormIntegrand V W s g dg x =
      formIntegrand V W s (Complex.re ∘ g) (Complex.re ∘ dg) x+
      formIntegrand V W s (Complex.im ∘ g) (Complex.im ∘ dg) x := by
  simp [complexFormIntegrand,formIntegrand,Complex.sq_norm,Complex.normSq_apply,Function.comp_def]
  ring

theorem complex_form_integral_split (V W : ℝ → ℝ) (hV : Continuous V) (hW : Continuous W)
    (s : ℝ) (g dg : ℝ → ℂ) (hg : Continuous g) (hdg : Continuous dg)
    (hgK : HasCompactSupport g) (hdgK : HasCompactSupport dg) :
    (∫ x, complexFormIntegrand V W s g dg x) =
      (∫ x, formIntegrand V W s (Complex.re ∘ g) (Complex.re ∘ dg) x)+
      (∫ x, formIntegrand V W s (Complex.im ∘ g) (Complex.im ∘ dg) x) := by
  simp_rw [complex_form_split V W s g dg]
  rw [integral_add]
  · exact real_form_integrable V W hV hW s (Complex.continuous_re.comp hg)
      (Complex.continuous_re.comp hdg) (compact_comp_zero hgK Complex.zero_re)
      (compact_comp_zero hdgK Complex.zero_re)
  · exact real_form_integrable V W hV hW s (Complex.continuous_im.comp hg)
      (Complex.continuous_im.comp hdg) (compact_comp_zero hgK Complex.zero_im)
      (compact_comp_zero hdgK Complex.zero_im)

def complexNonnegativeOnCompactTests (V W : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ g dg : ℝ → ℂ, (∀ x, HasDerivAt g (dg x) x) → Continuous dg →
    HasCompactSupport g → HasCompactSupport dg → 0 ≤ ∫ x, complexFormIntegrand V W s g dg x

theorem complex_real_nonnegative_equiv (V W : ℝ → ℝ) (hV : Continuous V) (hW : Continuous W)
    (s : ℝ) : complexNonnegativeOnCompactTests V W s ↔ nonnegativeOnCompactTests V W s := by
  constructor
  · intro h g dg hg hdg hgK hdgK
    have hh := h (Complex.ofReal ∘ g) (Complex.ofReal ∘ dg)
      (fun x => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hg x))
      (Complex.continuous_ofReal.comp hdg) (compact_comp_zero hgK Complex.ofReal_zero)
      (compact_comp_zero hdgK Complex.ofReal_zero)
    simpa [complexFormIntegrand,formIntegrand,Function.comp_def,Complex.norm_real,
      Real.norm_eq_abs,sq_abs] using hh
  · intro h g dg hg hdg hgK hdgK
    rw [complex_form_integral_split V W hV hW s g dg
      (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt) hdg hgK hdgK]
    apply add_nonneg
    · exact h (Complex.re ∘ g) (Complex.re ∘ dg)
        (fun x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hg x))
        (Complex.continuous_re.comp hdg) (compact_comp_zero hgK Complex.zero_re)
        (compact_comp_zero hdgK Complex.zero_re)
    · exact h (Complex.im ∘ g) (Complex.im ∘ dg)
        (fun x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hg x))
        (Complex.continuous_im.comp hdg) (compact_comp_zero hgK Complex.zero_im)
        (compact_comp_zero hdgK Complex.zero_im)

end M15.FormThreshold

namespace M15.Jost522.Fredholm.Eulerian
open M15.FormThreshold

theorem eulerian_complex_full_threshold_iff (s : ℝ) :
    (∀ g dg : ℝ → ℂ, (∀ x, HasDerivAt g (dg x) x) → Continuous dg →
      HasCompactSupport g → HasCompactSupport dg →
      0 ≤ ∫ x, ‖dg x‖^2+(v x-s*W x)*‖g x‖^2) ↔ s ≤ staticCritical :=
  (complex_real_nonnegative_equiv v W v_cont W_cont s).trans (eulerian_full_threshold_iff s)

end M15.Jost522.Fredholm.Eulerian
