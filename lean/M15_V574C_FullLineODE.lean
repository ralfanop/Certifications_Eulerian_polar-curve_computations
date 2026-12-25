import M15_Jost540_EvenODE
import M15_V574C_StaticPhysicalForm

/-! Whole-line Eulerian static solution, including the throat. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]
local notation "t" => gen.staticCritical

theorem v_even_abs (x : ℝ) : gen.v |x| = gen.v x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,gen.v_even]

theorem W_even_abs (x : ℝ) : gen.W |x| = gen.W x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx,gen.W_even]

theorem staticPsi_cont (ξ : ℂ) : Continuous (gen.staticPsi ξ) :=
  (Complex.continuous_ofReal.comp gen.r_cont).mul (gen.staticY_cont ξ)

theorem staticPsiSlope_cont (ξ : ℂ) : Continuous (gen.staticPsiSlope ξ) := by
  have hA : Continuous (gen.staticMassPrimitive ξ) :=
    continuous_iff_continuousAt.mpr fun x => (gen.staticMassPrimitive_deriv ξ x).continuousAt
  exact ((Complex.continuous_ofReal.comp gen.p_cont).mul (gen.staticY_cont ξ)).sub
      ((continuous_const.mul hA).div (Complex.continuous_ofReal.comp gen.r_cont)
        (fun x => Complex.ofReal_ne_zero.mpr (gen.r_pos x).ne'))

theorem staticPsiSlope_zero (ξ : ℂ) : gen.staticPsiSlope ξ 0 = 0 := by
  simp [staticPsiSlope,gen.p_zero,staticMassPrimitive]

def fullStaticCoeff (ξ : ℂ) (x : ℝ) := (gen.v x:ℂ)-ξ*(gen.W x:ℂ)

theorem fullStaticCoeff_cont (ξ : ℂ) : Continuous (gen.fullStaticCoeff ξ) :=
  (Complex.continuous_ofReal.comp gen.v_cont).sub
  (continuous_const.mul (Complex.continuous_ofReal.comp gen.W_cont))

theorem fullStaticCoeff_even_abs (ξ : ℂ) (x : ℝ) : gen.fullStaticCoeff ξ |x| = gen.fullStaticCoeff ξ x := by
  simp [fullStaticCoeff,gen.v_even_abs,gen.W_even_abs]

def staticFullPsi (ξ : ℂ) := M15.EvenODE.evenExtension (gen.staticPsi ξ)
def staticFullSlope (ξ : ℂ) :=
  M15.EvenODE.reflectedSlope (fun x => gen.fullStaticCoeff ξ x*gen.staticPsi ξ x)

theorem staticFullPsi_even (ξ : ℂ) (x : ℝ) : gen.staticFullPsi ξ (-x) = gen.staticFullPsi ξ x :=
  M15.EvenODE.evenExtension_even _ x

theorem staticFullPsi_pos_half (ξ : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    gen.staticFullPsi ξ x = gen.staticPsi ξ x := M15.EvenODE.evenExtension_positive _ hx

theorem staticFullPsi_zero (ξ : ℂ) : gen.staticFullPsi ξ 0 = 1 := by
  rw [gen.staticFullPsi_pos_half ξ le_rfl, gen.staticPsi_at_zero]

theorem staticFullSlope_zero (ξ : ℂ) : gen.staticFullSlope ξ 0 = 0 :=
  M15.EvenODE.reflectedSlope_zero _

theorem staticFullSlope_odd (ξ : ℂ) (x : ℝ) :
    gen.staticFullSlope ξ (-x) = -gen.staticFullSlope ξ x :=
  M15.EvenODE.reflectedSlope_odd _ x

theorem staticFullSlope_pos_half (ξ : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    gen.staticFullSlope ξ x = gen.staticPsiSlope ξ x :=
  M15.EvenODE.reflectedSlope_positive (gen.staticPsiSlope_cont ξ)
    ((gen.fullStaticCoeff_cont ξ).mul (gen.staticPsi_cont ξ))
    (fun y hy => gen.staticPsiSlope_deriv ξ y hy) (gen.staticPsiSlope_zero ξ) hx

theorem staticFullPsi_deriv (ξ : ℂ) (x : ℝ) :
    HasDerivAt (gen.staticFullPsi ξ) (gen.staticFullSlope ξ x) x :=
  M15.EvenODE.evenExtension_deriv (gen.staticPsi_cont ξ) (gen.staticPsiSlope_cont ξ)
    ((gen.fullStaticCoeff_cont ξ).mul (gen.staticPsi_cont ξ))
    (fun y hy => gen.staticPsi_deriv ξ y hy)
    (fun y hy => gen.staticPsiSlope_deriv ξ y hy) (gen.staticPsiSlope_zero ξ) x

theorem staticFullSlope_deriv (ξ : ℂ) (x : ℝ) :
    HasDerivAt (gen.staticFullSlope ξ) (gen.fullStaticCoeff ξ x*gen.staticFullPsi ξ x) x := by
  have h := M15.EvenODE.reflectedSlope_deriv
      ((gen.fullStaticCoeff_cont ξ).mul (gen.staticPsi_cont ξ)) x
  simpa [M15.EvenODE.evenExtension,staticFullPsi,staticFullSlope,gen.fullStaticCoeff_even_abs] using h

theorem staticFullPsi_second_deriv (ξ : ℂ) (x : ℝ) :
    deriv (deriv (gen.staticFullPsi ξ)) x = gen.fullStaticCoeff ξ x*gen.staticFullPsi ξ x := by
  have h : deriv (gen.staticFullPsi ξ) = gen.staticFullSlope ξ :=
    funext fun y => (gen.staticFullPsi_deriv ξ y).deriv
  rw [h]
  exact (gen.staticFullSlope_deriv ξ x).deriv

theorem staticFullPsi_cont (ξ : ℂ) : Continuous (gen.staticFullPsi ξ) :=
  continuous_iff_continuousAt.mpr fun x => (gen.staticFullPsi_deriv ξ x).continuousAt

theorem staticFullSlope_cont (ξ : ℂ) : Continuous (gen.staticFullSlope ξ) :=
  continuous_iff_continuousAt.mpr fun x => (gen.staticFullSlope_deriv ξ x).continuousAt

theorem staticFullResonance_iff (ξ : ℂ) :
    gen.staticMinorDet ξ = 0 ↔ ∃ B : ℝ, ∀ x : ℝ, ‖gen.staticFullPsi ξ x‖ ≤ B := by
  rw [gen.staticResonance_iff]
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,fun x => hB |x| (abs_nonneg x)⟩
  · rintro ⟨B,hB⟩
    exact ⟨B,fun x hx => by simpa [gen.staticFullPsi_pos_half ξ hx] using hB x⟩

theorem staticFullFirst_bounded_resonance :
    IsLeast {s : ℝ | ∃ B : ℝ, ∀ x : ℝ, ‖gen.staticFullPsi (s:ℂ) x‖ ≤ B} t := by
  refine ⟨(gen.staticFullResonance_iff _).mp gen.staticCritical_zero, ?_⟩
  intro s hs
  exact gen.staticCritical_first_zero.2 ((gen.staticFullResonance_iff _).mpr hs)

def fullCriticalPsi (x : ℝ) := (gen.staticFullPsi (t:ℂ) x).re
def fullCriticalSlope (x : ℝ) := (gen.staticFullSlope (t:ℂ) x).re

theorem fullCriticalPsi_pos (x : ℝ) : 0 < gen.fullCriticalPsi x :=
  gen.staticCritical_Psi_positive |x|

theorem fullCriticalPsi_even (x : ℝ) : gen.fullCriticalPsi (-x) = gen.fullCriticalPsi x := by
  simp [fullCriticalPsi,gen.staticFullPsi_even]

theorem fullCriticalPsi_zero : gen.fullCriticalPsi 0 = 1 := by
  simp [fullCriticalPsi,gen.staticFullPsi_zero]

theorem fullCriticalSlope_zero : gen.fullCriticalSlope 0 = 0 := by
  simp [fullCriticalSlope,gen.staticFullSlope_zero]

theorem fullCriticalPsi_deriv (x : ℝ) :
    HasDerivAt gen.fullCriticalPsi (gen.fullCriticalSlope x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (gen.staticFullPsi_deriv (t:ℂ) x)

theorem fullCriticalSlope_deriv (x : ℝ) :
    HasDerivAt gen.fullCriticalSlope (gen.criticalPotential x*gen.fullCriticalPsi x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (gen.staticFullSlope_deriv (t:ℂ) x)
  convert h using 1
  simp [criticalPotential,fullCriticalPsi,fullStaticCoeff,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.mul_im]

theorem fullCriticalPsi_cont : Continuous gen.fullCriticalPsi :=
  continuous_iff_continuousAt.mpr fun x => (gen.fullCriticalPsi_deriv x).continuousAt

theorem fullCriticalSlope_cont : Continuous gen.fullCriticalSlope :=
  continuous_iff_continuousAt.mpr fun x => (gen.fullCriticalSlope_deriv x).continuousAt

theorem fullCriticalPsi_bounded : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, gen.fullCriticalPsi x ≤ B := by
  obtain ⟨B,hB⟩ := (gen.staticFullResonance_iff _).mp gen.staticCritical_zero
  have h (x : ℝ) : gen.fullCriticalPsi x ≤ B :=
    (Complex.re_le_norm _).trans (hB x)
  exact ⟨B,(gen.fullCriticalPsi_pos 0).trans_le (h 0),h⟩

theorem fullCritical_form_identity (g dg : ℝ → ℝ) (a b : ℝ)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hga : g a = 0) (hgb : g b = 0) :
    (∫ x in a..b, dg x^2+gen.criticalPotential x*g x^2) =
      ∫ x in a..b, gen.fullCriticalPsi x^2*
        ((dg x*gen.fullCriticalPsi x-g x*gen.fullCriticalSlope x)/gen.fullCriticalPsi x^2)^2 :=
  M15.GroundState.energy_identity_for_test _ _ _ g dg a b gen.fullCriticalPsi_deriv
    gen.fullCriticalSlope_deriv hg gen.criticalPotential_cont hdg gen.fullCriticalPsi_pos hga hgb

theorem fullCritical_form_nonnegative (g dg : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hga : g a = 0) (hgb : g b = 0) :
    0 ≤ ∫ x in a..b, dg x^2+gen.criticalPotential x*g x^2 :=
  M15.GroundState.energy_nonnegative_for_test _ _ _ g dg a b hab gen.fullCriticalPsi_deriv
    gen.fullCriticalSlope_deriv hg gen.criticalPotential_cont hdg gen.fullCriticalPsi_pos hga hgb

end M15.Normalized.Generator
