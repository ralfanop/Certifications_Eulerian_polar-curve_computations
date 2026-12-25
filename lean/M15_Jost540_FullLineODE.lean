import M15_Jost540_EvenODE
import M15_Jost540_StaticPhysicalForm

/-! Whole-line Eulerian static solution, including the throat. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.Jost522.Fredholm.Eulerian
local notation "t" => staticCritical

theorem W_even (x : ℝ) : W (-x) = W x := by
  simp [W,radialW,radialV,radialKappa,r_even,p_odd,q_even]

theorem W_even_abs (x : ℝ) : W |x| = W x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx,W_even]

theorem staticPsi_cont (ξ : ℂ) : Continuous (staticPsi ξ) :=
  (Complex.continuous_ofReal.comp r_cont).mul (staticY_cont ξ)

theorem staticPsiSlope_cont (ξ : ℂ) : Continuous (staticPsiSlope ξ) := by
  have hA : Continuous (staticMassPrimitive ξ) :=
    continuous_iff_continuousAt.mpr fun x => (staticMassPrimitive_deriv ξ x).continuousAt
  exact ((Complex.continuous_ofReal.comp p_cont).mul (staticY_cont ξ)).sub
      ((continuous_const.mul hA).div (Complex.continuous_ofReal.comp r_cont)
        (fun x => Complex.ofReal_ne_zero.mpr (r_pos x).ne'))

theorem staticPsiSlope_zero (ξ : ℂ) : staticPsiSlope ξ 0 = 0 := by
  simp [staticPsiSlope,p_zero,staticMassPrimitive]

def fullStaticCoeff (ξ : ℂ) (x : ℝ) := (v x:ℂ)-ξ*(W x:ℂ)

theorem fullStaticCoeff_cont (ξ : ℂ) : Continuous (fullStaticCoeff ξ) :=
  (Complex.continuous_ofReal.comp v_cont).sub
  (continuous_const.mul (Complex.continuous_ofReal.comp W_cont))

theorem fullStaticCoeff_even_abs (ξ : ℂ) (x : ℝ) : fullStaticCoeff ξ |x| = fullStaticCoeff ξ x := by
  simp [fullStaticCoeff,v_even_abs,W_even_abs]

def staticFullPsi (ξ : ℂ) := M15.EvenODE.evenExtension (staticPsi ξ)
def staticFullSlope (ξ : ℂ) :=
  M15.EvenODE.reflectedSlope (fun x => fullStaticCoeff ξ x*staticPsi ξ x)

theorem staticFullPsi_even (ξ : ℂ) (x : ℝ) : staticFullPsi ξ (-x) = staticFullPsi ξ x :=
  M15.EvenODE.evenExtension_even _ x

theorem staticFullPsi_pos_half (ξ : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    staticFullPsi ξ x = staticPsi ξ x := M15.EvenODE.evenExtension_positive _ hx

theorem staticFullPsi_zero (ξ : ℂ) : staticFullPsi ξ 0 = 1 := by
  rw [staticFullPsi_pos_half ξ le_rfl, staticPsi_at_zero]

theorem staticFullSlope_zero (ξ : ℂ) : staticFullSlope ξ 0 = 0 :=
  M15.EvenODE.reflectedSlope_zero _

theorem staticFullSlope_odd (ξ : ℂ) (x : ℝ) :
    staticFullSlope ξ (-x) = -staticFullSlope ξ x :=
  M15.EvenODE.reflectedSlope_odd _ x

theorem staticFullSlope_pos_half (ξ : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    staticFullSlope ξ x = staticPsiSlope ξ x :=
  M15.EvenODE.reflectedSlope_positive (staticPsiSlope_cont ξ)
    ((fullStaticCoeff_cont ξ).mul (staticPsi_cont ξ))
    (fun y hy => staticPsiSlope_deriv ξ y hy) (staticPsiSlope_zero ξ) hx

theorem staticFullPsi_deriv (ξ : ℂ) (x : ℝ) :
    HasDerivAt (staticFullPsi ξ) (staticFullSlope ξ x) x :=
  M15.EvenODE.evenExtension_deriv (staticPsi_cont ξ) (staticPsiSlope_cont ξ)
    ((fullStaticCoeff_cont ξ).mul (staticPsi_cont ξ))
    (fun y hy => staticPsi_deriv ξ y hy)
    (fun y hy => staticPsiSlope_deriv ξ y hy) (staticPsiSlope_zero ξ) x

theorem staticFullSlope_deriv (ξ : ℂ) (x : ℝ) :
    HasDerivAt (staticFullSlope ξ) (fullStaticCoeff ξ x*staticFullPsi ξ x) x := by
  have h := M15.EvenODE.reflectedSlope_deriv
      ((fullStaticCoeff_cont ξ).mul (staticPsi_cont ξ)) x
  simpa [M15.EvenODE.evenExtension,staticFullPsi,staticFullSlope,fullStaticCoeff_even_abs] using h

theorem staticFullPsi_second_deriv (ξ : ℂ) (x : ℝ) :
    deriv (deriv (staticFullPsi ξ)) x = fullStaticCoeff ξ x*staticFullPsi ξ x := by
  have h : deriv (staticFullPsi ξ) = staticFullSlope ξ :=
    funext fun y => (staticFullPsi_deriv ξ y).deriv
  rw [h]
  exact (staticFullSlope_deriv ξ x).deriv

theorem staticFullPsi_cont (ξ : ℂ) : Continuous (staticFullPsi ξ) :=
  continuous_iff_continuousAt.mpr fun x => (staticFullPsi_deriv ξ x).continuousAt

theorem staticFullSlope_cont (ξ : ℂ) : Continuous (staticFullSlope ξ) :=
  continuous_iff_continuousAt.mpr fun x => (staticFullSlope_deriv ξ x).continuousAt

theorem staticFullResonance_iff (ξ : ℂ) :
    staticMinorDet ξ = 0 ↔ ∃ B : ℝ, ∀ x : ℝ, ‖staticFullPsi ξ x‖ ≤ B := by
  rw [staticResonance_iff]
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,fun x => hB |x| (abs_nonneg x)⟩
  · rintro ⟨B,hB⟩
    exact ⟨B,fun x hx => by simpa [staticFullPsi_pos_half ξ hx] using hB x⟩

theorem staticFullFirst_bounded_resonance :
    IsLeast {s : ℝ | ∃ B : ℝ, ∀ x : ℝ, ‖staticFullPsi (s:ℂ) x‖ ≤ B} t := by
  refine ⟨(staticFullResonance_iff _).mp staticCritical_zero, ?_⟩
  intro s hs
  exact staticCritical_first_zero.2 ((staticFullResonance_iff _).mpr hs)

def fullCriticalPsi (x : ℝ) := (staticFullPsi (t:ℂ) x).re
def fullCriticalSlope (x : ℝ) := (staticFullSlope (t:ℂ) x).re

theorem fullCriticalPsi_pos (x : ℝ) : 0 < fullCriticalPsi x :=
  staticCritical_Psi_positive |x|

theorem fullCriticalPsi_even (x : ℝ) : fullCriticalPsi (-x) = fullCriticalPsi x := by
  simp [fullCriticalPsi,staticFullPsi_even]

theorem fullCriticalPsi_zero : fullCriticalPsi 0 = 1 := by
  simp [fullCriticalPsi,staticFullPsi_zero]

theorem fullCriticalSlope_zero : fullCriticalSlope 0 = 0 := by
  simp [fullCriticalSlope,staticFullSlope_zero]

theorem fullCriticalPsi_deriv (x : ℝ) :
    HasDerivAt fullCriticalPsi (fullCriticalSlope x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (staticFullPsi_deriv (t:ℂ) x)

theorem fullCriticalSlope_deriv (x : ℝ) :
    HasDerivAt fullCriticalSlope (criticalPotential x*fullCriticalPsi x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (staticFullSlope_deriv (t:ℂ) x)
  convert h using 1
  simp [criticalPotential,fullCriticalPsi,fullStaticCoeff,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.mul_im]

theorem fullCriticalPsi_cont : Continuous fullCriticalPsi :=
  continuous_iff_continuousAt.mpr fun x => (fullCriticalPsi_deriv x).continuousAt

theorem fullCriticalSlope_cont : Continuous fullCriticalSlope :=
  continuous_iff_continuousAt.mpr fun x => (fullCriticalSlope_deriv x).continuousAt

theorem fullCriticalPsi_bounded : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, fullCriticalPsi x ≤ B := by
  obtain ⟨B,hB⟩ := (staticFullResonance_iff _).mp staticCritical_zero
  have h (x : ℝ) : fullCriticalPsi x ≤ B :=
    (Complex.re_le_norm _).trans (hB x)
  exact ⟨B,(fullCriticalPsi_pos 0).trans_le (h 0),h⟩

theorem fullCritical_form_identity (g dg : ℝ → ℝ) (a b : ℝ)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hga : g a = 0) (hgb : g b = 0) :
    (∫ x in a..b, dg x^2+criticalPotential x*g x^2) =
      ∫ x in a..b, fullCriticalPsi x^2*
        ((dg x*fullCriticalPsi x-g x*fullCriticalSlope x)/fullCriticalPsi x^2)^2 :=
  M15.GroundState.energy_identity_for_test _ _ _ g dg a b fullCriticalPsi_deriv
    fullCriticalSlope_deriv hg criticalPotential_cont hdg fullCriticalPsi_pos hga hgb

theorem fullCritical_form_nonnegative (g dg : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hga : g a = 0) (hgb : g b = 0) :
    0 ≤ ∫ x in a..b, dg x^2+criticalPotential x*g x^2 :=
  M15.GroundState.energy_nonnegative_for_test _ _ _ g dg a b hab fullCriticalPsi_deriv
    fullCriticalSlope_deriv hg criticalPotential_cont hdg fullCriticalPsi_pos hga hgb

end M15.Jost522.Fredholm.Eulerian
