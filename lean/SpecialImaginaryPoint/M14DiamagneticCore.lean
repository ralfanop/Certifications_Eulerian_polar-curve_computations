import Mathlib
import SpecialImaginaryPoint.M14MagneticCovariantPDE

/-! M14 Theorem 7.5: regularized diamagnetic gradient bound for actual
smooth complex fields with real vector potentials. The pointwise bound
is independent of the gauge. Integrated energy follows for integrable
densities; the full Friedrichs closure and semigroup comparison remain
separate. -/
noncomputable section
namespace Manuscript14.DiamagneticCore
open Manuscript14.MagneticCovariantPDE MeasureTheory
def amplitude (e : ℝ) (f : Field) (x : Plane) : ℝ :=
  Real.sqrt ((f x).re^2+(f x).im^2+e^2)

def radial (z w : ℂ) : ℝ := z.re*w.re+z.im*w.im

theorem radial_sq_le (z w : ℂ) :
    radial z w^2 ≤ ‖z‖^2*‖w‖^2 := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  unfold radial
  nlinarith [sq_nonneg (z.re*w.im-z.im*w.re)]

theorem radial_gauge (a : ℝ) (z w : ℂ) :
    radial z (w-Complex.I*(a:ℂ)*z)=radial z w := by
  simp [radial,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring

theorem amplitude_pos (e : ℝ) (he : e ≠ 0) (f : Field) (x : Plane) :
    0 < amplitude e f x := by
  apply Real.sqrt_pos.2
  nlinarith [sq_pos_of_ne_zero he,sq_nonneg (f x).re,sq_nonneg (f x).im]

theorem amplitude_sq (e : ℝ) (f : Field) (x : Plane) :
    amplitude e f x^2=‖f x‖^2+e^2 := by
  unfold amplitude
  rw [Real.sq_sqrt (by positivity),Complex.sq_norm,Complex.normSq_apply]
  ring

theorem amplitude_directional (e : ℝ) (he : e ≠ 0) (f : Field) (v x : Plane)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (amplitude e f) x v =
      radial (f x) (directional v f x)/amplitude e f x := by
  have hRe := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hIm := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hsq := ((hRe.pow 2).add (hIm.pow 2)).add_const (e^2)
  have hp : 0 < (f x).re^2+(f x).im^2+e^2 := by
    nlinarith [sq_pos_of_ne_zero he,sq_nonneg (f x).re,sq_nonneg (f x).im]
  have h := (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt x hsq
  change fderiv ℝ (Real.sqrt ∘ (fun y => ((fun z => (Complex.reCLM ∘ f) z ^ 2) + fun z => (Complex.imCLM ∘ f) z ^ 2) y + e^2)) x v = _
  rw [h.fderiv]
  simp [radial,directional,amplitude,Function.comp_apply,smul_eq_mul]
  field_simp [(Real.sqrt_pos.2 hp).ne']
  <;> ring

theorem momentum_norm_scaled (h a : ℝ) (hh : h ≠ 0) (z w : ℂ) :
    ‖-(h:ℂ)*Complex.I*w-(a:ℂ)*z‖^2 =
      h^2*‖w-Complex.I*((a/h:ℝ):ℂ)*z‖^2 := by
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  have he : -(h:ℂ)*Complex.I*w-(a:ℂ)*z =
      (-(h:ℂ)*Complex.I)*(w-Complex.I*((a/h:ℝ):ℂ)*z) := by
    push_cast
    field_simp [hc]
    linear_combination -(a:ℂ)*z*Complex.I_sq
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem diamagnetic_directional_square (h e : ℝ) (hh : h ≠ 0) (he : e ≠ 0)
    (a : Plane → ℝ) (f : Field) (v x : Plane) (hf : DifferentiableAt ℝ f x) :
    h^2*(fderiv ℝ (amplitude e f) x v)^2 ≤
      ‖momentum h v (fun y => (a y:ℂ)) f x‖^2 := by
  rw [amplitude_directional e he f v x hf]
  unfold momentum
  rw [momentum_norm_scaled h (a x) hh]
  let z := f x
  let w := directional v f x
  let u := w-Complex.I*((a x/h:ℝ):ℂ)*z
  have hr : radial z u=radial z w := radial_gauge _ _ _
  have hcs := radial_sq_le z u
  rw [hr] at hcs
  have hp := amplitude_pos e he f x
  have hsq := amplitude_sq e f x
  change h^2*(radial z w/amplitude e f x)^2 ≤ h^2*‖u‖^2
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  have hle : ‖z‖^2 ≤ amplitude e f x^2 := by
    dsimp [z]
    linarith [sq_nonneg e]
  exact hcs.trans (by
    rw [mul_comm (‖u‖^2)]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _))

def electricDensity (h e : ℝ) (f : Field) (x : Plane) :=
  h^2*(fderiv ℝ (amplitude e f) x e1)^2+
  h^2*(fderiv ℝ (amplitude e f) x e2)^2
def magneticDensity (h : ℝ) (a1 a2 : Plane → ℝ) (f : Field) (x : Plane) :=
  ‖momentum h e1 (fun y => (a1 y:ℂ)) f x‖^2+
  ‖momentum h e2 (fun y => (a2 y:ℂ)) f x‖^2

theorem diamagnetic_density (h e : ℝ) (hh : h ≠ 0) (he : e ≠ 0)
    (a1 a2 : Plane → ℝ) (f : Field) (x : Plane) (hf : DifferentiableAt ℝ f x) :
    electricDensity h e f x ≤ magneticDensity h a1 a2 f x := by
  exact add_le_add (diamagnetic_directional_square h e hh he a1 f e1 x hf)
    (diamagnetic_directional_square h e hh he a2 f e2 x hf)

theorem diamagnetic_energy (h e : ℝ) (hh : h ≠ 0) (he : e ≠ 0)
    (a1 a2 : Plane → ℝ) (f : Field) (hf : Differentiable ℝ f)
    (hE : Integrable (electricDensity h e f) volume)
    (hM : Integrable (magneticDensity h a1 a2 f) volume) :
    (∫ x, electricDensity h e f x) ≤ ∫ x, magneticDensity h a1 a2 f x := by
  exact integral_mono hE hM (fun x => diamagnetic_density h e hh he a1 a2 f x (hf x))

#print axioms radial_sq_le
#print axioms radial_gauge
#print axioms amplitude_pos
#print axioms amplitude_sq
#print axioms amplitude_directional
#print axioms momentum_norm_scaled
#print axioms diamagnetic_directional_square
#print axioms diamagnetic_density
#print axioms diamagnetic_energy
end Manuscript14.DiamagneticCore
