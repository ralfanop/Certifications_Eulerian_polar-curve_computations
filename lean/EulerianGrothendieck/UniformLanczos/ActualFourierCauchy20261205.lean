import UniformLanczos.ActualLocalizedAffine20261205
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Complex Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualAffineResponse20261205
open UniformLanczos.ActualContourAffine20261205
namespace UniformLanczos.ActualFourierCauchy20261205

def symbol (a θ : ℝ) : ℂ := ((2*a*Real.cos θ:ℝ):ℂ)

def mode (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*I)

def contourNorm : ℂ := (2*(Real.pi:ℂ)*I)⁻¹

def fourierNorm : ℂ := ((2*Real.pi:ℝ):ℂ)⁻¹

def scalarCauchy (f : ℂ → ℂ) (γ : ℝ → ℂ) (a θ : ℝ) (p : ℕ) : ℂ :=
  contourNorm * ∫ t in (0:ℝ)..1,
    (f (γ t)/(γ t-symbol a θ)^p)*deriv γ t

def multiplierEntry (a : ℝ) (p : ℕ) (w : ℝ → ℂ) (z : ℂ) : ℂ :=
  fourierNorm * ∫ θ in (-Real.pi)..Real.pi, w θ/(z-symbol a θ)^p

def contourApply (f : ℂ → ℂ) (γ : ℝ → ℂ) (g : ℂ → ℂ) : ℂ :=
  contourNorm * ∫ t in (0:ℝ)..1, f (γ t)*g (γ t)*deriv γ t

/-- The manuscript's (0,-1) frozen entry is exactly the first
Fourier mode of the scalar inverse multiplier. -/
theorem frozen_entry_multiplier (a : ℝ) (z : ℂ) :
    frozenKernel a z 0 (-1) = multiplierEntry a 1 mode z := by
  unfold frozenKernel multiplierEntry fourierNorm symbol mode
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  simp

/-- Fubini on the actual two-parameter integrand. The classical
interchange is imported; it is not proved again. -/
theorem literal_cauchy_exchange (f : ℂ → ℂ) (γ : ℝ → ℂ)
    (a : ℝ) (p : ℕ) (w : ℝ → ℂ)
    (hprod : IntegrableOn
      (Function.uncurry (fun (t θ : ℝ) =>
        (contourNorm*f (γ t)*deriv γ t)*
          (fourierNorm*(w θ/(γ t-symbol a θ)^p))))
      (uIoc (0:ℝ) 1 ×ˢ uIoc (-Real.pi) Real.pi) volume) :
    contourApply f γ (multiplierEntry a p w) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi, w θ*scalarCauchy f γ a θ p := by
  let F : ℝ → ℝ → ℂ := fun t θ =>
    (contourNorm*f (γ t)*deriv γ t)*
      (fourierNorm*(w θ/(γ t-symbol a θ)^p))
  have hrow (t : ℝ) :
      (∫ θ in (-Real.pi)..Real.pi, F t θ) =
        contourNorm*(f (γ t)*multiplierEntry a p w (γ t)*deriv γ t) := by
    unfold F multiplierEntry
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hcol (θ : ℝ) :
      (∫ t in (0:ℝ)..1, F t θ) =
        fourierNorm*(w θ*scalarCauchy f γ a θ p) := by
    have he : (∫ t in (0:ℝ)..1, F t θ) =
        ∫ t in (0:ℝ)..1,
          (fourierNorm*w θ*contourNorm)*
            ((f (γ t)/(γ t-symbol a θ)^p)*deriv γ t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      unfold F
      ring
    rw [he, intervalIntegral.integral_const_mul]
    unfold scalarCauchy
    ring
  have ht : (0:ℝ) ≤ 1 := by norm_num
  have hθ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hp : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    simpa only [F, uIoc_of_le ht, uIoc_of_le hθ] using hprod
  have hswap : (∫ t in (0:ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, F t θ) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ t in (0:ℝ)..1, F t θ := by
    simp only [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hθ]
    exact MeasureTheory.integral_integral_swap hp
  simp_rw [hrow, hcol] at hswap
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hswap
  exact hswap

/-- Apply the classical scalar Cauchy formula at the actual
spectral parameter, then extract the literal Fourier mode. The
hypothesis is the scalar formula, not a spectral-entry identity. -/
theorem literal_cauchy_evaluation (f : ℂ → ℂ) (γ : ℝ → ℂ)
    (a : ℝ) (p : ℕ) (w g : ℝ → ℂ)
    (hprod : IntegrableOn
      (Function.uncurry (fun (t θ : ℝ) =>
        (contourNorm*f (γ t)*deriv γ t)*
          (fourierNorm*(w θ/(γ t-symbol a θ)^p))))
      (uIoc (0:ℝ) 1 ×ˢ uIoc (-Real.pi) Real.pi) volume)
    (hC : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      scalarCauchy f γ a θ p = g θ) :
    contourApply f γ (multiplierEntry a p w) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi, w θ*g θ := by
  rw [literal_cauchy_exchange f γ a p w hprod]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  exact congrArg (fun z : ℂ => w θ*z) (hC θ hθ)

theorem contour_zero_multiplier (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (b : Profiles) (α : ℝ) :
    contourG f γ b α 0 =
      contourApply (f 0) (γ α) (multiplierEntry (b 0 α) 1 mode) := by
  unfold contourG contourApply contourNorm
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [zero_add, range_one, sum_singleton, Nat.sub_zero, resolvent_zero,
    frozen_entry_multiplier]

end UniformLanczos.ActualFourierCauchy20261205
#print axioms UniformLanczos.ActualFourierCauchy20261205.frozen_entry_multiplier
#print axioms UniformLanczos.ActualFourierCauchy20261205.literal_cauchy_exchange
#print axioms UniformLanczos.ActualFourierCauchy20261205.literal_cauchy_evaluation
#print axioms UniformLanczos.ActualFourierCauchy20261205.contour_zero_multiplier
