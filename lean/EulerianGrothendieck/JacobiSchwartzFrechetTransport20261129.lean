import EulerianGrothendieck.JacobiSchwartzFourier20261127
import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory NormedSpace
open scoped SchwartzMap ENNReal Topology InnerProductSpace
namespace M12SchwartzFrechetTransport
open M12BilateralJacobi M12JacobiFourier M12ExpFrechet
set_option allowUnsafeReducibility true in
attribute [local reducible] M12JacobiFourier.skewSpace
section General
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R] [StarRing R] [ContinuousStar R] [CStarRing R] [Nontrivial R]
  [StarModule ℝ R]

theorem diagonal_D_continuous (A : skewSpace R) :
    Continuous (fun t : ℝ => D (generator t A) (generator t A)) := by
  unfold D
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry kernel
  have hG : Continuous (fun t : ℝ => generator t A) := by
    simp only [generator_apply]
    exact continuous_id.smul continuous_const
  have h₁ : Continuous (fun p : ℝ × ℝ => exp ((1-p.2) • generator p.1 A)) :=
    exp_cont.comp ((continuous_const.sub continuous_snd).smul (hG.comp continuous_fst))
  have h₂ : Continuous (fun p : ℝ × ℝ => exp (p.2 • generator p.1 A)) :=
    exp_cont.comp (continuous_snd.smul (hG.comp continuous_fst))
  exact ((ContinuousLinearMap.mulLeftRight ℝ R).continuous.comp h₁).clm_apply h₂

theorem integrand_continuous (w : ℝ → R) (hw : Continuous w) (A : skewSpace R) :
    Continuous (integrand w A) := by
  unfold integrand
  apply hw.mul
  apply exp_cont.comp
  simp only [generator_apply]
  exact continuous_id.smul continuous_const

/-- Compose in the ambient endomorphism algebra before restricting
to the skew-adjoint subspace. -/
def ambientD (w : ℝ → R) (A : skewSpace R) (t : ℝ) : R →L[ℝ] R :=
  t • (ContinuousLinearMap.mulLeftRight ℝ R (w t) 1 *
    D (generator t A) (generator t A))

theorem ambientD_continuous (w : ℝ → R) (hw : Continuous w) (A : skewSpace R) :
    Continuous (ambientD w A) := by
  have h₁ : Continuous (fun t : ℝ => ContinuousLinearMap.mulLeftRight ℝ R (w t) 1) :=
    ((ContinuousLinearMap.mulLeftRight ℝ R).continuous.comp hw).clm_apply continuous_const
  have h₂ : Continuous (fun t : ℝ => ContinuousLinearMap.mulLeftRight ℝ R (w t) 1 *
      D (generator t A) (generator t A)) := h₁.mul (diagonal_D_continuous A)
  exact (continuous_id : Continuous (fun t : ℝ => t)).smul h₂

theorem integrandD_factor (w : ℝ → R) (A : skewSpace R) (t : ℝ) :
    integrandD w A t = (ambientD w A t).comp (skewSpace R).subtypeL := by
  ext x
  simp only [integrandD,ambientD,generator,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,map_smul]

theorem integrandD_continuous (w : ℝ → R) (hw : Continuous w) (A : skewSpace R) :
    Continuous (integrandD w A) := by
  have he : integrandD w A =
      (fun t => (ambientD w A t).comp (skewSpace R).subtypeL) :=
    funext (integrandD_factor w A)
  rw [he]
  exact (ambientD_continuous w hw A).clm_comp_const (skewSpace R).subtypeL

theorem continuous_fourier_hasFDerivAt (w : ℝ → R) (hw : Continuous w)
    (hwI : Integrable w) (hm : Integrable (fun t : ℝ => ‖w t‖ * |t|))
    (A : skewSpace R) :
    HasFDerivAt (fourierOp w) (∫ t, integrandD w A t) A := by
  apply fourier_hasFDerivAt
  · intro X
    exact (integrand_continuous w hw X).aestronglyMeasurable
  · apply hwI.norm.mono' (integrand_continuous w hw A).aestronglyMeasurable
    filter_upwards [] with t
    unfold integrand
    calc
      _ ≤ ‖w t‖ * ‖exp (generator t A)‖ := norm_mul_le _ _
      _ = ‖w t‖ := by rw [skew_norm _ (generator_skew t A),mul_one]
  · have he : integrandD w A =
        (fun t => (ambientD w A t).comp (skewSpace R).subtypeL) :=
      funext (integrandD_factor w A)
    rw [he]
    have hrest : Continuous (fun T : R →L[ℝ] R => T.comp (skewSpace R).subtypeL) :=
      (continuous_id : Continuous (fun T : R →L[ℝ] R => T)).clm_comp_const (skewSpace R).subtypeL
    exact hrest.comp_aestronglyMeasurable (ambientD_continuous w hw A).aestronglyMeasurable
  · exact hm
end General

open M12SchwartzFourier M12JacobiCFCIntegral

local instance : Nontrivial Op := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  let x : H := lp.single 2 (0:ℤ) 1
  have he := congrArg (fun T : Op => T x (0:ℤ)) h
  change (0:ℂ) = x 0 at he
  simp [x,lp.single_apply] at he

def actualWeight (g : 𝓢(ℝ,ℂ)) (t : ℝ) : Op :=
  M12SchwartzFourier.weight g t • (1:Op)

def actualGenerator (u : Bonds) : skewSpace Op :=
  ⟨Complex.I • J u, jacobi_skew u⟩

/-- No derivative measurability, moment, or differentiability premise:
all are derived from the literal Schwartz Fourier density. -/
theorem actual_fourier_hasFDerivAt (g : 𝓢(ℝ,ℂ)) (A : skewSpace Op) :
    HasFDerivAt (fourierOp (actualWeight g)) (∫ t, integrandD (actualWeight g) A t) A := by
  have hW : Continuous (actualWeight g) :=
    (weight_continuous g).smul continuous_const
  have hi : Integrable (actualWeight g) := by
    apply (M12SchwartzFourier.weight g).integrable.norm.mono' hW.aestronglyMeasurable
    filter_upwards [] with t
    simp [actualWeight,norm_smul]
  have hm : Integrable (fun t : ℝ => ‖actualWeight g t‖ * |t|) := by
    simpa [actualWeight,norm_smul] using weight_moment g 0
  exact continuous_fourier_hasFDerivAt _ hW hi hm A

/-- The differentiable Fourier extension agrees with the literal normal
continuous functional calculus at every admissible bilateral Jacobi point. -/
theorem actual_cfc_transport (u : Bonds) (g : 𝓢(ℝ,ℂ)) :
    hom u (⟨fun z : Spec u => g (z:ℂ).re,
      g.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)⟩ : C(Spec u,ℂ)) = fourierOp (actualWeight g) (actualGenerator u) := by
  have h := cfc_fourier u (M12SchwartzFourier.weight g) (M12SchwartzFourier.weight g).integrable
    (⟨fun z : Spec u => g (z:ℂ).re,
      g.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)⟩ : C(Spec u,ℂ))
    (by
      intro z
      have hz : (z:ℂ).im = 0 := by
        have hh := congrArg Complex.im (spectrum_real u z)
        simp at hh
        linarith
      have he : ((z:ℂ).re:ℂ) = (z:ℂ) := by
        apply Complex.ext
        · simp
        · simp [hz]
      change g (z:ℂ).re = ∫ t : ℝ, M12SchwartzFourier.weight g t * Complex.exp (((t:ℂ)*Complex.I)*(z:ℂ))
      rw [scalar_inversion g (z:ℂ).re,he])
  rw [h]
  unfold fourierOp
  apply integral_congr_ae
  filter_upwards [] with t
  unfold integrand actualWeight
  rw [generator_apply]
  have hG : t • (actualGenerator u : Op) = ((t:ℂ)*Complex.I) • J u := by
    change t • (Complex.I • J u) = _
    rw [← smul_assoc]
    rfl
  rw [hG,smul_mul_assoc,one_mul]

end M12SchwartzFrechetTransport
#print axioms M12SchwartzFrechetTransport.diagonal_D_continuous
#print axioms M12SchwartzFrechetTransport.integrand_continuous
#print axioms M12SchwartzFrechetTransport.integrandD_continuous
#print axioms M12SchwartzFrechetTransport.continuous_fourier_hasFDerivAt
#print axioms M12SchwartzFrechetTransport.actual_fourier_hasFDerivAt
#print axioms M12SchwartzFrechetTransport.actual_cfc_transport
