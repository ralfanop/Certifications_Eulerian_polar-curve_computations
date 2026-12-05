import Mathlib
noncomputable section
open MeasureTheory Filter Set
open scoped Interval Topology
namespace Manuscript15.EWScalarTensorIntegral

-- Equation ew-st-F: the improper integral in proper distance, not a formal
-- antiderivative or an assumed solution of the reconstruction ODE.
def reconstructed (M : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  M^2 * Real.exp (-(∫ w in Ioi x, D w))

theorem coupling_reconstruction (M : ℝ) (hM : M ≠ 0) (D : ℝ → ℝ)
    (hc : Continuous D) (hi : ∀ x : ℝ, IntegrableOn D (Ioi x)) :
    (∀ x, 0 < reconstructed M D x) ∧
    (∀ x, HasDerivAt (reconstructed M D) (D x*reconstructed M D x) x) ∧
    Tendsto (reconstructed M D) atTop (𝓝 (M^2)) := by
  let P : ℝ → ℝ := fun x => ∫ w in 0..x, D w
  let J : ℝ := ∫ w in Ioi (0:ℝ), D w
  have hP (x : ℝ) : HasDerivAt P (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hlim : Tendsto P atTop (𝓝 J) :=
    intervalIntegral_tendsto_integral_Ioi 0 (hi 0) tendsto_id
  have htail (x : ℝ) : ∫ w in Ioi x, D w = J-P x :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hP y) (hi x) hlim
  have hrep : reconstructed M D = fun x => M^2*Real.exp (P x-J) := by
    funext x
    unfold reconstructed
    rw [htail]
    congr 2
    ring
  constructor
  · intro x
    unfold reconstructed
    positivity
  constructor
  · intro x
    rw [hrep]
    have hd := ((hP x).sub_const J).exp.const_mul (M^2)
    convert hd using 1 <;> ring
  · rw [hrep]
    have hzero : Tendsto (fun x => P x-J) atTop (𝓝 0) := by
      simpa using hlim.sub_const J
    have hExp := (Real.continuous_exp.continuousAt.tendsto.comp hzero).const_mul (M^2)
    simpa [Function.comp_def] using hExp

theorem coupling_unique (M : ℝ) (hM : M ≠ 0) (D F : ℝ → ℝ)
    (hi : ∀ x : ℝ, IntegrableOn D (Ioi x))
    (hF : ∀ x, 0 < F x)
    (hode : ∀ x, HasDerivAt F (D x*F x) x)
    (hlim : Tendsto F atTop (𝓝 (M^2))) :
    F = reconstructed M D := by
  have hM2 : 0 < M^2 := by positivity
  have hLog (x : ℝ) : HasDerivAt (fun y => Real.log (F y)) (D x) x := by
    have hd := (Real.hasDerivAt_log (hF x).ne').comp x (hode x)
    have he : (F x)⁻¹ * (D x * F x) = D x := by
      field_simp [(hF x).ne']
    simpa only [Function.comp_def, he] using hd
  have hLogLim : Tendsto (fun x => Real.log (F x)) atTop (𝓝 (Real.log (M^2))) :=
    (Real.continuousAt_log hM2.ne').tendsto.comp hlim
  funext x
  have htail : ∫ w in Ioi x, D w = Real.log (M^2)-Real.log (F x) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hLog y) (hi x) hLogLim
  have he : Real.log (F x) = Real.log (M^2)-(∫ w in Ioi x, D w) := by linarith
  calc
    F x = Real.exp (Real.log (F x)) := (Real.exp_log (hF x)).symm
    _ = Real.exp (Real.log (M^2)-(∫ w in Ioi x, D w)) := by rw [he]
    _ = reconstructed M D x := by
      unfold reconstructed
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hM2]

theorem reconstruction_exists_unique (M : ℝ) (hM : M ≠ 0) (D : ℝ → ℝ)
    (hc : Continuous D) (hi : ∀ x : ℝ, IntegrableOn D (Ioi x)) :
    ∃! F : ℝ → ℝ, (∀ x, 0 < F x) ∧
      (∀ x, HasDerivAt F (D x*F x) x) ∧ Tendsto F atTop (𝓝 (M^2)) := by
  refine ⟨reconstructed M D,coupling_reconstruction M hM D hc hi,?_⟩
  intro F hF
  exact coupling_unique M hM D F hi hF.1 hF.2.1 hF.2.2

end Manuscript15.EWScalarTensorIntegral
#print axioms Manuscript15.EWScalarTensorIntegral.coupling_reconstruction
#print axioms Manuscript15.EWScalarTensorIntegral.coupling_unique
#print axioms Manuscript15.EWScalarTensorIntegral.reconstruction_exists_unique
