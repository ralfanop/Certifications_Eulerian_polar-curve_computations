import Manuscript15.MaxwellLpCoercivity
import Manuscript15.MaxwellOperatorHolomorphy
noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped BoundedContinuousFunction
namespace Manuscript15.MaxwellCombined
open Manuscript15.MaxwellSobolev
open Manuscript15.MaxwellLpCoercivity
open Manuscript15.MaxwellOperatorHolomorphy
def sandwich (T : H1 →L[ℂ] Manuscript15.MaxwellSobolev.L2) :
    (Manuscript15.MaxwellSobolev.L2 →L[ℂ] Manuscript15.MaxwellSobolev.L2) →L[ℂ] (H1 →L[ℂ] H1) :=
  ((ContinuousLinearMap.compL ℂ H1 Manuscript15.MaxwellSobolev.L2 H1) T.adjoint).comp
    ((ContinuousLinearMap.compL ℂ H1 Manuscript15.MaxwellSobolev.L2 Manuscript15.MaxwellSobolev.L2).flip T)
def firstMap : Manuscript15.MaxwellSobolev.Linfty →L[ℂ] (H1 →L[ℂ] H1) := (sandwich D).comp multiplier
def secondMap : Manuscript15.MaxwellSobolev.Linfty →L[ℂ] (H1 →L[ℂ] H1) := (sandwich J).comp multiplier
theorem firstMap_apply (f : Manuscript15.MaxwellSobolev.Linfty) :
    firstMap f=D.adjoint.comp ((multiplier f).comp D) := rfl
theorem secondMap_apply (f : Manuscript15.MaxwellSobolev.Linfty) :
    secondMap f=J.adjoint.comp ((multiplier f).comp J) := rfl
def family (psi c : BCF) (k : ℝ) (mu : ℂ) : H1 →L[ℂ] H1 :=
  pencil (coefficient (negative psi mu)) (coefficient (potential psi c k mu))
theorem family_entire (psi c : BCF) (k : ℝ) :
    Differentiable ℂ (family psi c k) := by
  exact operator_entire firstMap secondMap psi c k
def strip : Set ℂ := {mu | |mu.im| < 1/4}
theorem family_inverse_on (psi c : BCF) (k : ℝ)
    (m : ℂ → ℝ)
    (hm : ∀ mu ∈ strip, 0 < m mu)
    (hf : ∀ mu ∈ strip, ∀ᵐ x ∂volume, m mu ≤ (coefficient (negative psi mu) x).re)
    (hg : ∀ mu ∈ strip, ∀ᵐ x ∂volume, m mu ≤ (coefficient (potential psi c k mu) x).re) :
    DifferentiableOn ℂ (fun mu => Ring.inverse (family psi c k mu)) strip := by
  apply inverse_on _ _ (family_entire psi c k).differentiableOn
  intro mu hmu
  let e := complexInverse (family psi c k mu)
    (coercive_bijection _ _ (m mu) (hm mu hmu) (hf mu hmu) (hg mu hmu))
  exact ⟨e,rfl⟩
theorem inverse_bound_strip (psi c : BCF) (k : ℝ) (mu : ℂ) (m : ℝ) (hm : 0 < m)
    (hf : ∀ᵐ x ∂volume, m ≤ (coefficient (negative psi mu) x).re)
    (hg : ∀ᵐ x ∂volume, m ≤ (coefficient (potential psi c k mu) x).re) :
    ‖(complexInverse (family psi c k mu)
      (coercive_bijection _ _ m hm hf hg)).symm.toContinuousLinearMap‖ ≤ m⁻¹ :=
  inverse_norm _ _ m hm hf hg
end Manuscript15.MaxwellCombined
#print axioms Manuscript15.MaxwellCombined.firstMap_apply
#print axioms Manuscript15.MaxwellCombined.secondMap_apply
#print axioms Manuscript15.MaxwellCombined.family_entire
#print axioms Manuscript15.MaxwellCombined.family_inverse_on
#print axioms Manuscript15.MaxwellCombined.inverse_bound_strip
