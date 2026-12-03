import Manuscript15.PeriodicPhysicalWeakDomain20261202
import Manuscript15.PeriodicSecondWeakDomain20261202

noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicPhysicalSecondDomain20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeakFourierDomain20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicSecondWeakDomain20261202
variable (T : ℝ) [Fact (0 < T)]

def physicalSecondModes (u w : CircleL2 T) : Prop :=
  ∀ n : ℤ, fourierEquiv T w n =
    c T ^ 2 * (-(n:ℂ)^2*fourierEquiv T u n)

theorem second_rescale (u w : CircleL2 T) :
    physicalSecondModes T u w ↔ secondModes T u ((c T ^ 2)⁻¹ • w) := by
  have hc : c T ^ 2 ≠ 0 := pow_ne_zero _ (c_ne_zero T)
  constructor
  · intro h n
    rw [repr_smul,h n,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  · intro h n
    have hh := h n
    rw [repr_smul] at hh
    calc
      _ = c T^2*((c T^2)⁻¹*fourierEquiv T w n) := by
        rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
      _ = _ := by rw [hh]

theorem physical_first_scale (u v : CircleL2 T) (h : weakModes T u v) :
    physicalModes T u (c T • v) := by
  intro n
  rw [repr_smul,h n]

theorem physical_second_scale (u v : CircleL2 T) (h : weakModes T u v) :
    physicalModes T (c T • u) (c T^2 • v) := by
  intro n
  rw [repr_smul,repr_smul,h n]
  ring

theorem physicalSecond_iff (u w : CircleL2 T) :
    physicalSecondModes T u w ↔
      ∃ v : CircleL2 T, physicalModes T u v ∧ physicalModes T v w := by
  constructor
  · intro h
    have h' := (second_rescale T u w).1 h
    obtain ⟨v,hv,hw⟩ := (secondModes_iff T u _).1 h'
    refine ⟨c T • v,physical_first_scale T u v hv,?_⟩
    have hs := physical_second_scale T v _ hw
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 (c_ne_zero T)),one_smul] at hs
    exact hs
  · rintro ⟨v,hv,hw⟩ n
    rw [hw n,hv n]
    calc
      _ = c T^2*Complex.I^2*(n:ℂ)^2*fourierEquiv T u n := by ring
      _ = _ := by rw [Complex.I_sq]; ring

theorem physicalSecond_unique (u w q : CircleL2 T)
    (hw : physicalSecondModes T u w) (hq : physicalSecondModes T u q) : w=q := by
  apply (fourierEquiv T).injective
  ext n
  exact (hw n).trans (hq n).symm

end Manuscript15.PeriodicPhysicalSecondDomain20261202
#print axioms Manuscript15.PeriodicPhysicalSecondDomain20261202.second_rescale
#print axioms Manuscript15.PeriodicPhysicalSecondDomain20261202.physical_first_scale
#print axioms Manuscript15.PeriodicPhysicalSecondDomain20261202.physical_second_scale
#print axioms Manuscript15.PeriodicPhysicalSecondDomain20261202.physicalSecond_iff
#print axioms Manuscript15.PeriodicPhysicalSecondDomain20261202.physicalSecond_unique
