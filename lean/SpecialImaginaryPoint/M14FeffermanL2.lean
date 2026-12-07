import SpecialImaginaryPoint.M14FeffermanGlobal

/-! M14.130, Proposition 5.7: actual Hilbert-space pullback of the
author's global circle/quaternion map. Reuse Mathlib's measure-preserving
composition isometry. No new proof of the classical Lp isometry theorem.
The differential graph/domain identification is a separate obligation. -/
noncomputable section
namespace Manuscript14.FeffermanL2
open Manuscript14.FeffermanGlobal M14.EulerianSpin MeasureTheory
open scoped Quaternion ENNReal
local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩

abbrev H (mu : Measure C) := Lp ℂ 2 (mu.prod quaternionHaar)

theorem inverse_measurePreserving (mu : Measure C) :
    MeasurePreserving phiInv (mu.prod quaternionHaar) (mu.prod quaternionHaar) := by
  refine ⟨phiInv_continuous.measurable, ?_⟩
  calc
    (mu.prod quaternionHaar).map phiInv =
        ((mu.prod quaternionHaar).map phi).map phiInv := by rw [phi_measure]
    _ = (mu.prod quaternionHaar).map (phiInv ∘ phi) :=
      Measure.map_map phiInv_continuous.measurable phi_continuous.measurable
    _ = mu.prod quaternionHaar := by
      have h : phiInv ∘ phi = id := funext phi_left_inverse
      rw [h,Measure.map_id]

def U (mu : Measure C) : H mu →ₗᵢ[ℂ] H mu :=
  Lp.compMeasurePreservingₗᵢ ℂ phi (phi_measurePreserving mu)

def V (mu : Measure C) : H mu →ₗᵢ[ℂ] H mu :=
  Lp.compMeasurePreservingₗᵢ ℂ phiInv (inverse_measurePreserving mu)

theorem U_rep (mu : Measure C) (f : H mu) :
    U mu f =ᵐ[mu.prod quaternionHaar] f ∘ phi :=
  Lp.coeFn_compMeasurePreserving f (phi_measurePreserving mu)

theorem V_rep (mu : Measure C) (f : H mu) :
    V mu f =ᵐ[mu.prod quaternionHaar] f ∘ phiInv :=
  Lp.coeFn_compMeasurePreserving f (inverse_measurePreserving mu)

theorem V_U (mu : Measure C) (f : H mu) : V mu (U mu f)=f := by
  change Lp.compMeasurePreserving phiInv (inverse_measurePreserving mu)
    (Lp.compMeasurePreserving phi (phi_measurePreserving mu) f)=f
  rw [← Lp.compMeasurePreserving_comp_apply f (phi_measurePreserving mu)
    (inverse_measurePreserving mu)]
  have h : phi ∘ phiInv = id := funext phi_right_inverse
  simp only [h,Lp.compMeasurePreserving_id_apply]

theorem U_V (mu : Measure C) (f : H mu) : U mu (V mu f)=f := by
  change Lp.compMeasurePreserving phi (phi_measurePreserving mu)
    (Lp.compMeasurePreserving phiInv (inverse_measurePreserving mu) f)=f
  rw [← Lp.compMeasurePreserving_comp_apply f (inverse_measurePreserving mu)
    (phi_measurePreserving mu)]
  have h : phiInv ∘ phi = id := funext phi_left_inverse
  simp only [h,Lp.compMeasurePreserving_id_apply]

def unitary (mu : Measure C) : H mu ≃ₗᵢ[ℂ] H mu :=
  { toLinearEquiv :=
      { toLinearMap := (U mu).toLinearMap
        invFun := V mu
        left_inv := V_U mu
        right_inv := U_V mu }
    norm_map' := (U mu).norm_map }

theorem unitary_inner (mu : Measure C) (f g : H mu) :
    inner ℂ (unitary mu f) (unitary mu g) = inner ℂ f g :=
  (unitary mu).inner_map_map f g

/-- The original axial observable is fixed by the actual Hilbert
pullback, for every square-integrable representative of that form. -/
theorem axial_fixed (mu : Measure C) (g : ℝ → ℂ)
    (hg : MemLp (fun p : C × Q => g (axial p.2)) 2 (mu.prod quaternionHaar)) :
    U mu (hg.toLp _) = hg.toLp _ := by
  change Lp.compMeasurePreserving phi (phi_measurePreserving mu) (hg.toLp _) = hg.toLp _
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  filter_upwards [(hg.comp_measurePreserving (phi_measurePreserving mu)).coeFn_toLp,
    hg.coeFn_toLp] with p hp hq
  rw [hp,hq]
  exact congrArg g (phi_axial_invariant p)

#print axioms Manuscript14.FeffermanL2.inverse_measurePreserving
#print axioms Manuscript14.FeffermanL2.U_rep
#print axioms Manuscript14.FeffermanL2.V_rep
#print axioms Manuscript14.FeffermanL2.V_U
#print axioms Manuscript14.FeffermanL2.U_V
#print axioms Manuscript14.FeffermanL2.unitary_inner
#print axioms Manuscript14.FeffermanL2.axial_fixed
end Manuscript14.FeffermanL2
