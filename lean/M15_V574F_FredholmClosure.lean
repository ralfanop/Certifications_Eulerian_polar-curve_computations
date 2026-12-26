import M15_V574F_PhysicalPencil
import M15_V574D_SignedEntire
import M15_V574E_AnalyticScattering

noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (k : UpperWave) (base : Profile)
local notation "H" => Ltwo base.measure
local notation "Op" => H →L[ℂ] H

theorem physical_entire_det_exists_unique {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (σ : ℝ) (z : ℂ) :
    ∃! F : ℂ → ℂ, Differentiable ℂ F ∧
      F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • physicalOperator k base σ z)) := by
  refine ⟨scaledMinorDet k base σ z,⟨scaledMinorDet_entire k base σ z,(physical_det_germ k base e hi σ z).symm⟩,?_⟩
  intro F hF
  exact physical_det_unique_entire k base e hi σ z F hF.1 hF.2

theorem physical_entire_det_at_one {ι : Type*} (e : HilbertBasis ι ℂ H)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • physicalOperator k base σ z))) :
    F 1 = determinant k base σ z := by
  by_cases hi : 0 < k.q.im
  · rw [physical_det_unique_entire k base e hi σ z F hF hg,scaledMinorDet_one]
  · have hz : k.q.im = 0 := le_antisymm (le_of_not_gt hi) k.im_nonneg
    have hq : (k.q.re:ℂ) = k.q := by apply Complex.ext <;> simp [hz]
    have hr : k.q.re ≠ 0 := by
      intro h
      apply k.nonzero
      rw [← hq,h,Complex.ofReal_zero]
    have he : k = realWave k.q.re hr := by
      cases k
      simp only [realWave]
      congr
      exact hq.symm
    rw [he,realWave_operator] at hg
    rw [Parametric.General.signedPhysicalDet_unique_entire base _ _ e σ z F hF hg,
      Parametric.General.signedScaledDet_one]
    conv_rhs => rw [he,realWave_det]

theorem physical_entire_det_wronskian {ι : Type*} (e : HilbertBasis ι ℂ H)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • physicalOperator k base σ z))) (x : ℝ) :
    wronskian k base σ z x = 2*Complex.I*k.q*F 1 := by
  rw [physical_entire_det_at_one k base e σ z F hF hg,wronskian_identity]

theorem physical_entire_det_regular {ι : Type*} (e : HilbertBasis ι ℂ H)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • physicalOperator k base σ z))) :
    IsUnit (1+physicalOperator k base σ z : Op) ↔ F 1 ≠ 0 := by
  rw [physical_entire_det_at_one k base e σ z F hF hg,physical_pencil_unit_iff_det]

end M15.Jost522.Fredholm.ComplexWave

namespace M15.Normalized
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
local notation "P" n => Generator.scatteringProfile (normalizedGenerator n)

theorem normalized_complex_pencil_regular (n : ℕ) (k : UpperWave) (σ : ℝ) (z : ℂ) (x : ℝ) :
    IsUnit (1+physicalOperator k (P n) σ z) ↔ wronskian k (P n) σ z x ≠ 0 :=
  physical_pencil_unit_iff_wronskian k (P n) σ z x

theorem normalized_complex_pencil_null (n : ℕ) (k : UpperWave) (σ : ℝ) (z : ℂ) (x : ℝ) :
    (∃ f : Ltwo (P n).measure, f ≠ 0 ∧ (1+physicalOperator k (P n) σ z) f = 0) ↔
      wronskian k (P n) σ z x = 0 :=
  physical_pencil_null_iff_wronskian_zero k (P n) σ z x

theorem normalized_complex_fredholm_det {ι : Type*} (n : ℕ) (k : UpperWave)
    (e : HilbertBasis ι ℂ (Ltwo (P n).measure)) (σ : ℝ) (z : ℂ) (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • physicalOperator k (P n) σ z))) :
    F 1 = 1+∑' j : ℕ, physicalTerm k (P n) σ z j := by
  rw [physical_entire_det_at_one k (P n) e σ z F hF hg,determinant_full_minors]

end M15.Normalized
