import M15_Jost522_HilbertTrace
import Mathlib.Tactic.Linarith

/-! Product of two Hilbert--Schmidt factors expressed in a countable Hilbert
basis. The two square-summability hypotheses are explicit. This is the
trace-class criterion used for the weighted outgoing Green kernel. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped InnerProductSpace
open ContinuousLinearMap
namespace M15.Jost522.Fredholm
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

def hsProductPresentation (b : HilbertBasis ℕ ℂ F)
    (A : F →L[ℂ] E) (B : E →L[ℂ] F)
    (hA : Summable fun j => ‖A (b j)‖^2)
    (hB : Summable fun j => ‖(innerSL ℂ (b j)).comp B‖^2) :
    NuclearPresentation E where
  u j := A (b j)
  ell j := (innerSL ℂ (b j)).comp B
  summable_mass := by
    refine Summable.of_norm_bounded _ ((hB.add hA).mul_left (1/2:ℝ)) (fun j => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖(innerSL ℂ (b j)).comp B‖-‖A (b j)‖)]

theorem hs_product_operator (b : HilbertBasis ℕ ℂ F)
    (A : F →L[ℂ] E) (B : E →L[ℂ] F)
    (hA : Summable fun j => ‖A (b j)‖^2)
    (hB : Summable fun j => ‖(innerSL ℂ (b j)).comp B‖^2) :
    (hsProductPresentation b A B hA hB).operator = A.comp B := by
  ext x
  rw [(hsProductPresentation b A B hA hB).operator_apply]
  have h := A.hasSum (b.hasSum_repr (B x))
  simpa [hsProductPresentation, b.repr_apply_apply, map_smul] using h.tsum_eq

end M15.Jost522.Fredholm
