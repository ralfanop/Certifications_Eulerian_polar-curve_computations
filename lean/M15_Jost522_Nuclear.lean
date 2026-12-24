import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A norm-summable rank-one presentation. On a complex Hilbert space such a
presentation is the usual nuclear/trace-class sufficient condition. In this
file the trace is relative to the displayed presentation; no unproved
identification with a particular outgoing kernel is asserted. -/
noncomputable section
set_option linter.unusedSectionVars false
open ContinuousLinearMap
namespace M15.Jost522.Fredholm

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

structure NuclearPresentation where
  u : ℕ → E
  ell : ℕ → E →L[ℂ] ℂ
  summable_mass : Summable (fun j => ‖ell j‖ * ‖u j‖)

namespace NuclearPresentation
variable {E}
variable (P : NuclearPresentation E)

def mass : ℝ := ∑' j, ‖P.ell j‖ * ‖P.u j‖

def term (j : ℕ) : E →L[ℂ] E := (P.ell j).smulRight (P.u j)

theorem term_norm (j : ℕ) : ‖P.term j‖ = ‖P.ell j‖ * ‖P.u j‖ :=
  norm_smulRight_apply _ _

theorem term_summable_norm : Summable (fun j => ‖P.term j‖) := by
  simpa only [term_norm] using P.summable_mass

def operator : E →L[ℂ] E := ∑' j, P.term j

theorem operator_norm_bound : ‖P.operator‖ ≤ P.mass := by
  unfold operator mass
  simpa only [term_norm] using norm_tsum_le_tsum_norm P.term_summable_norm

theorem mass_nonneg : 0 ≤ P.mass :=
  tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

def powerTrace (T : E →L[ℂ] E) (n : ℕ) : ℂ :=
  ∑' j, P.ell j ((T^n) (P.u j))

theorem trace_term_bound (T : E →L[ℂ] E) (n j : ℕ) :
    ‖P.ell j ((T^n) (P.u j))‖ ≤ ‖T‖^n * (‖P.ell j‖ * ‖P.u j‖) := by
  calc
    _ ≤ ‖P.ell j‖ * ‖(T^n) (P.u j)‖ := le_opNorm _ _
    _ ≤ ‖P.ell j‖ * (‖T^n‖ * ‖P.u j‖) :=
      mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖P.ell j‖ * (‖T‖^n * ‖P.u j‖) := by
      gcongr
      exact norm_pow_le T n
    _ = _ := by ring

theorem trace_norm_summable (T : E →L[ℂ] E) (n : ℕ) :
    Summable (fun j => ‖P.ell j ((T^n) (P.u j))‖) :=
  Summable.of_norm_bounded _ (P.summable_mass.mul_left (‖T‖^n))
    (fun j => by simpa only [norm_norm] using P.trace_term_bound T n j)

theorem powerTrace_bound (T : E →L[ℂ] E) (n : ℕ) :
    ‖P.powerTrace T n‖ ≤ ‖T‖^n * P.mass := by
  unfold powerTrace mass
  refine (norm_tsum_le_tsum_norm (P.trace_norm_summable T n)).trans ?_
  rw [← tsum_mul_left]
  exact (P.trace_norm_summable T n).tsum_le_tsum
    (P.trace_term_bound T n) (P.summable_mass.mul_left _)

-- This is precisely the power-trace series for the chosen presentation:
-- the zeroth index denotes the first power of B, not the identity's trace.
def traceCoefficient (n : ℕ) : ℂ := P.powerTrace P.operator n

theorem trace_coefficient_bound (n : ℕ) :
    ‖P.traceCoefficient n‖ ≤ P.mass * ‖P.operator‖^n := by
  rw [mul_comm]
  exact P.powerTrace_bound P.operator n

theorem reflected_trace_bound (n : ℕ) :
    ‖2 * (P.traceCoefficient n).re‖ ≤ (2 * P.mass) * ‖P.operator‖^n := by
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ‖P.traceCoefficient n‖ := by
      gcongr
      exact Complex.abs_re_le_norm _
    _ ≤ 2 * (P.mass * ‖P.operator‖^n) := by gcongr; exact P.trace_coefficient_bound n
    _ = _ := by ring

end NuclearPresentation

-- The weighted operator equation at real regular centres, valid in any ring.
-- The inverse is explicitly a two-sided inverse, not a totalized inverse.
theorem shifted_factorization {R : Type*} [Ring R] (Iminus B Q : R)
    (hQ : Iminus * Q = 1) :
    Iminus * (1 - Q * B) = Iminus - B := by
  rw [mul_sub, mul_one, ← mul_assoc, hQ, one_mul]

end M15.Jost522.Fredholm
