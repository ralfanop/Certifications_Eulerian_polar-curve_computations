import M15_Jost522_Nuclear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.NormedSpace.OperatorNorm.Mul

/-! The genuine bounded-operator Neumann resolvent and trace series.
The trace functional is built and bounded from the nuclear presentation,
not assumed as an axiom. -/
noncomputable section
set_option linter.unusedSectionVars false
open ContinuousLinearMap
namespace M15.Jost522.Fredholm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

namespace NuclearPresentation
variable (P : NuclearPresentation E)

def traceMap : (E →L[ℂ] E) →ₗ[ℂ] ℂ where
  toFun T := ∑' j, P.ell j (T (P.u j))
  map_add' T S := by
    simp only [ContinuousLinearMap.add_apply, map_add]
    have hT := (P.trace_norm_summable T 1).of_norm
    have hS := (P.trace_norm_summable S 1).of_norm
    simp only [pow_one] at hT hS
    exact hT.tsum_add hS
  map_smul' c T := by
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    rw [tsum_mul_left]

theorem traceMap_norm (T : E →L[ℂ] E) : ‖P.traceMap T‖ ≤ P.mass * ‖T‖ := by
  simpa [traceMap, powerTrace, mul_comm] using P.powerTrace_bound T 1

def traceCLM : (E →L[ℂ] E) →L[ℂ] ℂ :=
  P.traceMap.mkContinuous P.mass P.traceMap_norm

theorem traceCLM_power (n : ℕ) : P.traceCLM (P.operator^n) = P.traceCoefficient n := rfl

def neumann (z : ℂ) : E →L[ℂ] E := ∑' n : ℕ, (z • P.operator)^n

theorem neumann_inverse (z : ℂ) (hz : ‖z‖*‖P.operator‖ < 1) :
    (1-z • P.operator)*P.neumann z = 1 ∧
    P.neumann z*(1-z • P.operator) = 1 := by
  have h : ‖z • P.operator‖ < 1 := (ContinuousLinearMap.opNorm_smul_le z P.operator).trans_lt hz
  exact ⟨mul_neg_geom_series _ h,geom_series_mul_neg _ h⟩

theorem neumann_trace_series (z : ℂ) (hz : ‖z‖*‖P.operator‖ < 1) :
    P.traceCLM (P.neumann z) = ∑' n : ℕ, z^n * P.traceCoefficient n := by
  have h : ‖z • P.operator‖ < 1 := (ContinuousLinearMap.opNorm_smul_le z P.operator).trans_lt hz
  unfold neumann
  rw [P.traceCLM.map_tsum (summable_geometric_of_norm_lt_one h)]
  apply tsum_congr
  intro n
  rw [smul_pow, map_smul, P.traceCLM_power, smul_eq_mul]

theorem shifted_operator_equation (z : ℂ) (hz : ‖z‖*‖P.operator‖ < 1) :
    (1-z • P.operator)*(P.neumann z*P.operator) = P.operator := by
  rw [← mul_assoc,(P.neumann_inverse z hz).1,one_mul]

end NuclearPresentation
end M15.Jost522.Fredholm
