import M15_Jost540_CycleTrace
import M15_Jost522_AbsoluteConvergence

/-! Matching the genuine operator trace-log coefficients with the cyclic
kernel integrals at all orders. The local trace-log is absolutely convergent
by the prior genuine Eulerian norm-smallness theorem. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm

variable {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure))

theorem concrete_pencil_eq (σ : ℝ) (z : ℂ) :
    1 - line potential.G potential.V potential.Wop σ z = -(potential.G * couplingOp σ z) := by
  rw [couplingOp_eq]
  simp [line]

theorem concrete_cycle_log_term (σ : ℝ) (z : ℂ) (n : ℕ) :
    absoluteLogTerm b (1-line potential.G potential.V potential.Wop σ z) n =
      (-1:ℂ)^n * concreteCycle σ z n / ((n+1:ℕ):ℂ) := by
  rw [concrete_pencil_eq,absoluteLogTerm,neg_pow]
  have he : ((-1: Ltwo potential.measure →L[ℂ] Ltwo potential.measure)^(n+1) *
      (potential.G * couplingOp σ z)^(n+1)) =
      ((-1:ℂ)^(n+1)) • (potential.G * couplingOp σ z)^(n+1) := by
    rw [show (-1: Ltwo potential.measure →L[ℂ] Ltwo potential.measure) =
      (-1:ℂ) • (1:Ltwo potential.measure →L[ℂ] Ltwo potential.measure) by simp,
      smul_pow,one_pow,smul_mul_assoc,one_mul]
  rw [he,trace_smul]
  have ht : tr b ((potential.G * couplingOp σ z)^(n+1)) = concreteCycle σ z n :=
    concrete_all_power_traces b σ z n
  rw [ht,pow_succ]
  ring

include b in
theorem concrete_cycle_log_summable (σ : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, Summable (fun n : ℕ =>
      ‖(-1:ℂ)^n * concreteCycle σ z n / ((n+1:ℕ):ℂ)‖) := by
  filter_upwards [concreteDet_converges b σ] with z hz
  simpa only [concrete_cycle_log_term b σ z] using hz

theorem concrete_det_eq_cycle_log (σ : ℝ) (z : ℂ) :
    concreteDet b σ z =
      Complex.exp (∑' n : ℕ, (-1:ℂ)^n * concreteCycle σ z n / ((n+1:ℕ):ℂ)) := by
  unfold concreteDet absolutePencilDet absoluteDet absoluteLog
  simp_rw [concrete_cycle_log_term b σ z]

end M15.Jost522.Fredholm.Eulerian
