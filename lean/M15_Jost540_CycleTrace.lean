import M15_Jost540_BoundedKernel
import M15_Jost522_ConcreteFirstTrace

/-! For the actual outgoing pencil, the operator trace of every positive
power equals its iterated cyclic kernel integral. The iterated kernels are
constructed by integration, not provided as assumptions. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm
namespace BoundedKernel
variable (K L : BoundedKernel) (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem trace_product {κ : Type*} [Nontrivial (Ltwo ν)]
    (e : HilbertBasis κ ℂ (Ltwo ν)) :
    (∑' j, ⟪e j,(K.op ν * L.op ν) (e j)⟫_ℂ) =
      ∫ x, ∫ y, K.k x y * L.k y x ∂ν ∂ν := by
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Countable κ := countable_orthonormal_index e e.orthonormal
  have h := L2Kernel.trace_adjoint_product e e (K.toL2 ν) (L.starKernel.toL2 ν)
  change (∑' j, ⟪e j,(K.op ν * (L.starKernel.op ν).adjoint) (e j)⟫_ℂ) =
    (∫ x, ∫ y, K.k x y * conj (conj (L.k y x)) ∂ν ∂ν) at h
  rw [L.starKernel_op ν,adjoint_adjoint] at h
  simpa only [Complex.conj_conj] using h

-- The index 0 means K itself (one kernel factor).
def positivePower : ℕ → BoundedKernel
  | 0 => K
  | n+1 => (positivePower n).compose K ν

theorem positivePower_op (n : ℕ) :
    (K.positivePower ν n).op ν = K.op ν ^ (n+1) := by
  induction n with
  | zero => simp [positivePower]
  | succ n ih =>
    rw [positivePower,compose_op,ih]
    exact (pow_succ _ (n+1)).symm

theorem positivePower_diagonal (n : ℕ) (x : ℝ) :
    (K.positivePower ν (n+1)).k x x =
      ∫ y, (K.positivePower ν n).k x y * K.k y x ∂ν :=
  rfl

theorem trace_power_ge_two {κ : Type*} [Nontrivial (Ltwo ν)]
    (e : HilbertBasis κ ℂ (Ltwo ν)) (n : ℕ) :
    (∑' j, ⟪e j,(K.op ν ^ (n+2)) (e j)⟫_ℂ) =
      ∫ x, (K.positivePower ν (n+1)).k x x ∂ν := by
  have h := (K.positivePower ν n).trace_product K ν e
  rw [positivePower_op,← pow_succ] at h
  exact h

end BoundedKernel

namespace Eulerian

def concreteBoundedKernel (σ : ℝ) (z : ℂ) : BoundedKernel where
  k x y := freeGreen x y * couplingWeight σ z y
  measurable_k := by
    have hg : Continuous (fun xy : ℝ × ℝ => freeGreen xy.1 xy.2) := by
      unfold freeGreen waveKernel
      fun_prop
    exact hg.stronglyMeasurable.mul
      ((couplingWeight_cont σ z).stronglyMeasurable.comp_measurable measurable_snd)
  bound := (1+‖(σ:ℂ)*z‖)/2
  bound_nonneg := by positivity
  norm_le x y := by
    rw [norm_mul,freeGreen_abs]
    linarith [couplingWeight_norm σ z y]

theorem concreteBoundedKernel_op (σ : ℝ) (z : ℂ) :
    (concreteBoundedKernel σ z).op potential.measure = potential.G * couplingOp σ z := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (((concreteBoundedKernel σ z).toL2 potential.measure).operator_ae f).trans
    (concrete_pencil_kernel σ z f).symm

-- Cyclic integral with n+1 factors, including the first diagonal trace.
def concreteCycle (σ : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∫ x, ((concreteBoundedKernel σ z).positivePower potential.measure n).k x x ∂potential.measure

theorem concrete_cycle_first (σ : ℝ) (z : ℂ) :
    concreteCycle σ z 0 = fullFredholmTerm 0 potential.measure (couplingWeight σ z) :=
  (fullFredholmTerm_first potential.measure (couplingWeight σ z)).symm

theorem concrete_all_power_traces {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) (n : ℕ) :
    (∑' j, ⟪e j,((potential.G * couplingOp σ z)^(n+1)) (e j)⟫_ℂ) =
      concreteCycle σ z n := by
  cases n with
  | zero =>
    rw [pow_one,concrete_cycle_first]
    exact concrete_first_minor_trace e σ z
  | succ n =>
    rw [← concreteBoundedKernel_op σ z]
    exact (concreteBoundedKernel σ z).trace_power_ge_two potential.measure e n

theorem concrete_cycle_basis_independent {ι κ : Type*}
    (e : HilbertBasis ι ℂ (Ltwo potential.measure))
    (b : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) (n : ℕ) :
    (∑' j, ⟪e j,((potential.G * couplingOp σ z)^(n+1)) (e j)⟫_ℂ) =
      ∑' j, ⟪b j,((potential.G * couplingOp σ z)^(n+1)) (b j)⟫_ℂ := by
  rw [concrete_all_power_traces,concrete_all_power_traces]

end Eulerian
end M15.Jost522.Fredholm
