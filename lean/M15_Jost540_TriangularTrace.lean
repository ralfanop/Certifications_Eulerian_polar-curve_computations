import M15_Jost540_CycleTrace
import M15_Jost522_PaisKernel

/-! The Volterra part of the phase-conjugated outgoing kernel is strictly
triangular, so every higher operator power has vanishing trace. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm
namespace BoundedKernel

variable (K : BoundedKernel) (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem upper_power_zero (h : ∀ x y : ℝ, y ≤ x → K.k x y = 0)
    (n : ℕ) (x y : ℝ) (hxy : y ≤ x) : (K.positivePower ν n).k x y = 0 := by
  induction n generalizing x y with
  | zero => exact h x y hxy
  | succ n ih =>
    change (∫ z, (K.positivePower ν n).k x z * K.k z y ∂ν) = 0
    rw [show (fun z => (K.positivePower ν n).k x z * K.k z y) = fun _ => 0 from ?_, integral_zero]
    funext z
    by_cases hz : z ≤ x
    · rw [ih x z hz,zero_mul]
    · rw [h z y (hxy.trans (le_of_not_ge hz)),mul_zero]

theorem upper_trace_ge_two [Nontrivial (Ltwo ν)] {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo ν))
    (h : ∀ x y : ℝ, y ≤ x → K.k x y = 0) (n : ℕ) :
    (∑' j, ⟪e j,(K.op ν ^ (n+2)) (e j)⟫_ℂ) = 0 := by
  rw [K.trace_power_ge_two ν e]
  simp_rw [K.upper_power_zero ν h (n+1) _ _ le_rfl,integral_zero]

end BoundedKernel
namespace Eulerian

def concreteVolterraKernel (σ : ℝ) (z : ℂ) : BoundedKernel where
  k x y := gapKernel x y * couplingWeight σ z y
  measurable_k := gapKernel_cont.stronglyMeasurable.mul
    ((couplingWeight_cont σ z).stronglyMeasurable.comp_measurable measurable_snd)
  bound := 1+‖(σ:ℂ)*z‖
  bound_nonneg := by positivity
  norm_le x y := by
    rw [norm_mul]
    exact (mul_le_mul (gapKernel_norm x y) (couplingWeight_norm σ z y)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem concrete_volterra_higher_traces {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) (n : ℕ) :
    (∑' j, ⟪e j,((concreteVolterraKernel σ z).op potential.measure^(n+2)) (e j)⟫_ℂ) = 0 :=
  (concreteVolterraKernel σ z).upper_trace_ge_two potential.measure e
    (fun x y h => by change gapKernel x y * couplingWeight σ z y = 0; rw [gapKernel_below h,zero_mul]) n

end Eulerian
end M15.Jost522.Fredholm
