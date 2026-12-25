import M15_Jost540_ParamEntire

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


def concreteVolterraKernel (σ : ℝ) (z : ℂ) : BoundedKernel where
  k x y := gapKernel x y * (couplingWeight potential) σ z y
  measurable_k := gapKernel_cont.stronglyMeasurable.mul
    (((couplingWeight_cont potential) σ z).stronglyMeasurable.comp_measurable measurable_snd)
  bound := 1+‖(σ:ℂ)*z‖
  bound_nonneg := by positivity
  norm_le x y := by
    rw [norm_mul]
    exact (mul_le_mul (gapKernel_norm x y) ((couplingWeight_norm potential) σ z y)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem concrete_volterra_higher_traces {κ : Type*}
    (e : HilbertBasis κ ℂ (Ltwo potential.measure)) (σ : ℝ) (z : ℂ) (n : ℕ) :
    (∑' j, ⟪e j,(((concreteVolterraKernel potential) σ z).op potential.measure^(n+2)) (e j)⟫_ℂ) = 0 :=
  ((concreteVolterraKernel potential) σ z).upper_trace_ge_two potential.measure e
    (fun x y h => by change gapKernel x y * (couplingWeight potential) σ z y = 0; rw [gapKernel_below h,zero_mul]) n


end M15.Jost522.Fredholm.Parametric
