import M15_Jost522_L2Kernel
import M15_Jost522_HSAdjointTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Trace of products of square-integrable integral kernels. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory ContinuousLinearMap
namespace M15.Jost522.Fredholm

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite ν]

namespace L2Kernel

theorem raw_norm_sq (K : L2Kernel μ ν) (f : Ltwo ν) :
    ‖K.operator f‖^2 = ∫ x, ‖K.raw f x‖^2 ∂μ := by
  rw [ltwo_norm_sq]
  apply integral_congr_ae
  filter_upwards [K.operator_raw_ae f] with x hx
  rw [hx]

theorem operator_inner_integral (A C : L2Kernel μ ν) (f : Ltwo ν) :
    ⟪C.operator f,A.operator f⟫_ℂ =
      ∫ x, conj (C.raw f x) * A.raw f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.operator_raw_ae f, C.operator_raw_ae f] with x hA hC
  rw [RCLike.inner_apply, hA, hC]
  exact mul_comm _ _

theorem row_inner_integral (A C : L2Kernel μ ν) (x : α) :
    ⟪A.row x,C.row x⟫_ℂ = ∫ y, A.k x y * conj (C.k x y) ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(A.row_mem x).coeFn_toLp, (C.row_mem x).coeFn_toLp] with y hA hC
  change A.row x y = conj (A.k x y) at hA
  change C.row x y = conj (C.k x y) at hC
  rw [RCLike.inner_apply, hA, hC]
  simp [mul_comm]

theorem hs_pair_integral {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Ltwo ν)) (A C : L2Kernel μ ν) :
    (∑' i, ⟪C.operator (b i), A.operator (b i)⟫_ℂ) =
      ∫ x, ∫ y, A.k x y * conj (C.k x y) ∂ν ∂μ := by
  let f := fun i x => conj (C.raw (b i) x) * A.raw (b i) x
  have hm (i : ι) : AEStronglyMeasurable (f i) μ :=
    ((Complex.continuous_conj.comp_stronglyMeasurable (C.raw_meas (b i))).mul
      (A.raw_meas (b i))).aestronglyMeasurable
  have hsqA (i : ι) : Integrable (fun x => ‖A.raw (b i) x‖^2) μ :=
    (A.raw_mem (b i)).integrable_norm_pow (p := 2) (by decide)
  have hsqC (i : ι) : Integrable (fun x => ‖C.raw (b i) x‖^2) μ :=
    (C.raw_mem (b i)).integrable_norm_pow (p := 2) (by decide)
  have hdom (i : ι) (x : α) :
      ‖f i x‖ ≤ (1/2:ℝ) * (‖A.raw (b i) x‖^2 + ‖C.raw (b i) x‖^2) := by
    dsimp [f]
    rw [norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖A.raw (b i) x‖-‖C.raw (b i) x‖)]
  have hd (i : ι) : Integrable (fun x => (1/2:ℝ) *
      (‖A.raw (b i) x‖^2 + ‖C.raw (b i) x‖^2)) μ :=
    ((hsqA i).add (hsqC i)).const_mul _
  have hi (i : ι) : Integrable (f i) μ :=
    (hd i).mono' (hm i) (Filter.Eventually.of_forall (hdom i))
  have hb := ((A.operator_hs b b.orthonormal).add (C.operator_hs b b.orthonormal)).mul_left (1/2:ℝ)
  have hsum : Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hb
    intro i
    calc
      _ ≤ ∫ x, (1/2:ℝ)*(‖A.raw (b i) x‖^2 + ‖C.raw (b i) x‖^2) ∂μ :=
        integral_mono (hi i).norm (hd i) (hdom i)
      _ = _ := by
        rw [integral_const_mul, integral_add (hsqA i) (hsqC i), ← A.raw_norm_sq, ← C.raw_norm_sq]
  have hpoint (x : α) : (∑' i, f i x) = ⟪A.row x,C.row x⟫_ℂ := by
    simpa only [f, raw, inner_conj_symm, mul_comm] using
      b.tsum_inner_mul_inner (A.row x) (C.row x)
  calc
    _ = ∑' i, ∫ x, f i x ∂μ := tsum_congr (fun i => operator_inner_integral A C (b i))
    _ = ∫ x, ∑' i, f i x ∂μ := integral_tsum_of_summable_integral_norm hi hsum
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => (hpoint x).trans (row_inner_integral A C x))

theorem trace_adjoint_product {ι κ : Type*} [Countable ι]
    [Nontrivial (Ltwo μ)]
    (b : HilbertBasis ι ℂ (Ltwo ν)) (e : HilbertBasis κ ℂ (Ltwo μ))
    (A C : L2Kernel μ ν) :
    (∑' j, ⟪e j,(A.operator.comp C.operator.adjoint) (e j)⟫_ℂ) =
      ∫ x, ∫ y, A.k x y * conj (C.k x y) ∂ν ∂μ := by
  rw [hs_adjoint_trace_formula b e _ _ (A.operator_hs b b.orthonormal)
    (C.operator_hs b b.orthonormal), hs_pair_integral b A C]

end L2Kernel
end M15.Jost522.Fredholm
