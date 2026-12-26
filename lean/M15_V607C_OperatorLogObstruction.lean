import M15_V607C_OperatorNonzero
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

noncomputable section
set_option maxHeartbeats 250000
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric Polynomial M15.Threshold
open scoped Topology
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def vectorPolyEval (a : ℕ → E) (D : ℕ) (t : ℝ) : E :=
  ∑ m ∈ Finset.range D, (t:ℂ)^m • a m

def expVectorHorner (a : ℕ → ℕ → E) (D : ℕ → ℕ) : ℕ → ℝ → E
  | 0,t => vectorPolyEval (a 0) (D 0) t
  | N+1,t => vectorPolyEval (a 0) (D 0) t+(expNeg t:ℂ) • expVectorHorner (fun j => a (j+1)) (fun j => D (j+1)) N t

def projectedPoly (φ : E →L[ℂ] ℂ) (a : ℕ → E) (D : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range D, Polynomial.C (φ (a m)).re * Polynomial.X^m

theorem project_vector_poly (φ : E →L[ℂ] ℂ) (a : ℕ → E) (D : ℕ) (t : ℝ) :
    (φ (vectorPolyEval a D t)).re = (projectedPoly φ a D).eval t := by
  simp only [vectorPolyEval,projectedPoly,map_sum,map_smul,smul_eq_mul,Polynomial.eval_finset_sum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  rw [show (∑ m ∈ Finset.range D, (t:ℂ)^m*φ (a m)).re =
      ∑ m ∈ Finset.range D, ((t:ℂ)^m*φ (a m)).re from map_sum Complex.reCLM _ _]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

theorem project_vector_horner (φ : E →L[ℂ] ℂ) (a : ℕ → ℕ → E) (D : ℕ → ℕ) (N : ℕ) (t : ℝ) :
    (φ (expVectorHorner a D N t)).re = expHorner (fun j => projectedPoly φ (a j) (D j)) N t := by
  induction N generalizing a D with
  | zero => exact project_vector_poly φ _ _ _
  | succ N ih =>
    simp only [expVectorHorner,expHorner,map_add,map_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [project_vector_poly,ih]

/-- An inverse-logarithmic operator-norm jump with nonzero limiting
operator excludes a finite vector-valued polynomial in the logarithm
at each radial order. -/
theorem vector_inverse_log_obstruction (F : ℝ → E) {L : E} (N : ℕ) (hL : L ≠ 0)
    (h : Tendsto (fun r => ((Real.log (1/r):ℂ)^2*((r:ℂ)^N)⁻¹) • F r)
      (𝓝[>] (0:ℝ)) (𝓝 L))
    (a : ℕ → ℕ → E) (D : ℕ → ℕ) (C : ℝ) :
    ¬ ∀ᶠ t in atTop, ‖F (expNeg t)-expVectorHorner a D N t‖ ≤ C*(expNeg t)^(N+1) := by
  obtain ⟨φ,hφ,hφL⟩ := exists_dual_vector ℂ L hL
  have hc := φ.continuous.continuousAt.tendsto.comp (h.comp expNeg_positive_limit)
  rw [hφL] at hc
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hr' : Tendsto (fun t => t^2*((φ (F (expNeg t))).re/(expNeg t)^N)) atTop (𝓝 ‖L‖) := by
    apply (by simpa only [Complex.ofReal_re] using hr : Tendsto _ atTop (𝓝 ‖L‖)).congr
    intro t
    have he : Real.log (1/expNeg t)=t := by simp [expNeg,one_div,← Real.exp_neg]
    change (φ (((Real.log (1/expNeg t):ℂ)^2*((expNeg t:ℂ)^N)⁻¹) • F (expNeg t))).re=_
    rw [he,map_smul,smul_eq_mul,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_inv,
      ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  intro herror
  apply finite_log_polynomial_obstruction_next_order (fun t => (φ (F (expNeg t))).re)
    (fun j => projectedPoly φ (a j) (D j)) N (norm_pos_iff.mpr hL).ne' hr' C
  filter_upwards [herror] with t ht
  rw [← project_vector_horner,← Complex.sub_re,← map_sub]
  calc
    _ ≤ ‖φ (F (expNeg t)-expVectorHorner a D N t)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖φ‖*‖F (expNeg t)-expVectorHorner a D N t‖ := φ.le_opNorm _
    _ ≤ _ := by simpa only [hφ,one_mul] using ht

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem half_regular_resolvent_log_polynomials_excluded (R : ℝ) (hR : 0 < R) (hn : 1 < n)
    {i j : ℤ} (hij : i ≠ j) (ha : g.zeroA (1/2) ≠ 0) (hb : g.zeroB (1/2) ≠ 0)
    (a : ℕ → ℕ → g.CoreOp (1/2) R) (D : ℕ → ℕ) (C : ℝ) :
    ¬ ∀ᶠ t in atTop,
      ‖g.projectiveOp (1/2) R (deck j (thresholdChart (expNeg t)))-
        g.projectiveOp (1/2) R (deck i (thresholdChart (expNeg t)))-expVectorHorner a D 3 t‖ ≤
        C*(expNeg t)^4 :=
  vector_inverse_log_obstruction (fun r : ℝ => g.projectiveOp (1/2) R (deck j (thresholdChart r))-g.projectiveOp (1/2) R (deck i (thresholdChart r))) 3
    (g.regular_jump_coefficient_ne (1/2) R hR (g.halfLogJump_ne hn hij) ha)
    (g.half_regular_operator_log_jump R hR i j ha hb) a D C

theorem half_even_resolvent_log_polynomials_excluded (R : ℝ) (hR : 0 < R) (hn : 1 < n)
    {i j : ℤ} (hij : i ≠ j) (ha : g.zeroA (1/2) ≠ 0) (hb : g.zeroB (1/2)=0)
    (a : ℕ → ℕ → g.CoreOp (1/2) R) (D : ℕ → ℕ) (C : ℝ) :
    ¬ ∀ᶠ t in atTop,
      ‖g.projectiveOp (1/2) R (deck j (thresholdChart (expNeg t)))-
        g.projectiveOp (1/2) R (deck i (thresholdChart (expNeg t)))-expVectorHorner a D 1 t‖ ≤
        C*(expNeg t)^2 := by
  apply vector_inverse_log_obstruction (fun r : ℝ => g.projectiveOp (1/2) R (deck j (thresholdChart r))-g.projectiveOp (1/2) R (deck i (thresholdChart r))) 1
    (g.even_jump_coefficient_ne (1/2) R hR (g.halfLogJump_ne hn hij) ha) _ a D C
  apply (g.half_even_resonant_operator_log_jump R hR i j ha hb).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [show (Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹*(r:ℂ)^2 =
      (Real.log (1/r):ℂ)^2*((r:ℂ)^1)⁻¹ by
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast (show 0 < r from hr).ne']; ring]

theorem half_odd_resolvent_log_polynomials_excluded (R : ℝ) (hR : 0 < R) (hn : 1 < n)
    {i j : ℤ} (hij : i ≠ j) (ha : g.zeroA (1/2)=0) (hb : g.zeroB (1/2) ≠ 0)
    (a : ℕ → ℕ → g.CoreOp (1/2) R) (D : ℕ → ℕ) (C : ℝ) :
    ¬ ∀ᶠ t in atTop,
      ‖g.projectiveOp (1/2) R (deck j (thresholdChart (expNeg t)))-
        g.projectiveOp (1/2) R (deck i (thresholdChart (expNeg t)))-expVectorHorner a D 1 t‖ ≤
        C*(expNeg t)^2 := by
  apply vector_inverse_log_obstruction (fun r : ℝ => g.projectiveOp (1/2) R (deck j (thresholdChart r))-g.projectiveOp (1/2) R (deck i (thresholdChart r))) 1
    (g.odd_jump_coefficient_ne (1/2) R hR (g.halfLogJump_ne hn hij) hb) _ a D C
  apply (g.half_odd_resonant_operator_log_jump R hR i j ha hb).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [show (Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹*(r:ℂ)^2 =
      (Real.log (1/r):ℂ)^2*((r:ℂ)^1)⁻¹ by
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast (show 0 < r from hr).ne']; ring]

end M15.Normalized.ComplexGeometry.LogGeometry
