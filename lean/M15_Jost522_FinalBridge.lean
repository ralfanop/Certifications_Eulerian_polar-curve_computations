import M15_Jost522_Bridge
import M15_Jost522_HilbertTrace
import M15_Jost522_Resolvent

/-! Identify the power-trace logarithmic derivative with the basis trace of
the actual shifted bounded operator on a Hilbert space. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped InnerProductSpace
open ContinuousLinearMap
namespace M15.Jost522.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

theorem relative_operator_factorization (Gv Gw Q : E →L[ℂ] E)
    (hq : (1+Gv)*Q=1) (z : ℂ) :
    (1+Gv)*(1-z • (Q*Gw)) = 1+Gv-z • Gw := by
  rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, hq, one_mul]

namespace NuclearPresentation
variable (P : NuclearPresentation E)

theorem shifted_trace_basis {ι : Type*} (b : HilbertBasis ι ℂ E)
    (z : ℂ) :
    (∑' i, ⟪b i,(P.neumann z * P.operator) (b i)⟫_ℂ) =
       P.traceCLM (P.neumann z) := by
  let Q := P.leftMultiply (P.neumann z)
  have h := Q.basis_trace b
  rw [show Q.operator = P.neumann z * P.operator from P.leftMultiply_operator _] at h
  simpa [Q,leftMultiply,powerTrace, traceCLM,traceMap] using h

theorem traceSeries_neumann (P : NuclearPresentation E) {x : ℝ}
    (h : ‖x‖*‖P.operator‖ < 1) :
    traceSeries (nuclearRealTraces P) x = 2*(P.traceCLM (P.neumann (x:ℂ))).re := by
  have h' : ‖(x:ℂ)‖*‖P.operator‖ < 1 := by simpa using h
  rw [P.neumann_trace_series _ h']
  have hs : Summable (fun n : ℕ => (x:ℂ)^n * P.traceCoefficient n) := by
    refine Summable.of_norm_bounded (fun n => P.mass * (‖x‖*‖P.operator‖)^n)
      ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h).mul_left P.mass) ?_
    intro n
    change ‖(x:ℂ)^n * P.traceCoefficient n‖ ≤ P.mass*(‖x‖*‖P.operator‖)^n
    rw [norm_mul,norm_pow,Complex.norm_real,mul_pow]
    calc
      _ ≤ ‖x‖^n*(P.mass*‖P.operator‖^n) := by gcongr; exact P.trace_coefficient_bound n
      _ = _ := by ring
  rw [Complex.re_tsum hs]
  have hsre := (Complex.hasSum_re hs.hasSum).summable
  rw [← hsre.tsum_mul_left]
  unfold traceSeries nuclearRealTraces reflectedCoefficients
  apply tsum_congr
  intro n
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

-- Equation (2158) at the centre zero, for any specified nuclear Hilbert
-- operator, with an actual shifted resolvent and actual basis trace.
theorem log_dynamic_at_zero_centre {ι : Type*} (b : HilbertBasis ι ℂ E)
    {r x : ℝ} (hr : 0 < r) (hrr : ‖P.operator‖*r < 1) (hx : ‖x‖ < r) :
    deriv (H0 (nuclearRealTraces P)) x / H0 (nuclearRealTraces P) x =
      -2*(∑' i, ⟪b i,(P.neumann (x:ℂ)*P.operator) (b i)⟫_ℂ).re := by
  have h : ‖x‖*‖P.operator‖ < 1 := by
    calc
      _ ≤ r*‖P.operator‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)
      _ < 1 := by rwa [mul_comm]
  rw [(H0_deriv _ (nuclear_geometric P) hr hrr hx).deriv, H1,
    P.shifted_trace_basis b, P.traceSeries_neumann h]
  have hp : H0 (nuclearRealTraces P) x ≠ 0 := Real.exp_ne_zero _
  field_simp

-- The actual reflected power traces, not independently prescribed coefficients.
theorem nuclear_apex_basis {ι : Type*} (b : HilbertBasis ι ℂ E) {r : ℝ}
    (hr : 0 < r) (hrr : (2*‖P.operator‖)*r < 1) :
    let a := fun n : ℕ => 2*(∑' i, ⟪b i,(P.operator^(n+1)) (b i)⟫_ℂ).re
    logD0 a 0 = -(deriv (F0 a) 0 / F0 a 0) ∧
    HasDerivAt (logD0 a) (logD1 a 0) 0 ∧
    HasDerivAt (logD1 a) (logD2 a 0) 0 ∧
    logD0 a 0 = 5/3*a 0 ∧
    logD1 a 0 - a 1 = Real.tan M15.Apex.alpha3 ^ 2*a 0^2 ∧
    Real.tan M15.Apex.alpha3 ^ 2*a 0^2 = 16/9*a 0^2 ∧
    logD2 a 0 / 2 = 5/3*a 2 + 80/27*a 0^3 := by
  have he : (fun n : ℕ => 2*(∑' i, ⟪b i,(P.operator^(n+1)) (b i)⟫_ℂ).re)
      = nuclearRealTraces P := by
    funext n
    unfold nuclearRealTraces reflectedCoefficients
    rw [P.power_trace_basis b n]
  simpa only [← he] using (nuclear_apex P hr hrr)

end NuclearPresentation
end M15.Jost522.Fredholm
