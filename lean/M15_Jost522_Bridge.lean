import M15_Jost522_ApexAnalytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Exponential

/-! The reflected product in the manuscript is a true complex conjugation
on the real coupling axis. We pass from nuclear power-trace series to the
real analytic flux function without substituting arbitrary real traces. -/
noncomputable section
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm

def complexLog (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, a n / (n+1 : ℂ) * (x:ℂ)^(n+1)

def reflectedCoefficients (a : ℕ → ℂ) (n : ℕ) : ℝ := 2*(a n).re

def complexDet (a : ℕ → ℂ) (x : ℝ) : ℂ := Complex.exp (-complexLog a x)

theorem complexLog_summable (a : ℕ → ℂ) {C R r : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hb : ∀ n, ‖a n‖ ≤ C*R^n)
    (hr : 0 < r) (hrr : R*r < 1) {x : ℝ} (hx : ‖x‖ < r) :
    Summable (fun n : ℕ => a n / (n+1 : ℂ) * (x:ℂ)^(n+1)) := by
  refine Summable.of_norm_bounded (fun n => C*r*(R*r)^n)
    ((summable_geometric_of_lt_one (mul_nonneg hR hr.le) hrr).mul_left (C*r)) ?_
  intro n
  change ‖a n / (n+1 : ℂ) * (x:ℂ)^(n+1)‖ ≤ C*r*(R*r)^n
  have hden : ((n:ℂ)+1) = ((n:ℝ)+1 : ℝ) := by push_cast; rfl
  rw [norm_mul,norm_div,norm_pow,Complex.norm_real,hden,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  have hn : 1 ≤ (n:ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  calc
    _ ≤ (C*R^n)*r^(n+1) := by
      apply mul_le_mul
      · exact (div_le_self (norm_nonneg _) hn).trans (hb n)
      · gcongr
      · positivity
      · positivity
    _ = _ := by rw [pow_succ, mul_pow]; ring

theorem reflected_log (a : ℕ → ℂ) (x : ℝ)
    (hs : Summable (fun n : ℕ => a n / (n+1 : ℂ) * (x:ℂ)^(n+1))) :
    2*(complexLog a x).re = traceLog (reflectedCoefficients a) x := by
  unfold complexLog traceLog reflectedCoefficients
  rw [Complex.re_tsum hs]
  have hre : Summable (fun n : ℕ => (a n / (n+1 : ℂ) * (x:ℂ)^(n+1)).re) :=
    (Complex.hasSum_re hs.hasSum).summable
  rw [← hre.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hden : ((n:ℂ)+1) = ((n:ℝ)+1 : ℝ) := by push_cast; rfl
  rw [hden, Complex.div_ofReal_re]
  ring

theorem exp_reflection (z : ℂ) :
    Complex.exp z * conj (Complex.exp z) = (Real.exp (2*z.re) : ℂ) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  apply Complex.ext
  · simp; ring
  · simp

theorem reflected_determinant (a : ℕ → ℂ) (x : ℝ)
    (hs : Summable (fun n : ℕ => a n / (n+1 : ℂ) * (x:ℂ)^(n+1))) :
    complexDet a x * conj (complexDet a x) =
      (detFromTraces (reflectedCoefficients a) x : ℂ) := by
  unfold complexDet detFromTraces
  rw [exp_reflection]
  simp only [Complex.neg_re]
  rw [mul_neg, reflected_log a x hs]

theorem complexLog_sign (a : ℕ → ℂ) (x : ℝ) :
    complexLog (fun n => (-1:ℂ)^(n+1)*a n) x = complexLog a (-x) := by
  unfold complexLog
  apply tsum_congr
  intro n
  push_cast
  rw [neg_pow]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

def nuclearRealTraces (P : NuclearPresentation E) : ℕ → ℝ :=
  reflectedCoefficients P.traceCoefficient

theorem nuclear_geometric (P : NuclearPresentation E) :
    GeometricBound (nuclearRealTraces P) (2*P.mass) ‖P.operator‖ := by
  exact ⟨mul_nonneg (by norm_num) P.mass_nonneg,norm_nonneg _,P.reflected_trace_bound⟩

theorem nuclear_reflected_determinant (P : NuclearPresentation E)
    {r x : ℝ} (hr : 0 < r) (hrr : ‖P.operator‖*r < 1) (hx : ‖x‖ < r) :
    complexDet P.traceCoefficient x * conj (complexDet P.traceCoefficient x) =
      (H0 (nuclearRealTraces P) x : ℂ) := by
  exact reflected_determinant _ _
    (complexLog_summable P.traceCoefficient P.mass_nonneg (norm_nonneg _)
      P.trace_coefficient_bound hr hrr hx)

-- Main infinite-dimensional analytic conclusion, for every norm-summable
-- rank-one presentation. This includes every trace-class Hilbert operator
-- supplied with such an expansion, not yet the specific radial kernel.
theorem nuclear_apex (P : NuclearPresentation E) {r : ℝ}
    (hr : 0 < r) (hrr : (2*‖P.operator‖)*r < 1) :
    let a := nuclearRealTraces P
    logD0 a 0 = -(deriv (F0 a) 0 / F0 a 0) ∧
    HasDerivAt (logD0 a) (logD1 a 0) 0 ∧
    HasDerivAt (logD1 a) (logD2 a 0) 0 ∧
    logD0 a 0 = 5/3*a 0 ∧
    logD1 a 0 - a 1 = Real.tan M15.Apex.alpha3 ^ 2*a 0^2 ∧
    Real.tan M15.Apex.alpha3 ^ 2*a 0^2 = 16/9*a 0^2 ∧
    logD2 a 0 / 2 = 5/3*a 2 + 80/27*a 0^3 :=
  proposition_21_5_convergent _ (nuclear_geometric P) hr hrr

end M15.Jost522.Fredholm
