import UniformLanczos.ActualFreudAllOrders20261201
import UniformLanczos.Lemma513Exponential

noncomputable section
open MeasureTheory Set
open EulerianBridge.Saddle
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
open UniformLanczos.Theorem59
namespace UniformLanczos.AnalyticalTailBounds

/-- Positivity of the actual squared recurrence coefficient at every
positive index, with no compact-window asymptotic premise. -/
theorem actual_beta_pos (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    0 < betaM M (n+1) := by
  have h : 0 < betaM M (n+1)/(M:ℝ)^2 := by
    rw [actual_beta_ratio M hM n]
    exact div_pos (normSq_pos M hM _) (normSq_pos M hM _)
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hh := (lt_div_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp h
  simpa only [zero_mul] using hh

/-- Actual normalized B-spline polynomial moment bound on the two-sided
tail. The high-moment estimate on a growing Jacobi window is still needed
to convert this exact inequality into an exponential rate. -/
theorem actual_tail_moment (M : ℕ) (hM : 4 ≤ M) (n q : ℕ)
    (r : ℝ) (hr : 0 < r) :
    tailMass M (actualPoly M hM n) r ≤
      (∫ x : ℝ, x^(2*q)*(actualPoly M hM n x)^2*gM M x)/r^(2*q) := by
  let p := actualPoly M hM n
  let S : Set ℝ := {x | r ≤ |x|}
  let f : ℝ → ℝ := fun x => p x^2*gM M x
  let F : ℝ → ℝ := fun x => x^(2*q)*p x^2*gM M x
  have hp := actualPoly_continuous M hM n
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hf : Integrable f := square_supported_integrable M hM p hp
  have hF : Integrable F := by
    apply continuous_supported_integrable
    · exact ((continuous_id.pow (2*q)).mul (hp.pow 2)).mul
        (actual_gM_continuous (by omega : 3 ≤ M))
    · intro x hx
      dsimp [F]
      rw [actual_gM_zero_closed_outside (by omega : 3 ≤ M) hx.le,mul_zero]
  have hR : 0 < r^(2*q) := by positivity
  have hmono : (∫ x in S, r^(2*q)*f x) ≤ ∫ x in S, F x := by
    apply setIntegral_mono_on (hf.const_mul _).integrableOn hF.integrableOn hS
    intro x hx
    have hx' : r ≤ |x| := hx
    have hpow : r^(2*q) ≤ x^(2*q) := by
      calc
        _ ≤ |x|^(2*q) := pow_le_pow_left₀ hr.le hx' _
        _ = _ := by rw [pow_mul,pow_mul,sq_abs]
    dsimp [f,F]
    calc
      _ = r^(2*q)*p x^2*gM M x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (actual_gM_nonneg M x)
  have hfull : (∫ x in S, F x) ≤ ∫ x, F x :=
    setIntegral_le_integral hF (Filter.Eventually.of_forall fun x => by
      dsimp [F]
      rw [pow_mul]
      exact mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg x) q) (sq_nonneg _)) (actual_gM_nonneg M x))
  rw [integral_const_mul] at hmono
  change (∫ x in S, f x) ≤ (∫ x, F x)/r^(2*q)
  apply (le_div_iff₀ hR).2
  rw [mul_comm]
  exact hmono.trans hfull

end UniformLanczos.AnalyticalTailBounds
#print axioms UniformLanczos.AnalyticalTailBounds.actual_beta_pos
#print axioms UniformLanczos.AnalyticalTailBounds.actual_tail_moment
