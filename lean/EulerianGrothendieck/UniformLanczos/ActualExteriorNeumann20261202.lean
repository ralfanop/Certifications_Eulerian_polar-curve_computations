import UniformLanczos.ActualJacobiPowerDecay20261202
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualJacobiBandwidth20261202
open UniformLanczos.ActualJacobiPowerDecay20261202
namespace UniformLanczos.ActualExteriorNeumann20261202

/-- Each term of the exterior resolvent series is a literal Jacobi entry. -/
def term (M : ℕ) [Fact (4 ≤ M)] (z : ℂ) (i j n : ℕ) : ℂ :=
  z⁻¹^(n+1)*((((spectralJacobi M)^n) (lp.single 2 j (1:ℝ))) i : ℂ)

theorem term_bound (M : ℕ) [Fact (4 ≤ M)] (z : ℂ) (i j n : ℕ) :
    ‖term M z i j n‖ ≤ ‖z‖⁻¹*((1/2:ℝ)*‖z‖⁻¹)^n := by
  unfold term
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_real]
  have h := mul_le_mul_of_nonneg_left (actual_power_entry_bound M n i j)
    (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) (n+1))
  calc
    _ ≤ ‖z‖⁻¹^(n+1)*(1/2:ℝ)^n := h
    _ = _ := by rw [pow_succ',mul_pow]; ring

theorem exterior_ratio (z : ℂ) (hz : 1/2 < ‖z‖) :
    |(1/2:ℝ)*‖z‖⁻¹| < 1 := by
  have hp : 0<‖z‖ := by linarith
  rw [abs_of_nonneg (by positivity),← div_eq_mul_inv]
  exact (div_lt_one hp).2 hz

theorem exterior_series_summable (M : ℕ) [Fact (4 ≤ M)] (z : ℂ)
    (hz : 1/2 < ‖z‖) (i j : ℕ) :
    Summable (fun n => ‖term M z i j n‖) := by
  have hg := (summable_geometric_of_abs_lt_one (exterior_ratio z hz)).mul_left ‖z‖⁻¹
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound M z i j) hg

theorem exterior_term_zero (M : ℕ) [Fact (4 ≤ M)] (z : ℂ) (i j n : ℕ)
    (h : n + j < i ∨ n + i < j) : term M z i j n=0 := by
  unfold term
  rcases h with h | h
  · rw [actual_power_upper_band M n i j h,Complex.ofReal_zero,mul_zero]
  · rw [actual_power_lower_band M n i j h,Complex.ofReal_zero,mul_zero]

end UniformLanczos.ActualExteriorNeumann20261202
#print axioms UniformLanczos.ActualExteriorNeumann20261202.term_bound
#print axioms UniformLanczos.ActualExteriorNeumann20261202.exterior_ratio
#print axioms UniformLanczos.ActualExteriorNeumann20261202.exterior_series_summable
#print axioms UniformLanczos.ActualExteriorNeumann20261202.exterior_term_zero
