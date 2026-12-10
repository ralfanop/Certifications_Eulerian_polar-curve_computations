import UniformLanczos.KreinExactContract
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Finset
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
namespace UniformLanczos.M12GaussianSinhSeries

/-- The removable hyperbolic quotient has its literal even series,
including the removable value at the origin. -/
def sinhCore (x : ℝ) : ℝ := if x=0 then 1 else Real.sinh x/x

theorem sinh_core_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x^(2*n)/((2*n+1).factorial:ℝ)) (sinhCore x) := by
  by_cases hx : x=0
  · subst x
    rw [show sinhCore 0=1 by simp [sinhCore]]
    let f : ℕ → ℝ := fun n => 0^(2*n)/((2*n+1).factorial:ℝ)
    have hf : ∀ n : ℕ, n ≠ 0 → f n = 0 := by
      intro n hn
      have hpow : 2*n≠0 := by omega
      simp [f,zero_pow hpow]
    have h := hasSum_single (f := f) 0 hf
    have h0 : f 0 = 1 := by norm_num [f]
    rw [h0] at h
    exact h
  · rw [sinhCore,if_neg hx]
    have h := (Real.hasSum_sinh x).div_const x
    convert h using 1
    funext n
    rw [pow_succ]
    field_simp [hx] <;> ring

theorem sinh_core_tsum (x : ℝ) :
    sinhCore x=∑' n : ℕ, x^(2*n)/((2*n+1).factorial:ℝ) :=
  (sinh_core_hasSum x).tsum_eq.symm

theorem sinh_core_nonneg (x : ℝ) : 1≤sinhCore x := by
  rw [sinh_core_tsum]
  have h := (sinh_core_hasSum x).summable.le_tsum 0 (fun n _ => by
    exact div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  simpa using h

theorem log_core_identification (x : ℝ) : gaussianLogCore x=Real.log (sinhCore x) := rfl

end UniformLanczos.M12GaussianSinhSeries
#print axioms UniformLanczos.M12GaussianSinhSeries.sinh_core_hasSum
#print axioms UniformLanczos.M12GaussianSinhSeries.sinh_core_tsum
#print axioms UniformLanczos.M12GaussianSinhSeries.sinh_core_nonneg
#print axioms UniformLanczos.M12GaussianSinhSeries.log_core_identification
