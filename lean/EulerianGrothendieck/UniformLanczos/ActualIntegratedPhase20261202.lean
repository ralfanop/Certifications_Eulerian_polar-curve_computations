import UniformLanczos.ActualSaddlepointExponential20261202
import Bridge.Saddle.AllOrder20261127

noncomputable section
open Complex Set MeasureTheory
open EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders
open EulerianBridge.Saddle.ActualSaddlepointExponential20261202
open EulerianBridge.Saddle.AllOrder20261127
namespace EulerianBridge.Saddle.ActualIntegratedPhase20261202

theorem abs_power_majorant (z : ℝ) (n : ℕ) :
    |z|^n≤1+z^(2*n) := by
  have he : |z|^(2*n)=z^(2*n) := by rw [pow_mul,pow_mul,sq_abs]
  by_cases hz : |z|≤1
  · have h := pow_le_one₀ (abs_nonneg z) hz (n := n)
    rw [← he]
    linarith [pow_nonneg (abs_nonneg z) (2*n)]
  · have h := pow_le_pow_right₀ (le_of_not_ge hz) (show n≤2*n by omega)
    rw [← he]
    linarith

/-- Integrated error for the actual characteristic function and the
exponentiated centered Taylor polynomial. This does not yet identify
the finite exponential coefficients themselves. -/
theorem actual_integrated_phase_error {σ : ℝ} (hσ : 0≤σ)
    (N r : ℕ) (hN : 1≤N) :
    ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧
      ∀ (s e : ℝ) (M : ℕ), |s|≤σ → 0<e → (M:ℝ)*e^2=1 →
      ‖∫ z in {z : ℝ | |e*z|≤δ},
        ((z:ℂ)*I)^r*(χ s (e*z)^M-
          Complex.exp ((M:ℂ)*centeredTaylor s (e*z) N))‖≤C*e^N := by
  obtain ⟨c,δ,D,hc,hδ,hD,hδR,h⟩ := inner_exponentiated_remainder hσ N hN
  let g := gaussianMajorant c (r+(N+2))
  have hg : Integrable g := gaussianMajorant_integrable c hc _
  have hg0 : ∀ z, 0≤g z := gaussianMajorant_nonneg c _
  refine ⟨δ,D*(∫ z : ℝ,g z),hδ,mul_nonneg hD.le (integral_nonneg hg0),?_⟩
  intro s e M hs he hMe
  let S : Set ℝ := {z | |e*z|≤δ}
  let f : ℝ → ℂ := fun z => ((z:ℂ)*I)^r*(χ s (e*z)^M-
    Complex.exp ((M:ℂ)*centeredTaylor s (e*z) N))
  have hS : MeasurableSet S := measurableSet_le
    (continuous_const.mul continuous_id).abs.measurable measurable_const
  have hb : ∀ z, ‖S.indicator f z‖≤(D*e^N)*g z := by
    intro z
    by_cases hz : z∈S
    · rw [Set.indicator_of_mem hz]
      dsimp [f]
      rw [norm_mul,norm_pow,norm_uI]
      calc
        _ ≤ |z|^r*(D*e^N*|z|^(N+2)*Real.exp (-c*z^2)) :=
          mul_le_mul_of_nonneg_left (h s e z M hs he hMe hz) (by positivity)
        _ = (D*e^N)*((|z|^(r+(N+2)))*Real.exp (-c*z^2)) := by rw [pow_add]; ring
        _ ≤ (D*e^N)*g z := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (abs_power_majorant z _) (Real.exp_nonneg _)
    · rw [Set.indicator_of_notMem hz,norm_zero]
      exact mul_nonneg (by positivity) (hg0 z)
  change ‖∫ z in S,f z‖≤_
  rw [← integral_indicator hS]
  calc
    _ ≤ ∫ z : ℝ,(D*e^N)*g z :=
      norm_integral_le_of_norm_le (hg.const_mul _) (Filter.Eventually.of_forall hb)
    _ = _ := by rw [integral_const_mul]; ring

end EulerianBridge.Saddle.ActualIntegratedPhase20261202
#print axioms EulerianBridge.Saddle.ActualIntegratedPhase20261202.abs_power_majorant
#print axioms EulerianBridge.Saddle.ActualIntegratedPhase20261202.actual_integrated_phase_error
