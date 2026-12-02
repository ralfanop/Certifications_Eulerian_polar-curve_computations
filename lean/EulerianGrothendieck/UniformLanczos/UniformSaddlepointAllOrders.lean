import Bridge.Saddle.IrExp
import Bridge.Saddle.GaussianOuterTail20261129
import UniformLanczos.ActualTailAbsorption20261129

noncomputable section
open MeasureTheory Set Filter Complex
namespace EulerianBridge.Saddle.UniformSaddlepointAllOrders

/-- The literal Fourier integral outside the fixed saddle neighbourhood has
an inverse-power bound at every order, uniformly in the tilt parameter.
The inner Taylor expansion of the actual integrand is a separate obligation. -/
theorem actual_outer_integral_all_orders {σ δ : ℝ} (hσ : 0 ≤ σ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r N : ℕ) (hr : r ≤ 2) :
    ∃ C : ℝ, ∀ s : ℝ, |s| ≤ σ → ∀ M : ℕ, 4 ≤ M →
      ∀ e : ℝ, 0 < e → (M:ℝ)*e^2 = 1 →
      ‖∫ z in {z : ℝ | δ ≤ |e*z|},
          ((z:ℂ)*I)^r * χ s (e*z)^M‖ ≤ C/(M:ℝ)^N := by
  obtain ⟨ρ,hρ1,hρ2,hρ⟩ := exists_rho hσ hδ0 hδ1
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨Cg,hCg⟩ := bounded_pow_mul_geom hρ0.le hρ2 (N+2)
  let K : ℝ := 32 * Real.exp (σ/2)^4
  refine ⟨K*Real.pi*(Cg/ρ^4),?_⟩
  intro s hs M hM e he0 hMe
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm4 : (4:ℝ) ≤ M := by exact_mod_cast hM
  have he1 : e ≤ 1 := by
    by_contra! h
    have h2 : (1:ℝ) < e^2 := by nlinarith
    nlinarith
  have heinv : e⁻¹ = (M:ℝ)*e := by
    rw [inv_eq_one_div]
    apply (div_eq_iff he0.ne').2
    nlinarith only [hMe]
  have heM : e⁻¹ ≤ (M:ℝ) := by
    rw [heinv]
    nlinarith
  let S : Set ℝ := {z | δ ≤ |e*z|}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (continuous_const.mul continuous_id).abs.measurable
  let f : ℝ → ℂ := fun z => ((z:ℂ)*I)^r * χ s (e*z)^M
  let b : ℝ → ℝ := fun z => (ρ^(M-4)*(M:ℝ)*K)*(1+(e*z)^2)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb : Integrable b := (integrable_inv_scaled he0.ne').const_mul _
  have hpt : ∀ z, ‖S.indicator f z‖ ≤ b z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact pt_outer_f hρ hρ0.le hs hM he0 he1 hMe hr hz
    · rw [Set.indicator_of_notMem hz,norm_zero]
      dsimp [b]
      positivity
  have hρM : ρ^(M-4) = ρ^M/ρ^4 := by
    rw [eq_div_iff (by positivity),← pow_add]
    congr 1
    omega
  have hg : ρ^(M-4)*(M:ℝ)^2 ≤ (Cg/ρ^4)/(M:ℝ)^N := by
    apply (le_div_iff₀ (by positivity : 0 < (M:ℝ)^N)).2
    calc
      _ = (M:ℝ)^(N+2)*ρ^M/ρ^4 := by rw [hρM,pow_add]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (hCg M) (by positivity)
  have hf : ρ^(M-4)*(M:ℝ)*e⁻¹ ≤ (Cg/ρ^4)/(M:ℝ)^N := by
    calc
      _ ≤ ρ^(M-4)*(M:ℝ)*(M:ℝ) :=
        mul_le_mul_of_nonneg_left heM (by positivity)
      _ = ρ^(M-4)*(M:ℝ)^2 := by ring
      _ ≤ _ := hg
  change ‖∫ z in S, f z‖ ≤ _
  rw [← integral_indicator hS]
  calc
    _ ≤ ∫ z, b z := norm_integral_le_of_norm_le hb (Eventually.of_forall hpt)
    _ = (K*Real.pi)*(ρ^(M-4)*(M:ℝ)*e⁻¹) := by
      dsimp [b]
      rw [integral_const_mul,integral_inv_scaled he0]
      ring
    _ ≤ (K*Real.pi)*((Cg/ρ^4)/(M:ℝ)^N) :=
      mul_le_mul_of_nonneg_left hf (mul_nonneg hK Real.pi_pos.le)
    _ = _ := by ring

end EulerianBridge.Saddle.UniformSaddlepointAllOrders
#print axioms EulerianBridge.Saddle.UniformSaddlepointAllOrders.actual_outer_integral_all_orders
