import UniformLanczos.M12MetricFourierIntegrable

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205 UniformLanczos.Theorem516CommonContour20261206 UniformLanczos.M12MetricFrozenDiagonal UniformLanczos.M12MetricFourierIntegrable
namespace UniformLanczos.M12MetricLeadingFourier

/-- Fubini for the literal leading metric coefficient, with no
product-integrability premise left over. -/
theorem metric_leading_fourier_exchange (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a t : ℝ) (hb : 0≤b 0 a)
    (hγ : AdmissibleAt f γ b N a) :
    contourCoefficient b γ a t 0 =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        (1:ℂ)*scalarCauchy (fun z => Complex.exp (((2*t:ℝ):ℂ)*z))
          (γ a) (b 0 a) θ 1 := by
  rw [metric_leading_multiplier]
  exact literal_cauchy_exchange _ _ _ _ _
    (metric_fourier_integrable b f γ N 1 a t hb hγ _ continuousOn_const)

/-- Isolate the classical scalar Cauchy evaluation still required
at nonzero time; the actual diagonal coefficient is now the angular integral. -/
theorem metric_leading_fourier_evaluation (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a t : ℝ) (hb : 0≤b 0 a)
    (hγ : AdmissibleAt f γ b N a)
    (hC : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      scalarCauchy (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)) (γ a) (b 0 a) θ 1 =
        Complex.exp (((2*t:ℝ):ℂ)*symbol (b 0 a) θ)) :
    contourCoefficient b γ a t 0 =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((2*t:ℝ):ℂ)*symbol (b 0 a) θ) := by
  rw [metric_leading_fourier_exchange b f γ N a t hb hγ]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only
  rw [one_mul,hC θ hθ]

/-- At zero time the normalized winding in AdmissibleAt supplies
the scalar Cauchy evaluation exactly. -/
theorem metric_leading_zero_time (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hb : 0≤b 0 a)
    (hγ : AdmissibleAt f γ b N a) :
    contourCoefficient b γ a 0 0 = 1 := by
  have hC : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      scalarCauchy (fun z => Complex.exp (((2*(0:ℝ):ℝ):ℂ)*z))
        (γ a) (b 0 a) θ 1 =
        Complex.exp (((2*(0:ℝ):ℝ):ℂ)*symbol (b 0 a) θ) := by
    intro θ hθ
    obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hw⟩ := hγ
    have hx : 2*b 0 a*Real.cos θ ∈ Icc (-2*b 0 a) (2*b 0 a) := by
      simpa only [neg_mul] using symbol_in_band (b 0 a) (2*b 0 a) θ hb le_rfl
    simpa [scalarCauchy,contourNorm,symbol,div_eq_mul_inv] using (hw _ hx).2
  rw [metric_leading_fourier_evaluation b f γ N a 0 hb hγ hC]
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  rw [intervalIntegral.integral_const]
  rw [Algebra.smul_def,mul_one]
  have hlen : algebraMap ℝ ℂ (Real.pi - -Real.pi) = ((2*Real.pi:ℝ):ℂ) := by
    change ((Real.pi - -Real.pi:ℝ):ℂ) = ((2*Real.pi:ℝ):ℂ)
    exact congrArg (fun x : ℝ => (x:ℂ)) (by ring)
  rw [hlen]
  unfold fourierNorm
  exact inv_mul_cancel₀ (by exact_mod_cast (show (2*Real.pi:ℝ) ≠ 0 by positivity))

end UniformLanczos.M12MetricLeadingFourier
#print axioms UniformLanczos.M12MetricLeadingFourier.metric_leading_fourier_exchange
#print axioms UniformLanczos.M12MetricLeadingFourier.metric_leading_fourier_evaluation
#print axioms UniformLanczos.M12MetricLeadingFourier.metric_leading_zero_time
