import UniformLanczos.M12MetricScalarSimplePole
import UniformLanczos.M12ExponentialPoleRecurrence
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12MetricAllPoleScalar

open UniformLanczos.M12NormalizedSimplePole UniformLanczos.M12AdmissibleSpectralWinding
open UniformLanczos.M12MetricScalarSimplePole UniformLanczos.M12ExponentialPoleRecurrence
/-- Evaluate every positive pole order at the literal Fourier
symbol, with the exact factorial of the derivative order. -/
theorem metric_scalar_all_poles (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N p : ℕ) (a θ : ℝ) (c : ℂ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) :
    scalarCauchy (fun z => Complex.exp (c*z)) (γ a) (b 0 a) θ (p+1) =
      c^p*Complex.exp (c*symbol (b 0 a) θ)/(p.factorial:ℂ) := by
  obtain ⟨hs,hclose,havoid,hi,hw⟩ := admissible_spectral_winding b f γ N a θ hb hγ
  induction p with
  | zero => simpa using metric_scalar_simple_pole b f γ N a θ c hb hγ
  | succ p ih =>
    have h := exponential_pole_recurrence c (symbol (b 0 a) θ) (γ a) p hs hclose havoid
    change c*scalarCauchy (fun z => Complex.exp (c*z)) (γ a) (b 0 a) θ (p+1) =
      ((p+1:ℕ):ℂ)*scalarCauchy (fun z => Complex.exp (c*z)) (γ a) (b 0 a) θ (p+2) at h
    rw [ih] at h
    have hn : ((p+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    have hfac : (p.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
    change scalarCauchy (fun z => Complex.exp (c*z)) (γ a) (b 0 a) θ (p+2) = _
    calc
      _ = (c*(c^p*Complex.exp (c*symbol (b 0 a) θ)/(p.factorial:ℂ)))/((p+1:ℕ):ℂ) := by
        apply (eq_div_iff hn).2
        linear_combination -h
      _ = _ := by
        rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
        field_simp [hn,hfac] <;> ring

end UniformLanczos.M12MetricAllPoleScalar
#print axioms UniformLanczos.M12MetricAllPoleScalar.metric_scalar_all_poles
