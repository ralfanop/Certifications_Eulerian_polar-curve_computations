import UniformLanczos.ActualQuotientUniformBounds20261203

noncomputable section
open Complex Polynomial Set
open EulerianBridge.Saddle.ActualSaddleLogDerivative20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
open EulerianBridge.Saddle.ActualNormalizedFourierJet20261203
open EulerianBridge.Saddle.ActualQuotientUniformBounds20261203
namespace EulerianBridge.Saddle.ActualUniformLogDerivative20261203

theorem compact_tilt_bound {b : ℝ} (hb : b<1/2) :
    ∃ σ : ℝ, 0≤σ ∧ ∀ x ∈ Icc (-b) b, |UL.Ip x|≤σ := by
  have hc : ContinuousOn UL.Ip (Icc (-b) b) :=
    UL.Ip_continuousOn.mono (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=-b) (b:=b)).exists_bound_of_continuousOn hc
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro x hx
  have h := hA x hx
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_abs_self A)

def derivativeJet (s : ℝ) (N : ℕ) : ℂ[X] :=
  C (s:ℂ)+X*quotientJet (numeratorJet s N) (denominatorJet s N) N

/-- Uniform all-order approximation to the actual log derivative by an
explicit finite polynomial, with every quantitative hypothesis of the
earlier quotient transfer discharged. The canonical low-degree
truncation and comparison with the manuscript's logarithmic-series
coefficients are distinct algebraic identification steps. -/
theorem uniform_literal_log_derivative {b : ℝ} (hb : b<1/2)
    (N : ℕ) (hN : 1≤N) :
    ∃ H : ℕ, 4≤H ∧ ∃ C : ℝ, 0≤C ∧ ∀ M : ℕ, H≤M →
      ∀ x ∈ Icc (-b) b,
        ‖((deriv (φM M) x:ℝ):ℂ)-
          (derivativeJet (UL.Ip x) N).eval ((M:ℂ)⁻¹)‖≤C/(M:ℝ)^(N+1) := by
  obtain ⟨σ,hσ,hs⟩ := compact_tilt_bound hb
  obtain ⟨C₀,C₁,hC₀,hC₁,hfour⟩ := normalized_fourier_jet_uniform hσ N
  obtain ⟨K,R,hK,hR,hq⟩ := uniform_quotient_bounds hσ N
  obtain ⟨H,hH,hden⟩ := normalized_denominator_separated hσ N hN
  refine ⟨H,hH,(C₁+C₀*K+R)/(1/2),by positivity,?_⟩
  intro M hM x hx
  let e := epsM M
  have hM4 : 4≤M := hH.trans hM
  have he : 0<e := epsM_pos (by omega)
  have hMe : (M:ℝ)*e^2=1 := epsM_sq (by omega)
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have he2 : e^2≤1 := by nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg e)]
  have hx' : x∈Ioo (-(1/2):ℝ) (1/2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hsx := hs x hx
  obtain ⟨h₀,h₁⟩ := hfour (UL.Ip x) e M hsx hM4 he hMe
  obtain ⟨hp,hr⟩ := hq (UL.Ip x) (e^2) hsx (sq_nonneg e) he2
  rw [Complex.ofReal_pow] at hp hr
  have hd := hden (UL.Ip x) e M hsx hM he hMe
  have h := actual_log_derivative_jet_error M N hM4 hx' he hMe
    (1/2) C₀ C₁ K R (by norm_num) hC₀ hC₁ hK hR hd h₀ h₁ hp hr
  have heq : e^2=(M:ℝ)⁻¹ := by
    rw [inv_eq_one_div,eq_div_iff hm.ne']
    rw [mul_comm,hMe]
  have heqc : (e:ℂ)^2=(M:ℂ)⁻¹ := by
    have hc := congrArg Complex.ofReal heq
    simpa only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast] using hc
  rw [← heqc]
  simp only [derivativeJet,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  exact h

def realDerivativeJet (s : ℝ) (N : ℕ) (h : ℝ) : ℝ :=
  ((derivativeJet s N).eval (h:ℂ)).re

/-- The actual real-valued potential derivative obeys the same uniform
bound; no reality premise on the intermediate complex polynomial. -/
theorem uniform_real_log_derivative {b : ℝ} (hb : b<1/2)
    (N : ℕ) (hN : 1≤N) :
    ∃ H : ℕ, 4≤H ∧ ∃ C : ℝ, 0≤C ∧ ∀ M : ℕ, H≤M →
      ∀ x ∈ Icc (-b) b,
        |deriv (φM M) x-realDerivativeJet (UL.Ip x) N ((M:ℝ)⁻¹)|≤
          C/(M:ℝ)^(N+1) := by
  obtain ⟨H,hH,C,hC,h⟩ := uniform_literal_log_derivative hb N hN
  refine ⟨H,hH,C,hC,?_⟩
  intro M hM x hx
  have hval := h M hM x hx
  unfold realDerivativeJet
  push_cast
  have hh := Complex.abs_re_le_norm (((deriv (φM M) x:ℝ):ℂ)-
    (derivativeJet (UL.Ip x) N).eval ((M:ℂ)⁻¹))
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  exact hh.trans hval

end EulerianBridge.Saddle.ActualUniformLogDerivative20261203
#print axioms EulerianBridge.Saddle.ActualUniformLogDerivative20261203.compact_tilt_bound
#print axioms EulerianBridge.Saddle.ActualUniformLogDerivative20261203.uniform_literal_log_derivative
#print axioms EulerianBridge.Saddle.ActualUniformLogDerivative20261203.uniform_real_log_derivative
