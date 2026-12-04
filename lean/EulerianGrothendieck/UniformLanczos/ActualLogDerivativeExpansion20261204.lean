import UniformLanczos.ActualLogSeriesTruncation20261204
import UniformLanczos.Lemma56

noncomputable section
open Complex Polynomial Finset Set
open UniformLanczos.Lemma56
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open EulerianBridge.Saddle.ActualCanonicalTruncation20261204
open EulerianBridge.Saddle.ActualNormalizedLogDensity20261204
open EulerianBridge.Saddle.ActualUniformLogDerivative20261203
namespace EulerianBridge.Saddle.ActualLogDerivativeExpansion20261204

theorem canonical_f_continuous (j : ℕ) :
    ContinuousOn (canonicalF j) (Ioo (-(1/2):ℝ) (1/2)) := by
  unfold canonicalF
  have hc := derivative_jet_continuous (j+1) j
  exact Complex.continuous_re.comp_continuousOn
    (hc.comp_continuousOn UL.Ip_continuousOn)

def logDerivativeCoeff (j : ℕ) (x : ℝ) : ℝ :=
  if j=0 then 0 else -canonicalF (j+1) x

theorem log_derivative_coeff_continuous (j : ℕ) :
    ContinuousOn (logDerivativeCoeff j) (Ioo (-(1/2):ℝ) (1/2)) := by
  unfold logDerivativeCoeff
  by_cases h : j=0
  · simp only [if_pos h]
    exact continuous_const.continuousOn
  · simp only [if_neg h]
    exact (canonical_f_continuous _).neg

theorem actual_log_derivative_continuous {M : ℕ} (hM : 4≤M) :
    ContinuousOn (deriv (actualLog M)) (Ioo (-(1/2):ℝ) (1/2)) := by
  let S := Ioo (-(1/2):ℝ) (1/2)
  have hlin : Continuous (fun x : ℝ => (M:ℝ)*x) := continuous_const.mul continuous_id
  have hw : Continuous (fun x : ℝ => w M ((M:ℝ)*x)) :=
    (w_continuous M (by omega)).comp hlin
  have hw' : Continuous (fun x : ℝ => deriv (w M) ((M:ℝ)*x)) :=
    (continuous_deriv_w hM).comp hlin
  have hφ : ContinuousOn (deriv (φM M)) S := by
    have hc : ContinuousOn (fun x => -(deriv (w M) ((M:ℝ)*x)/w M ((M:ℝ)*x))) S :=
      (hw'.continuousOn.div hw.continuousOn (fun x hx =>
        (w_scaled_pos (by omega : 2≤M) hx).ne')).neg
    apply hc.congr
    intro x hx
    exact (hasDerivAt_φM hM (w_scaled_pos (by omega : 2≤M) hx)).deriv
  have hL : Continuous L1 := continuous_iff_continuousAt.mpr
    (fun s => (hasDerivAt_L1 s).continuousAt)
  have hc : ContinuousOn (fun x : ℝ =>
      (M:ℝ)*(UL.Ip x-deriv (φM M) x)+L1 (UL.Ip x)) S :=
    (continuousOn_const.mul (UL.Ip_continuousOn.sub hφ)).add
      (hL.comp_continuousOn UL.Ip_continuousOn)
  apply hc.congr
  intro x hx
  exact (actualLog_hasDerivAt hM hx).deriv

/-- The derivative of the actual normalized log-density has the
candidate coefficients -f_(j+1), with the first-order normalization
term exactly canceled. -/
theorem uniform_log_derivative_series {b : ℝ} (hb : b<1/2) (N : ℕ) (hN : 1≤N) :
    ∃ H : ℕ, 4≤H ∧ ∃ C : ℝ, 0≤C ∧ ∀ M : ℕ,H≤M →
      ∀ x ∈ Icc (-b) b,
        |deriv (actualLog M) x-
          ∑ j ∈ range N,logDerivativeCoeff j x*((M:ℝ)⁻¹)^j|≤C/(M:ℝ)^N := by
  obtain ⟨H,hH,C,hC,hφ⟩ := uniform_canonical_derivative hb N hN
  refine ⟨H,hH,C,hC,?_⟩
  intro M hM x hx
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  let h : ℝ := (M:ℝ)⁻¹
  have hMh : (M:ℝ)*h=1 := mul_inv_cancel₀ hm.ne'
  have hx' : x∈Ioo (-(1/2):ℝ) (1/2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let P := ∑ j ∈ range (N+1),canonicalF j x*h^j
  let T := ∑ j ∈ range N,canonicalF (j+1) x*h^j
  let Q := ∑ j ∈ range N,logDerivativeCoeff j x*h^j
  have hP : P=UL.Ip x+h*T := by
    unfold P T
    rw [Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,mul_one,canonical_f_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring
  have hQ : Q= -T+L1 (UL.Ip x) := by
    cases N with
    | zero => omega
    | succ n =>
      have hz : logDerivativeCoeff 0 x = 0 := by simp [logDerivativeCoeff]
      have hs : ∀ j : ℕ, logDerivativeCoeff (j+1) x = -canonicalF (j+1+1) x := by
        intro j
        simp [logDerivativeCoeff]
      dsimp only [Q,T]
      rw [Finset.sum_range_succ',Finset.sum_range_succ']
      simp only [hs,hz,Nat.zero_add,pow_zero,mul_one,zero_mul,add_zero,
        zero_add,canonical_f_one,neg_mul,Finset.sum_neg_distrib]
      ring
  have hcalc : (M:ℝ)*(UL.Ip x-P)+L1 (UL.Ip x)=Q := by
    rw [hP,hQ]
    calc
      _ = -((M:ℝ)*h)*T+L1 (UL.Ip x) := by ring
      _ = _ := by rw [hMh]; ring
  have he : deriv (actualLog M) x-Q =
      -(M:ℝ)*(deriv (φM M) x-P) := by
    rw [(actualLog_hasDerivAt (hH.trans hM) hx').deriv,← hcalc]
    ring
  change |deriv (actualLog M) x-Q|≤_
  rw [he,abs_mul,abs_neg,abs_of_pos hm]
  calc
    _ ≤ (M:ℝ)*(C/(M:ℝ)^(N+1)) := mul_le_mul_of_nonneg_left (hφ M hM x hx) hm.le
    _ = _ := by rw [pow_succ]; field_simp [hm.ne'] <;> ring

end EulerianBridge.Saddle.ActualLogDerivativeExpansion20261204
#print axioms EulerianBridge.Saddle.ActualLogDerivativeExpansion20261204.canonical_f_continuous
#print axioms EulerianBridge.Saddle.ActualLogDerivativeExpansion20261204.log_derivative_coeff_continuous
#print axioms EulerianBridge.Saddle.ActualLogDerivativeExpansion20261204.actual_log_derivative_continuous
#print axioms EulerianBridge.Saddle.ActualLogDerivativeExpansion20261204.uniform_log_derivative_series
