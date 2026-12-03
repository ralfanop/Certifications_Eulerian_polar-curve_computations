import UniformLanczos.ActualGaussianMomentCoefficients20261203
import UniformLanczos.ActualExponentialJetOrder20261202

noncomputable section
open Complex Polynomial Finset MeasureTheory
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualExponentialJetOrder20261202
namespace EulerianBridge.Saddle.ActualGaussianExactTruncation20261203

def normalizedJet (s : ℝ) (N L r J : ℕ) (e : ℂ) : ℂ :=
  ∑ j ∈ range J, normalizedCoeff s N L r j*e^j

def integrandJet (s : ℝ) (N L r J : ℕ) (e : ℂ) (z : ℝ) : ℂ :=
  ∑ j ∈ range J,weightedCoeff s N L r j z*e^j

theorem jet_integral (s : ℝ) (N L r J : ℕ) (e : ℂ) :
    (∫ z : ℝ,integrandJet s N L r J e z)=
      (Real.sqrt (2*Real.pi/κ 2 s):ℂ)*normalizedJet s N L r J e := by
  unfold integrandJet normalizedJet
  rw [integral_finset_sum _ (fun j _ => (weighted_coefficient_integrable s N L r j).mul_const _)]
  simp_rw [MeasureTheory.integral_mul_const,weighted_coefficient_integral]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem normalized_coeff_stable (s : ℝ) (N K L T r j : ℕ)
    (hNK : N≤K) (hj : j<N+1) (hL : j<L) :
    normalizedCoeff s K (L+T) r j=normalizedCoeff s N L r j := by
  have he : weightedCoeff s K (L+T) r j=weightedCoeff s N L r j := by
    funext z
    unfold weightedCoeff
    rw [actual_jet_independent s z (N+1) (K+1) L T j (by omega) hj hL]
  have hi := congrArg (fun f : ℝ → ℂ => ∫ z : ℝ,f z) he
  change (∫ z : ℝ, weightedCoeff s K (L+T) r j z) =
    (∫ z : ℝ, weightedCoeff s N L r j z) at hi
  rw [weighted_coefficient_integral,weighted_coefficient_integral] at hi
  have hpos : 0<Real.sqrt (2*Real.pi/κ 2 s) := by
    exact Real.sqrt_pos.mpr (div_pos (by positivity) (κ_two_pos s))
  exact mul_left_cancel₀ (by exact_mod_cast hpos.ne') hi

/-- Exact even powers after integrating the zeroth Fourier moment. -/
theorem even_jet (s : ℝ) (N L K : ℕ) (e : ℂ) :
    normalizedJet s N L 0 (2*K) e =
      ∑ q ∈ range K,normalizedCoeff s N L 0 (2*q)*(e^2)^q := by
  induction K with
  | zero => simp [normalizedJet]
  | succ K ih =>
    unfold normalizedJet at *
    rw [show 2*(K+1)=2*K+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ]
    have h : Odd (0+(2*K+1)) := ⟨K,by omega⟩
    rw [normalized_coefficient_parity s N L 0 (2*K+1) h,zero_mul,add_zero,pow_mul]

/-- The first Fourier moment is odd in epsilon. -/
theorem odd_jet (s : ℝ) (N L K : ℕ) (e : ℂ) :
    normalizedJet s N L 1 (2*K) e =
      e*∑ q ∈ range K,normalizedCoeff s N L 1 (2*q+1)*(e^2)^q := by
  induction K with
  | zero => simp [normalizedJet]
  | succ K ih =>
    unfold normalizedJet at *
    rw [show 2*(K+1)=2*K+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ]
    have h : Odd (1+2*K) := ⟨K,by omega⟩
    rw [normalized_coefficient_parity s N L 1 (2*K) h,zero_mul,add_zero]
    rw [pow_succ e (2*K),pow_mul e 2 K]
    ring

end EulerianBridge.Saddle.ActualGaussianExactTruncation20261203
#print axioms EulerianBridge.Saddle.ActualGaussianExactTruncation20261203.jet_integral
#print axioms EulerianBridge.Saddle.ActualGaussianExactTruncation20261203.normalized_coeff_stable
#print axioms EulerianBridge.Saddle.ActualGaussianExactTruncation20261203.even_jet
#print axioms EulerianBridge.Saddle.ActualGaussianExactTruncation20261203.odd_jet
