import UniformLanczos.ActualSaddlepointJetStability20261202

noncomputable section
open Polynomial Finset
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
open EulerianBridge.Saddle.ActualSaddlepointJetStability20261202
namespace EulerianBridge.Saddle.ActualExponentialJetOrder20261202

/-- Congruence modulo X^N is preserved by arbitrary powers. -/
theorem power_jet_difference (p q : ℂ[X]) (N m : ℕ)
    (h : Polynomial.X^N ∣ p-q) : Polynomial.X^N ∣ p^m-q^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : p^(m+1)-q^(m+1)=p*(p^m-q^m)+(p-q)*q^m := by
      rw [pow_succ',pow_succ']
      ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left h _)

theorem exponential_phase_jet_stable (s z : ℝ) (N K L j : ℕ)
    (hNK : N≤K) (hj : j<N) :
    (exponentialPolynomial s z K L).coeff j =
      (exponentialPolynomial s z N L).coeff j := by
  unfold exponentialPolynomial
  rw [Polynomial.finset_sum_coeff,Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  have hd := power_jet_difference (phasePerturbation s z K)
    (phasePerturbation s z N) N m (perturbation_jet_stable s z N K hNK)
  have hc := (Polynomial.X_pow_dvd_iff.mp hd) j hj
  rw [Polynomial.coeff_sub,sub_eq_zero] at hc
  rw [hc]

/-- Simultaneous stability in the phase order and exponential order. -/
theorem actual_jet_independent (s z : ℝ) (N K L T j : ℕ)
    (hNK : N≤K) (hj : j<N) (hL : j<L) :
    (exponentialPolynomial s z K (L+T)).coeff j =
      (exponentialPolynomial s z N L).coeff j := by
  rw [exponential_coeff_stable s z K L T j hL]
  exact exponential_phase_jet_stable s z N K L j hNK hj

end EulerianBridge.Saddle.ActualExponentialJetOrder20261202
#print axioms EulerianBridge.Saddle.ActualExponentialJetOrder20261202.power_jet_difference
#print axioms EulerianBridge.Saddle.ActualExponentialJetOrder20261202.exponential_phase_jet_stable
#print axioms EulerianBridge.Saddle.ActualExponentialJetOrder20261202.actual_jet_independent
