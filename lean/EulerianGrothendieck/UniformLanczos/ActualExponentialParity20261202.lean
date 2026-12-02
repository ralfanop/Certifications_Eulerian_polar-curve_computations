import UniformLanczos.ActualPhaseParity20261202

noncomputable section
open Polynomial Finset
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
open EulerianBridge.Saddle.ActualPhaseParity20261202
namespace EulerianBridge.Saddle.ActualExponentialParity20261202

def ParityPair (p q : ℂ[X]) : Prop :=
  ∀ j : ℕ, p.coeff j=(-1:ℂ)^j*q.coeff j

theorem parity_product {p q u v : ℂ[X]} (hp : ParityPair p q) (hu : ParityPair u v) :
    ParityPair (p*u) (q*v) := by
  intro j
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h := Finset.mem_antidiagonal.mp ha
  rw [hp a.1,hu a.2,← show a.1+a.2=j from h,pow_add]
  ring

theorem parity_power {p q : ℂ[X]} (hp : ParityPair p q) (m : ℕ) :
    ParityPair (p^m) (q^m) := by
  induction m with
  | zero =>
    intro j
    by_cases h : j=0
    · subst j; simp
    · simp [Polynomial.coeff_one,h]
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact parity_product ih hp

theorem exponential_coeff_parity (s z : ℝ) (N L j : ℕ) :
    (exponentialPolynomial s (-z) N L).coeff j =
      (-1:ℂ)^j*(exponentialPolynomial s z N L).coeff j := by
  unfold exponentialPolynomial
  rw [Polynomial.finset_sum_coeff,Polynomial.finset_sum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    parity_power (perturbation_coefficient_parity s z N) m j]
  ring

end EulerianBridge.Saddle.ActualExponentialParity20261202
#print axioms EulerianBridge.Saddle.ActualExponentialParity20261202.parity_product
#print axioms EulerianBridge.Saddle.ActualExponentialParity20261202.parity_power
#print axioms EulerianBridge.Saddle.ActualExponentialParity20261202.exponential_coeff_parity
