import UniformLanczos.ActualSaddlepointCoefficients20261202

noncomputable section
open Polynomial Finset
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
namespace EulerianBridge.Saddle.ActualSaddlepointJetStability20261202

theorem perturbation_pow_divisible (s z : ℝ) (N m : ℕ) :
    Polynomial.X^m ∣ phasePerturbation s z N^m := by
  obtain ⟨q,hq⟩ := perturbation_divisible s z N
  refine ⟨q^m,?_⟩
  rw [hq,mul_pow,pow_one]

theorem perturbation_pow_coeff_zero (s z : ℝ) (N m j : ℕ) (hj : j<m) :
    (phasePerturbation s z N^m).coeff j=0 :=
  (Polynomial.X_pow_dvd_iff.mp (perturbation_pow_divisible s z N m)) j hj

/-- All coefficients below degree L are independent of additional
exponential summands, not just for the first few Taylor orders. -/
theorem exponential_coeff_stable_succ (s z : ℝ) (N L j : ℕ) (hj : j<L) :
    (exponentialPolynomial s z N (L+1)).coeff j =
      (exponentialPolynomial s z N L).coeff j := by
  unfold exponentialPolynomial
  rw [Finset.sum_range_succ,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    perturbation_pow_coeff_zero s z N L j hj,mul_zero,add_zero]

theorem exponential_coeff_stable (s z : ℝ) (N L t j : ℕ) (hj : j<L) :
    (exponentialPolynomial s z N (L+t)).coeff j =
      (exponentialPolynomial s z N L).coeff j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ,exponential_coeff_stable_succ s z N (L+t) j (by omega),ih]

theorem phase_jet_stable (s z : ℝ) (N K j : ℕ) (hNK : N≤K) (hj : j<N) :
    (phasePolynomial s z K).coeff j=(phasePolynomial s z N).coeff j := by
  rw [phase_coeff,phase_coeff,if_pos (hj.trans_le hNK),if_pos hj]

theorem perturbation_jet_stable (s z : ℝ) (N K : ℕ) (hNK : N≤K) :
    Polynomial.X^N ∣ phasePerturbation s z K-phasePerturbation s z N := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  have h0 := phase_jet_stable s z N K 0 hNK (by omega)
  have h := phase_jet_stable s z N K j hNK hj
  simp only [phasePerturbation,Polynomial.coeff_sub,h,h0,sub_self]

end EulerianBridge.Saddle.ActualSaddlepointJetStability20261202
#print axioms EulerianBridge.Saddle.ActualSaddlepointJetStability20261202.perturbation_pow_divisible
#print axioms EulerianBridge.Saddle.ActualSaddlepointJetStability20261202.perturbation_pow_coeff_zero
#print axioms EulerianBridge.Saddle.ActualSaddlepointJetStability20261202.exponential_coeff_stable_succ
#print axioms EulerianBridge.Saddle.ActualSaddlepointJetStability20261202.exponential_coeff_stable
#print axioms EulerianBridge.Saddle.ActualSaddlepointJetStability20261202.phase_jet_stable
#print axioms EulerianBridge.Saddle.ActualSaddlepointJetStability20261202.perturbation_jet_stable
