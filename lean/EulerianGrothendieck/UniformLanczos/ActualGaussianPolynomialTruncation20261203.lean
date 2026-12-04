import UniformLanczos.ActualGaussianUniformEnvelope20261203

noncomputable section
open Complex Polynomial Finset MeasureTheory Set Filter
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualGaussianExactTruncation20261203
open EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203
open EulerianBridge.Saddle.AllOrder20261127
namespace EulerianBridge.Saddle.ActualGaussianPolynomialTruncation20261203

theorem phase_degree_bound (s z : ℝ) (N : ℕ) :
    (phasePerturbation s z (N+1)).natDegree≤N := by
  unfold phasePerturbation
  have hp : (phasePolynomial s z (N+1)).natDegree≤N := by
    unfold phasePolynomial
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
  have hc : (C ((phasePolynomial s z (N+1)).coeff 0)).natDegree≤0 := by simp
  exact (Polynomial.natDegree_sub_le_of_le hp hc).trans
    (max_le le_rfl (Nat.zero_le N))

theorem exponential_degree_bound (s z : ℝ) (N L : ℕ) :
    (exponentialPolynomial s z (N+1) L).natDegree≤N*L := by
  unfold exponentialPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hp : (phasePerturbation s z (N+1)^m).natDegree≤N*L :=
    (Polynomial.natDegree_pow_le_of_le m (phase_degree_bound s z N)).trans (by
      rw [Nat.mul_comm m N]
      exact Nat.mul_le_mul_left N (Nat.le_of_lt (mem_range.mp hm)))
  exact (Polynomial.natDegree_mul_le.trans (by simpa using hp))

theorem full_jet_eval (s z : ℝ) (N L r J : ℕ) (e : ℂ) (hJ : N*L<J) :
    integrandJet s N L r J e z=
      ((z:ℂ)*I)^r*(Real.exp (-(κ 2 s*z^2)/2):ℂ)*
        (exponentialPolynomial s z (N+1) L).eval e := by
  rw [Polynomial.eval_eq_sum_range' ((exponential_degree_bound s z N L).trans_lt hJ)]
  unfold integrandJet weightedCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The discarded powers are bounded by e^K times an integrable Gaussian
envelope, uniformly in s and in the entire real z-axis. -/
theorem jet_truncation_error {σ : ℝ} (hσ : 0≤σ) (N L r K T : ℕ) :
    ∃ c D : ℝ, 0<c ∧ 0≤D ∧ ∀ s e z : ℝ, |s|≤σ → 0≤e → e≤1 →
      ‖integrandJet s N L r (K+T) (e:ℂ) z-integrandJet s N L r K (e:ℂ) z‖≤
        D*e^K*gaussianMajorant c (r+(K+T)+2*L) z := by
  obtain ⟨c,D,hc,hD,h⟩ := weighted_coeff_uniform hσ N L r (K+T)
  refine ⟨c,(T:ℝ)*D,hc,by positivity,?_⟩
  intro s e z hs he he1
  unfold integrandJet
  rw [Finset.sum_range_add,add_sub_cancel_left]
  calc
    _ ≤ ∑ j ∈ range T,‖weightedCoeff s N L r (K+j) z*(e:ℂ)^(K+j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range T,D*e^K*gaussianMajorant c (r+(K+T)+2*L) z := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
      have hp : e^(K+j)≤e^K := pow_le_pow_of_le_one he he1 (by omega)
      calc
        _ ≤ (D*gaussianMajorant c (r+(K+T)+2*L) z)*e^K :=
          mul_le_mul (h s z hs (K+j) (by have := mem_range.mp hj; omega)) hp
            (by positivity) (mul_nonneg hD (gaussianMajorant_nonneg _ _ _))
        _ = _ := by ring
    _ = _ := by simp; ring

end EulerianBridge.Saddle.ActualGaussianPolynomialTruncation20261203
#print axioms EulerianBridge.Saddle.ActualGaussianPolynomialTruncation20261203.phase_degree_bound
#print axioms EulerianBridge.Saddle.ActualGaussianPolynomialTruncation20261203.exponential_degree_bound
#print axioms EulerianBridge.Saddle.ActualGaussianPolynomialTruncation20261203.full_jet_eval
#print axioms EulerianBridge.Saddle.ActualGaussianPolynomialTruncation20261203.jet_truncation_error
