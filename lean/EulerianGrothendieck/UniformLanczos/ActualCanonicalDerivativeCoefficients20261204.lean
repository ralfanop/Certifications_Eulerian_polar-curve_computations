import UniformLanczos.ActualManuscriptGaussianCoefficients20261204

noncomputable section
open Complex Polynomial Finset Set
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
open EulerianBridge.Saddle.ActualUniformLogDerivative20261203
open EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204
namespace EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204

def Q (s : ℝ) (N : ℕ) : ℂ[X] :=
  quotientJet (numeratorJet s N) (denominatorJet s N) N

theorem quotient_coeff_eq (s : ℝ) (N j : ℕ) (hj : j<N) :
    (denominatorJet s N*Q s N).coeff j=canonicalA s j := by
  obtain ⟨R,hR⟩ := quotient_jet_factor (numeratorJet s N) (denominatorJet s N)
    N (denominator_constant s N)
  change denominatorJet s N*Q s N-numeratorJet s N=X^N*R at hR
  have h := congrArg (fun p : ℂ[X] => p.coeff j) hR
  simp only [Polynomial.coeff_sub,Polynomial.coeff_X_pow_mul',if_neg (show ¬ N≤j by omega)] at h
  exact (sub_eq_zero.mp h).trans (numerator_canonical s N j (by omega))

/-- The quotient coefficients are independent of all larger cutoffs.
Only coefficients strictly below the approximation order are used. -/
theorem quotient_coeff_stable (s : ℝ) (N K j : ℕ)
    (hjN : j<N) (hjK : j<K) : (Q s N).coeff j=(Q s K).coeff j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have he : (denominatorJet s N*Q s N).coeff j=
        (denominatorJet s K*Q s K).coeff j := by
      rw [quotient_coeff_eq s N j hjN,quotient_coeff_eq s K j hjK]
    rw [Polynomial.coeff_mul,Polynomial.coeff_mul] at he
    have hmem : (0,j)∈Finset.antidiagonal j := by simp [Finset.mem_antidiagonal]
    have hrest : (∑ a ∈ (Finset.antidiagonal j).erase (0,j),
        (denominatorJet s N).coeff a.1*(Q s N).coeff a.2)=
        ∑ a ∈ (Finset.antidiagonal j).erase (0,j),
        (denominatorJet s K).coeff a.1*(Q s K).coeff a.2 := by
      apply Finset.sum_congr rfl
      intro a ha
      have hne := (Finset.mem_erase.mp ha).1
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp ha).2
      have hlt : a.2<j := by
        by_contra! hn
        have h0 : a.1=0 := by omega
        have h1 : a.2=j := by omega
        exact hne (Prod.ext h0 h1)
      rw [denominator_canonical s N a.1 (by omega),
        denominator_canonical s K a.1 (by omega),
        ih a.2 hlt (by omega) (by omega)]
    have hN := Finset.sum_erase_add (s:=Finset.antidiagonal j)
      (f:=fun a => (denominatorJet s N).coeff a.1*(Q s N).coeff a.2) hmem
    have hK := Finset.sum_erase_add (s:=Finset.antidiagonal j)
      (f:=fun a => (denominatorJet s K).coeff a.1*(Q s K).coeff a.2) hmem
    simp only [denominator_constant,one_mul] at hN hK
    rw [← hN,← hK,hrest] at he
    exact add_left_cancel he

/-- Canonical all-order coefficient defined from the exact Fourier
quotient. It is independent of the chosen auxiliary cutoff. -/
def canonicalF (q : ℕ) (x : ℝ) : ℝ :=
  ((derivativeJet (UL.Ip x) (q+1)).coeff q).re

theorem canonical_f_zero (x : ℝ) : canonicalF 0 x=UL.Ip x := by
  simp [canonicalF,derivativeJet,Polynomial.coeff_X_mul_zero]

theorem canonical_f_stable (s : ℝ) (N j : ℕ) (hj : j≤N) :
    ((derivativeJet s N).coeff j).re=canonicalF j (UL.Lp s) := by
  unfold canonicalF
  rw [UL.Ip_Lp]
  cases j with
  | zero => simp [derivativeJet]
  | succ j =>
    simp only [derivativeJet,Polynomial.coeff_add,Polynomial.coeff_C,
      Nat.succ_ne_zero,if_false,zero_add,Polynomial.coeff_X_mul]
    exact congrArg Complex.re (quotient_coeff_stable s N (j+1+1) j (by omega) (by omega))

theorem canonical_a_zero (s : ℝ) : canonicalA s 0=G11 s := by
  unfold canonicalA normalizedCoeff G11 kc
  have hm := (μ_eval (κ 2 s)).2.2.1
  norm_num [Finset.sum_range_succ,raw_coefficient,Polynomial.coeff_one,hm] <;>
    push_cast <;> ring

theorem canonical_f_one (x : ℝ) : canonicalF 1 x=L1 (UL.Ip x) := by
  unfold canonicalF
  simp only [derivativeJet,Polynomial.coeff_add,Polynomial.coeff_C,
    Nat.one_ne_zero,if_false,zero_add,Polynomial.coeff_X_mul]
  have h := quotient_coeff_eq (UL.Ip x) 2 0 (by omega)
  rw [Polynomial.mul_coeff_zero,denominator_constant,one_mul,
    canonical_a_zero,id_G11] at h
  change ((Q (UL.Ip x) 2).coeff 0).re=_
  rw [h,Complex.ofReal_re]

/-- The first correction is exactly v'(x)/(2 v(x)), as in the text. -/
theorem canonical_f_one_manuscript {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    canonicalF 1 x=deriv (fun y : ℝ => κ 2 (UL.Ip y)) x/(2*κ 2 (UL.Ip x)) := by
  rw [canonical_f_one]
  have hd := (hasDerivAt_κ 2 (UL.Ip x)).comp x (hasDerivAt_Ip hx)
  change L1 (UL.Ip x) = deriv (κ 2 ∘ UL.Ip) x / (2 * κ 2 (UL.Ip x))
  rw [hd.deriv]
  unfold L1
  field_simp [(κ_two_pos (UL.Ip x)).ne']
  <;> ring

end EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
#print axioms EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204.quotient_coeff_eq
#print axioms EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204.quotient_coeff_stable
#print axioms EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204.canonical_f_zero
#print axioms EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204.canonical_f_stable
#print axioms EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204.canonical_a_zero
#print axioms EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204.canonical_f_one
#print axioms EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204.canonical_f_one_manuscript
