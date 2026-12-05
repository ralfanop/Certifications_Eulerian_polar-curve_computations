import UniformLanczos.ActualManuscriptLogSeries20261204
import UniformLanczos.ActualCanonicalTruncation20261204

noncomputable section
open Complex Polynomial Finset Set
open EulerianBridge.Saddle.ActualNormalizedLogDensity20261204
open EulerianBridge.Saddle.ActualManuscriptLogSeries20261204
open EulerianBridge.Saddle.ActualCanonicalTruncation20261204
open EulerianBridge.Saddle.ActualQuotientUniformBounds20261203
open EulerianBridge.Saddle.ActualUniformLogDerivative20261203
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
namespace EulerianBridge.Saddle.ActualLogSeriesTruncation20261204

theorem real_denominator_continuous (N : ℕ) :
    CoeffContinuous (fun s => realDenominator s N) := by
  unfold realDenominator
  apply coeff_continuous_sum
  intro j hj
  apply coeff_continuous_mul
  · exact coeff_continuous_C _
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        (normalized_coeff_continuous _ _ _ _)))
  · intro i
    exact continuous_const

theorem log_jet_continuous (N : ℕ) : CoeffContinuous (fun s => logJet s N) := by
  have hsum : CoeffContinuous (fun s =>
      ∑ j ∈ range N,C (((j+1:ℕ):ℝ)⁻¹:ℂ)*(1-realDenominator s N)^(j+1)) := by
    apply coeff_continuous_sum
    intro j hj
    apply coeff_continuous_mul
    · intro i
      exact continuous_const
    · apply coeff_continuous_pow
      exact coeff_continuous_sub _ _ (fun i => continuous_const) (real_denominator_continuous N)
  intro j
  unfold logJet
  simp_rw [Polynomial.coeff_neg]
  exact (hsum j).neg

theorem log_jet_degree (s : ℝ) (N : ℕ) : (logJet s N).natDegree≤N*N := by
  have hD : (realDenominator s N).natDegree≤N := by
    unfold realDenominator
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
  have hu : (1-realDenominator s N).natDegree≤N :=
    (Polynomial.natDegree_sub_le_of_le (p:=(1:ℂ[X]))
      (by simp : (1:ℂ[X]).natDegree≤0) hD).trans (max_le (Nat.zero_le _) le_rfl)
  unfold logJet
  rw [Polynomial.natDegree_neg]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have hp : ((1-realDenominator s N)^(j+1)).natDegree≤N*N :=
    (Polynomial.natDegree_pow_le_of_le (j+1) hu).trans
      (Nat.mul_le_mul_right N (by have := mem_range.mp hj; omega))
  exact Polynomial.natDegree_mul_le.trans (by simpa using hp)

theorem real_denominator_constant (s : ℝ) (N : ℕ) :
    (realDenominator s N).coeff 0=1 := by
  have he := real_denominator_eval s 0 N
  rw [Complex.ofReal_zero] at he
  simp only [← Polynomial.coeff_zero_eq_eval_zero,denominator_constant,Complex.one_re,
    Complex.ofReal_one] at he
  exact he

/-- All powers beyond the requested order vanish coefficientwise;
this is the exact formal log-series truncation, not an estimate. -/
theorem log_power_vanish (s : ℝ) (N m j : ℕ) (hj : j < m) :
    ((1-realDenominator s N)^m).coeff j=0 := by
  have hd : X^1 ∣ 1-realDenominator s N := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    have : k=0 := by omega
    subst k
    simp [real_denominator_constant]
  obtain ⟨p,hp⟩ := hd
  have hh : X^m ∣ (1-realDenominator s N)^m := by
    refine ⟨p^m,?_⟩
    rw [hp,pow_one,mul_pow]
  exact (Polynomial.X_pow_dvd_iff.mp hh) j hj

def ell (N j : ℕ) (x : ℝ) : ℝ :=
  ((logJet (UL.Ip x) N).coeff j).re

theorem uniform_log_series {b : ℝ} (hb : b<1/2) (N : ℕ) (hN : 1≤N) :
    ∃ H : ℕ, 4≤H ∧ ∃ C : ℝ, 0≤C ∧ ∀ M : ℕ,H≤M →
      ∀ x ∈ Icc (-b) b,
        |actualLog M x-∑ j ∈ range N,ell N j x*((M:ℝ)⁻¹)^j|≤C/(M:ℝ)^N := by
  obtain ⟨σ,hσ,hs⟩ := compact_tilt_bound hb
  obtain ⟨H,hH,C,hC,hlog⟩ := uniform_log_jet hσ N hN
  have hNN : N≤N*N+1 := by
    have h := Nat.mul_le_mul_left N hN
    simp only [Nat.mul_one] at h
    omega
  obtain ⟨A,hA,htail⟩ := uniform_polynomial_tail (fun s => logJet s N)
    (log_jet_continuous N) (N*N) N hNN (fun s => log_jet_degree s N) σ
  refine ⟨H,hH,C+A,by positivity,?_⟩
  intro M hM x hx
  let s := UL.Ip x
  let e := epsM M
  let h : ℝ := (M:ℝ)⁻¹
  have he : 0<e := epsM_pos (by omega)
  have hMe : (M:ℝ)*e^2=1 := epsM_sq (by omega)
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have hh : 0≤h := inv_nonneg.mpr hm.le
  have hh1 : h≤1 := inv_le_one_of_one_le₀ hm1
  have heh : e^2=h := by
    dsimp [h]
    rw [inv_eq_one_div,eq_div_iff hm.ne',mul_comm,hMe]
  have hehc : (e:ℂ)^2=(h:ℂ) := by
    rw [← Complex.ofReal_pow,heh]
  have hval := hlog s e M (hs x hx) hM he hMe
  rw [heh,hehc] at hval
  have htail' := htail s h (hs x hx) hh hh1
  let T : ℂ := ∑ j ∈ range N,(logJet s N).coeff j*(h:ℂ)^j
  have hre : T.re=∑ j ∈ range N,ell N j x*h^j := by
    unfold T
    change Complex.reAddGroupHom (∑ j ∈ range N,_) =_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change ((logJet s N).coeff j*(h:ℂ)^j).re=_
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  have hreal := Complex.abs_re_le_norm ((logJet s N).eval (h:ℂ)-T)
  rw [Complex.sub_re,hre] at hreal
  have hreal' := hreal.trans htail'
  change |actualLog M x-((logJet s N).eval (h:ℂ)).re|≤C*h^N at hval
  change |actualLog M x-∑ j ∈ range N,ell N j x*h^j|≤_
  have hpow : h^N=1/(M:ℝ)^N := by dsimp [h]; rw [inv_pow,one_div]
  calc
    _ ≤ |actualLog M x-((logJet s N).eval (h:ℂ)).re|+
        |((logJet s N).eval (h:ℂ)).re-∑ j ∈ range N,ell N j x*h^j| := by
      rw [show actualLog M x-∑ j ∈ range N,ell N j x*h^j=
        (actualLog M x-((logJet s N).eval (h:ℂ)).re)+
        (((logJet s N).eval (h:ℂ)).re-∑ j ∈ range N,ell N j x*h^j) by ring]
      exact abs_add_le _ _
    _ ≤ C*h^N+A*h^N := add_le_add hval hreal'
    _ = _ := by rw [hpow]; ring

end EulerianBridge.Saddle.ActualLogSeriesTruncation20261204
#print axioms EulerianBridge.Saddle.ActualLogSeriesTruncation20261204.real_denominator_continuous
#print axioms EulerianBridge.Saddle.ActualLogSeriesTruncation20261204.log_jet_continuous
#print axioms EulerianBridge.Saddle.ActualLogSeriesTruncation20261204.log_jet_degree
#print axioms EulerianBridge.Saddle.ActualLogSeriesTruncation20261204.real_denominator_constant
#print axioms EulerianBridge.Saddle.ActualLogSeriesTruncation20261204.log_power_vanish
#print axioms EulerianBridge.Saddle.ActualLogSeriesTruncation20261204.uniform_log_series
