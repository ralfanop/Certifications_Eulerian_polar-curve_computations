import UniformLanczos.ActualNormalizedLogDensity20261204
import UniformLanczos.ActualCanonicalTruncation20261204

noncomputable section
open Complex Polynomial Finset Set
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
open EulerianBridge.Saddle.ActualSaddleLogDerivative20261203
open EulerianBridge.Saddle.ActualNormalizedFourierJet20261203
open EulerianBridge.Saddle.ActualQuotientUniformBounds20261203
namespace EulerianBridge.Saddle.ActualManuscriptLogSeries20261204

/-- Real Gaussian denominator coefficients, embedded in C[X]. -/
def realDenominator (s : ℝ) (N : ℕ) : ℂ[X] :=
  ∑ j ∈ range (N+1),C ((normalizedCoeff s (2*N+1) (2*N+2) 0 (2*j)).re:ℂ)*X^j

/-- Formal finite logarithm of the actual Gaussian series.
At degree k≤N this is the coefficient of log(1+sum d_k h^k). -/
def logJet (s : ℝ) (N : ℕ) : ℂ[X] :=
  -∑ j ∈ range N,C (((j+1:ℕ):ℝ)⁻¹:ℂ)*(1-realDenominator s N)^(j+1)

theorem real_denominator_eval (s h : ℝ) (N : ℕ) :
    (realDenominator s N).eval (h:ℂ)=((denominatorJet s N).eval (h:ℂ)).re := by
  have hr : ((denominatorJet s N).eval (h:ℂ)).re =
      ∑ j ∈ range (N+1),(normalizedCoeff s (2*N+1) (2*N+2) 0 (2*j)).re*h^j := by
    unfold denominatorJet
    simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    change Complex.reAddGroupHom (∑ j ∈ range (N+1),_) =_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (normalizedCoeff s (2*N+1) (2*N+2) 0 (2*j)*(h:ℂ)^j).re=_
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hr]
  unfold realDenominator
  push_cast
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]

theorem log_jet_eval (s h : ℝ) (N : ℕ) :
    ((logJet s N).eval (h:ℂ)).re =
      -(∑ j ∈ range N,
        (1-((denominatorJet s N).eval (h:ℂ)).re)^(j+1)/((j+1:ℕ):ℝ)) := by
  let d := ((denominatorJet s N).eval (h:ℂ)).re
  have he : (logJet s N).eval (h:ℂ)=
      ((-(∑ j ∈ range N,(1-d)^(j+1)/((j+1:ℕ):ℝ)):ℝ):ℂ) := by
    unfold logJet
    simp only [Polynomial.eval_neg,Polynomial.eval_finset_sum,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,
      real_denominator_eval]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [d]
    rw [div_eq_mul_inv]
    ring
  rw [he,Complex.ofReal_re]

/-- Lipschitz bound for the logarithm away from zero, proved using
log t≤t-1 rather than a derivative hypothesis. -/
theorem log_lipschitz_half {x y : ℝ} (hx : 1/2≤x) (hy : 1/2≤y) :
    |Real.log x-Real.log y|≤2*|x-y| := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have aux (a b : ℝ) (ha : 1/2≤a) (hab : a≤b) :
      Real.log b-Real.log a≤2*(b-a) := by
    have ha0 : 0<a := by linarith
    have hb0 : 0<b := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h
    calc
      _ ≤ b/a-1 := h
      _ = (b-a)/a := by field_simp [ha0.ne'] <;> ring
      _ ≤ _ := by
        apply (div_le_iff₀ ha0).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha)]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx0 h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [aux x y hx h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy0 h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux y x hy h

/-- Uniform logarithmic approximation of the normalized actual
Fourier moment. This proves the logarithmic value expansion without
differentiating an asymptotic remainder. -/
theorem uniform_log_jet {σ : ℝ} (hσ : 0≤σ) (N : ℕ) (hN : 1≤N) :
    ∃ H : ℕ, 4≤H ∧ ∃ C : ℝ, 0≤C ∧ ∀ (s e : ℝ) (M : ℕ),
      |s|≤σ → H≤M → 0<e → (M:ℝ)*e^2=1 →
      |Real.log (evenMoment s M e).re-
        ((logJet s N).eval ((e:ℂ)^2)).re|≤C*(e^2)^N := by
  obtain ⟨A,B,hA,hB,hden⟩ := denominator_numerator_uniform hσ N
  obtain ⟨C,D,hC,hD,hfour⟩ := normalized_fourier_jet_uniform hσ N
  obtain ⟨H,hH⟩ := exists_nat_gt (max 4 (2*(A+C+1)))
  have H4 : 4≤H := by exact_mod_cast (show (4:ℝ)≤H from (le_max_left _ _).trans hH.le)
  refine ⟨H,H4,2*C+2*A^(N+1),by positivity,?_⟩
  intro s e M hs hM he hMe
  let h := e^2
  have hh : 0≤h := sq_nonneg e
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have hh1 : h≤1 := by
    change e^2≤1
    nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg e)]
  have hp : h^N≤h := by
    calc _ ≤ h^1 := pow_le_pow_of_le_one hh hh1 hN
         _ = _ := pow_one _
  have hMlarge : 2*(A+C+1)≤(M:ℝ) :=
    ((le_max_right _ _).trans hH.le).trans (by exact_mod_cast hM)
  have hsmall : (A+C)*h≤1/2 := by
    change (A+C)*e^2≤1/2
    nlinarith [mul_le_mul_of_nonneg_right hMlarge (sq_nonneg e)]
  let y := (evenMoment s M e).re
  let d := ((denominatorJet s N).eval (h:ℂ)).re
  have hc := (hfour s e M hs (H4.trans hM) he hMe).1
  have ha := (hden s h hs hh hh1).1
  have hcast : (h:ℂ)=(e:ℂ)^2 := Complex.ofReal_pow _ _
  rw [← hcast] at hc
  have h0 : |1-d|≤A*h := by
    have hd := Complex.abs_re_le_norm ((1:ℂ)-(denominatorJet s N).eval (h:ℂ))
    simpa only [Complex.sub_re,Complex.one_re,d] using hd.trans ha
  have h1 : |y-d|≤C*h^N := by
    have hd := Complex.abs_re_le_norm (evenMoment s M e-(denominatorJet s N).eval (h:ℂ))
    simpa only [Complex.sub_re,y,d,h] using hd.trans hc
  have h0' : |1-d|≤1/2 := h0.trans (by nlinarith [mul_nonneg hC hh])
  have hy : |1-y|≤1/2 := by
    calc
      _ ≤ |1-d|+|d-y| := by
        rw [show 1-y=(1-d)+(d-y) by ring]
        exact abs_add_le _ _
      _ ≤ A*h+C*h^N := add_le_add h0 (by rwa [abs_sub_comm])
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hp hC]
  have hdpos : 1/2≤d := by have := (abs_le.mp h0').2; linarith
  have hypos : 1/2≤y := by have := (abs_le.mp hy).2; linarith
  have hlip := (log_lipschitz_half hypos hdpos).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have ht := Real.abs_log_sub_add_sum_range_le (x:=1-d) (by linarith : |1-d|<1) N
  have hte : 1-(1-d)=d := by ring
  rw [hte] at ht
  have htail : |Real.log d-((logJet s N).eval (h:ℂ)).re|≤2*A^(N+1)*h^N := by
    rw [log_jet_eval]
    change |Real.log d- -(∑ j ∈ range N,(1-d)^(j+1)/((j+1:ℕ):ℝ))|≤_
    rw [show Real.log d- -(∑ j ∈ range N,(1-d)^(j+1)/((j+1:ℕ):ℝ))=
        (∑ j ∈ range N,(1-d)^(j+1)/((j+1:ℕ):ℝ))+Real.log d by ring]
    simp only [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ |1-d|^(N+1)/(1-|1-d|) := ht
      _ ≤ 2*|1-d|^(N+1) := by
        apply (div_le_iff₀ (by linarith : 0<1-|1-d|)).2
        nlinarith [pow_nonneg (abs_nonneg (1-d)) (N+1)]
      _ ≤ 2*(A*h)^(N+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) h0 _) (by norm_num)
      _ = (2*A^(N+1))*h^(N+1) := by rw [mul_pow]; ring
      _ ≤ (2*A^(N+1))*h^N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh hh1 (show N≤N+1 by omega))
          (by positivity)
  rw [← hcast]
  change |Real.log y-((logJet s N).eval (h:ℂ)).re|≤_
  calc
    _ ≤ |Real.log y-Real.log d|+|Real.log d-((logJet s N).eval (h:ℂ)).re| := by
      rw [show Real.log y-((logJet s N).eval (h:ℂ)).re=
        (Real.log y-Real.log d)+(Real.log d-((logJet s N).eval (h:ℂ)).re) by ring]
      exact abs_add_le _ _
    _ ≤ 2*(C*h^N)+2*A^(N+1)*h^N := add_le_add hlip htail
    _ = _ := by dsimp [h]; ring

end EulerianBridge.Saddle.ActualManuscriptLogSeries20261204
#print axioms EulerianBridge.Saddle.ActualManuscriptLogSeries20261204.real_denominator_eval
#print axioms EulerianBridge.Saddle.ActualManuscriptLogSeries20261204.log_jet_eval
#print axioms EulerianBridge.Saddle.ActualManuscriptLogSeries20261204.log_lipschitz_half
#print axioms EulerianBridge.Saddle.ActualManuscriptLogSeries20261204.uniform_log_jet
