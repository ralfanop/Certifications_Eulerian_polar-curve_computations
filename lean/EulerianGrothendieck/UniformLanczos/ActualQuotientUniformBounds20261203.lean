import UniformLanczos.ActualNormalizedFourierJet20261203
import UniformLanczos.ActualGaussianUniformEnvelope20261203

noncomputable section
open Complex Polynomial Finset Set
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
open EulerianBridge.Saddle.ActualSaddleLogDerivative20261203
open EulerianBridge.Saddle.ActualNormalizedFourierJet20261203
namespace EulerianBridge.Saddle.ActualQuotientUniformBounds20261203

theorem moment_continuous (n : ℕ) : Continuous (fun s : ℝ => μ (κ 2 s) n) := by
  unfold μ
  by_cases h : Even n
  · simp only [if_pos h]
    exact Complex.continuous_ofReal.comp (continuous_const.div ((continuous_κ 2).pow _) (fun s =>
      pow_ne_zero _ (κ_two_pos s).ne'))
  · simp only [if_neg h]
    exact continuous_const

theorem normalized_coeff_continuous (N L r j : ℕ) :
    Continuous (fun s : ℝ => normalizedCoeff s N L r j) := by
  unfold normalizedCoeff
  exact continuous_finset_sum _ (fun m _ =>
    (continuous_const.mul (raw_power_coeff_continuous N m j)).mul (moment_continuous _))

/-- Uniform bounds derived from the literal finite coefficient functions,
not assumptions about the quotient jet. -/
theorem denominator_numerator_uniform {σ : ℝ} (hσ : 0≤σ) (N : ℕ) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ s h : ℝ, |s|≤σ → 0≤h → h≤1 →
      ‖1-(denominatorJet s N).eval (h:ℂ)‖≤A*h ∧
      ‖(numeratorJet s N).eval (h:ℂ)‖≤B := by
  let a : ℝ → ℝ := fun s => ∑ j ∈ range N,
    ‖normalizedCoeff s (2*N+1) (2*N+2) 0 (2*(j+1))‖
  let b : ℝ → ℝ := fun s => ∑ j ∈ range (N+1),
    ‖normalizedCoeff s (2*N+1) (2*N+2) 1 (2*j+1)‖
  have ha : Continuous a := continuous_finset_sum _ (fun j _ =>
    (normalized_coeff_continuous _ _ _ _).norm)
  have hb : Continuous b := continuous_finset_sum _ (fun j _ =>
    (normalized_coeff_continuous _ _ _ _).norm)
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=-σ) (b:=σ)).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=-σ) (b:=σ)).exists_bound_of_continuousOn hb.continuousOn
  refine ⟨|A|,|B|,abs_nonneg _,abs_nonneg _,?_⟩
  intro s h hs hh hh1
  have ha0 : 0≤a s := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hb0 : 0≤b s := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have ha' := hA s (abs_le.mp hs)
  have hb' := hB s (abs_le.mp hs)
  rw [Real.norm_eq_abs,abs_of_nonneg ha0] at ha'
  rw [Real.norm_eq_abs,abs_of_nonneg hb0] at hb'
  have hn : ‖(h:ℂ)‖=h := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
  have hq : (denominatorJet s N).eval (h:ℂ)=
      1+∑ j ∈ range N,normalizedCoeff s (2*N+1) (2*N+2) 0 (2*(j+1))*(h:ℂ)^(j+1) := by
    unfold denominatorJet
    simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    rw [Finset.sum_range_succ']
    have hz := normalized_zero_coefficient s (2*N+1) (2*N+1)
    rw [show 2*N+1+1=2*N+2 by omega] at hz
    simp only [Nat.mul_zero,pow_zero,mul_one,hz]
    ring
  constructor
  · rw [hq,show (1:ℂ)-(1+∑ j ∈ range N,
      normalizedCoeff s (2*N+1) (2*N+2) 0 (2*(j+1))*(h:ℂ)^(j+1))=
      -(∑ j ∈ range N,normalizedCoeff s (2*N+1) (2*N+2) 0 (2*(j+1))*(h:ℂ)^(j+1)) by ring,
      norm_neg]
    calc
      _ ≤ ∑ j ∈ range N,‖normalizedCoeff s (2*N+1) (2*N+2) 0 (2*(j+1))*(h:ℂ)^(j+1)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ range N,‖normalizedCoeff s (2*N+1) (2*N+2) 0 (2*(j+1))‖*h := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul,norm_pow,hn]
        exact mul_le_mul_of_nonneg_left
          (by calc h^(j+1) ≤ h^1 := pow_le_pow_of_le_one hh hh1 (by omega)
                 _ = h := pow_one _)
          (norm_nonneg _)
      _ = a s*h := by unfold a; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ha'.trans (le_abs_self A)) hh
  · unfold numeratorJet
    simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    calc
      _ ≤ ∑ j ∈ range (N+1),‖normalizedCoeff s (2*N+1) (2*N+2) 1 (2*j+1)*(h:ℂ)^j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ range (N+1),‖normalizedCoeff s (2*N+1) (2*N+2) 1 (2*j+1)‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul,norm_pow,hn]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (pow_le_one₀ hh hh1 (n:=j)) (norm_nonneg _)
      _ ≤ _ := hb'.trans (le_abs_self B)

theorem uniform_quotient_bounds {σ : ℝ} (hσ : 0≤σ) (N : ℕ) :
    ∃ K R : ℝ, 0≤K ∧ 0≤R ∧ ∀ s h : ℝ, |s|≤σ → 0≤h → h≤1 →
      ‖(quotientJet (numeratorJet s N) (denominatorJet s N) N).eval (h:ℂ)‖≤K ∧
      ‖(numeratorJet s N).eval (h:ℂ)-
        (denominatorJet s N).eval (h:ℂ)*
        (quotientJet (numeratorJet s N) (denominatorJet s N) N).eval (h:ℂ)‖≤R*h^N := by
  obtain ⟨A,B,hA,hB,h⟩ := denominator_numerator_uniform hσ N
  let K := B*(∑ j ∈ range N,A^j)
  refine ⟨K,B*A^N,by dsimp [K]; positivity,by positivity,?_⟩
  intro s t hs ht ht1
  let p := (numeratorJet s N).eval (t:ℂ)
  let q := (denominatorJet s N).eval (t:ℂ)
  obtain ⟨hq,hp⟩ := h s t hs ht ht1
  have hQ : (quotientJet (numeratorJet s N) (denominatorJet s N) N).eval (t:ℂ)=
      p*∑ j ∈ range N,(1-q)^j := by
    simp [quotientJet,Polynomial.eval_finset_sum,p,q]
  have hq1 : ‖1-q‖≤A := hq.trans (by simpa using mul_le_mul_of_nonneg_left ht1 hA)
  constructor
  · rw [hQ,norm_mul]
    calc
      _ ≤ B*(∑ j ∈ range N,‖(1-q)^j‖) :=
        mul_le_mul hp (norm_sum_le _ _) (norm_nonneg _) hB
      _ ≤ _ := by
        dsimp [K]
        apply mul_le_mul_of_nonneg_left _ hB
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hq1 _
  · rw [hQ]
    change ‖p-q*(p*∑ j ∈ range N,(1-q)^j)‖≤_
    have hg : q*(∑ j ∈ range N,(1-q)^j)=1-(1-q)^N := by
      have haux (v : ℂ) (n : ℕ) : (1-v)*(∑ j ∈ range n,v^j)=1-v^n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring
      convert haux (1-q) N using 1 <;> ring
    rw [show p-q*(p*∑ j ∈ range N,(1-q)^j)=
      p*(1-q*(∑ j ∈ range N,(1-q)^j)) by ring,hg,sub_sub_cancel,norm_mul,norm_pow]
    calc
      _ ≤ B*(A*t)^N := mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) hq _)
        (by positivity) hB
      _ = _ := by rw [mul_pow]; ring

theorem normalized_denominator_separated {σ : ℝ} (hσ : 0≤σ) (N : ℕ)
    (hN : 1≤N) :
    ∃ H : ℕ, 4≤H ∧ ∀ (s e : ℝ) (M : ℕ), |s|≤σ → H≤M →
      0<e → (M:ℝ)*e^2=1 → (1/2:ℝ)≤‖evenMoment s M e‖ := by
  obtain ⟨A,B,hA,hB,h⟩ := denominator_numerator_uniform hσ N
  obtain ⟨C,D,hC,hD,hfour⟩ := normalized_fourier_jet_uniform hσ N
  obtain ⟨H,hH⟩ := exists_nat_gt (max 4 (2*(A+C)))
  have H4 : 4≤H := by exact_mod_cast (show (4:ℝ)≤H from (le_max_left _ _).trans hH.le)
  refine ⟨H,H4,?_⟩
  intro s e M hs hM he hMe
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have he2 : e^2≤1 := by nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg e)]
  have hpow : (e^2)^N≤e^2 := by
    calc _ ≤ (e^2)^1 := pow_le_pow_of_le_one (sq_nonneg e) he2 hN
         _ = _ := pow_one _
  have hMlarge : 2*(A+C)≤(M:ℝ) :=
    ((le_max_right _ _).trans hH.le).trans (by exact_mod_cast hM)
  have hsmall : (A+C)*e^2≤1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hMlarge (sq_nonneg e)]
  have hc := (hfour s e M hs (H4.trans hM) he hMe).1
  have ha := (h s (e^2) hs (sq_nonneg e) he2).1
  rw [Complex.ofReal_pow] at ha
  have ht : ‖1-evenMoment s M e‖≤1/2 := by
    calc
      _ ≤ ‖1-(denominatorJet s N).eval ((e:ℂ)^2)‖+
          ‖(denominatorJet s N).eval ((e:ℂ)^2)-evenMoment s M e‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A*e^2+C*(e^2)^N := add_le_add ha (by rwa [norm_sub_rev])
      _ ≤ (A+C)*e^2 := by nlinarith [mul_le_mul_of_nonneg_left hpow hC]
      _ ≤ _ := hsmall
  have htri := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (evenMoment s M e) 0
  simp only [sub_zero,norm_one] at htri
  linarith

end EulerianBridge.Saddle.ActualQuotientUniformBounds20261203
#print axioms EulerianBridge.Saddle.ActualQuotientUniformBounds20261203.moment_continuous
#print axioms EulerianBridge.Saddle.ActualQuotientUniformBounds20261203.normalized_coeff_continuous
#print axioms EulerianBridge.Saddle.ActualQuotientUniformBounds20261203.denominator_numerator_uniform
#print axioms EulerianBridge.Saddle.ActualQuotientUniformBounds20261203.uniform_quotient_bounds
#print axioms EulerianBridge.Saddle.ActualQuotientUniformBounds20261203.normalized_denominator_separated
