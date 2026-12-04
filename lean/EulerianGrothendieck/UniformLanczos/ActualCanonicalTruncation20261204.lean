import UniformLanczos.ActualCanonicalDerivativeCoefficients20261204
import UniformLanczos.ActualQuotientUniformBounds20261203

noncomputable section
open Complex Polynomial Finset Set
open EulerianBridge.Saddle.ActualManuscriptGaussianCoefficients20261204
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open EulerianBridge.Saddle.ActualUniformLogDerivative20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
open EulerianBridge.Saddle.ActualQuotientUniformBounds20261203
namespace EulerianBridge.Saddle.ActualCanonicalTruncation20261204

def CoeffContinuous (p : ℝ → ℂ[X]) : Prop :=
  ∀ j : ℕ, Continuous (fun s : ℝ => (p s).coeff j)

theorem coeff_continuous_C (a : ℝ → ℂ) (ha : Continuous a) :
    CoeffContinuous (fun s => C (a s)) := by
  intro j
  by_cases hj : j=0
  · simp only [Polynomial.coeff_C,if_pos hj]
    exact ha
  · simp only [Polynomial.coeff_C,if_neg hj]
    exact continuous_const

theorem coeff_continuous_add (p q : ℝ → ℂ[X]) (hp : CoeffContinuous p)
    (hq : CoeffContinuous q) : CoeffContinuous (fun s => p s+q s) := by
  intro j
  simpa only [Polynomial.coeff_add] using (hp j).add (hq j)

theorem coeff_continuous_sub (p q : ℝ → ℂ[X]) (hp : CoeffContinuous p)
    (hq : CoeffContinuous q) : CoeffContinuous (fun s => p s-q s) := by
  intro j
  simpa only [Polynomial.coeff_sub] using (hp j).sub (hq j)

theorem coeff_continuous_mul (p q : ℝ → ℂ[X]) (hp : CoeffContinuous p)
    (hq : CoeffContinuous q) : CoeffContinuous (fun s => p s*q s) := by
  intro j
  simp_rw [Polynomial.coeff_mul]
  exact continuous_finset_sum _ (fun a _ => (hp a.1).mul (hq a.2))

theorem coeff_continuous_pow (p : ℝ → ℂ[X]) (hp : CoeffContinuous p)
    (n : ℕ) : CoeffContinuous (fun s => p s^n) := by
  induction n with
  | zero =>
    intro j
    simp only [pow_zero]
    exact continuous_const
  | succ n ih =>
    simpa only [pow_succ] using coeff_continuous_mul (fun s => p s^n) p ih hp

theorem coeff_continuous_sum {ι : Type*} (S : Finset ι) (p : ι → ℝ → ℂ[X])
    (hp : ∀ i∈S,CoeffContinuous (p i)) :
    CoeffContinuous (fun s => ∑ i ∈ S,p i s) := by
  intro j
  simp_rw [Polynomial.finset_sum_coeff]
  exact continuous_finset_sum _ (fun i hi => hp i hi j)

theorem derivative_jet_continuous (N : ℕ) :
    CoeffContinuous (fun s => derivativeJet s N) := by
  have hd : CoeffContinuous (fun s => denominatorJet s N) := by
    unfold denominatorJet
    apply coeff_continuous_sum
    intro j hj
    apply coeff_continuous_mul
    · exact coeff_continuous_C _ (normalized_coeff_continuous _ _ _ _)
    · intro i
      exact continuous_const
  have hn : CoeffContinuous (fun s => numeratorJet s N) := by
    unfold numeratorJet
    apply coeff_continuous_sum
    intro j hj
    apply coeff_continuous_mul
    · exact coeff_continuous_C _ (normalized_coeff_continuous _ _ _ _)
    · intro i
      exact continuous_const
  have hQ : CoeffContinuous (fun s => Q s N) := by
    unfold Q quotientJet
    apply coeff_continuous_mul _ _ hn
    apply coeff_continuous_sum
    intro j hj
    apply coeff_continuous_pow
    exact coeff_continuous_sub _ _ (fun i => continuous_const) hd
  unfold derivativeJet
  apply coeff_continuous_add
  · exact coeff_continuous_C _ Complex.continuous_ofReal
  · exact coeff_continuous_mul _ _ (fun i => continuous_const) hQ

theorem derivative_jet_degree (s : ℝ) (N : ℕ) :
    (derivativeJet s N).natDegree≤1+N+N*N := by
  have hd : (denominatorJet s N).natDegree≤N := by
    unfold denominatorJet
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
  have hn : (numeratorJet s N).natDegree≤N := by
    unfold numeratorJet
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
  have hu : (1-denominatorJet s N).natDegree≤N := by
    exact (Polynomial.natDegree_sub_le_of_le (p:=(1:ℂ[X])) (by simp : (1:ℂ[X]).natDegree≤0) hd).trans
      (max_le (Nat.zero_le _) le_rfl)
  have hsum : (∑ j ∈ range N,(1-denominatorJet s N)^j).natDegree≤N*N := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_pow_le_of_le j hu).trans
      (Nat.mul_le_mul_right N (Nat.le_of_lt (mem_range.mp hj)))
  have hq : (Q s N).natDegree≤N+N*N := by
    unfold Q quotientJet
    exact Polynomial.natDegree_mul_le_of_le hn hsum
  have hx : (X*Q s N).natDegree≤1+N+N*N :=
    (Polynomial.natDegree_mul_le_of_le (by simp : (X:ℂ[X]).natDegree≤1) hq).trans (by omega)
  change (C (s:ℂ)+X*Q s N).natDegree≤1+N+N*N
  exact (Polynomial.natDegree_add_le_of_le (by simp : (C (s:ℂ)).natDegree≤0) hx).trans
    (max_le (Nat.zero_le _) le_rfl)

/-- On a compact tilt interval any finite polynomial family with
continuous coefficients has a uniform high-degree remainder. -/
theorem uniform_polynomial_tail (p : ℝ → ℂ[X]) (hp : CoeffContinuous p)
    (J n : ℕ) (hn : n≤J+1) (hJ : ∀ s,(p s).natDegree≤J)
    (σ : ℝ) :
    ∃ A : ℝ, 0≤A ∧ ∀ s h : ℝ, |s|≤σ → 0≤h → h≤1 →
      ‖(p s).eval (h:ℂ)-∑ j ∈ range n,(p s).coeff j*(h:ℂ)^j‖≤A*h^n := by
  let T := J+1-n
  let F : ℝ → ℝ := fun s => ∑ j ∈ range T,‖(p s).coeff (n+j)‖
  have hF : Continuous F := continuous_finset_sum _ (fun j _ => (hp _).norm)
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=-σ) (b:=σ)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro s h hs hh hh1
  have he : n+T=J+1 := by dsimp [T]; omega
  have hdeg : (p s).natDegree<n+T := by rw [he]; exact Nat.lt_succ_of_le (hJ s)
  rw [Polynomial.eval_eq_sum_range' hdeg,Finset.sum_range_add,add_sub_cancel_left]
  have hF0 : 0≤F s := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hbound := hA s (abs_le.mp hs)
  rw [Real.norm_eq_abs,abs_of_nonneg hF0] at hbound
  calc
    _ ≤ ∑ j ∈ range T,‖(p s).coeff (n+j)*(h:ℂ)^(n+j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range T,‖(p s).coeff (n+j)‖*h^n := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh hh1 (by omega)) (norm_nonneg _)
    _ = F s*h^n := by unfold F; rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbound.trans (le_abs_self _)) (pow_nonneg hh _)

/-- Literal canonical finite-order expansion, rather than an
untruncated polynomial approximation. Coefficients are stable for
all larger auxiliary cutoffs. -/
theorem uniform_canonical_derivative {b : ℝ} (hb : b<1/2)
    (N : ℕ) (hN : 1≤N) :
    ∃ H : ℕ, 4≤H ∧ ∃ C : ℝ, 0≤C ∧ ∀ M : ℕ, H≤M →
      ∀ x ∈ Icc (-b) b,
        |deriv (φM M) x-∑ j ∈ range (N+1),canonicalF j x*((M:ℝ)⁻¹)^j|≤
          C/(M:ℝ)^(N+1) := by
  obtain ⟨H,hH,C,hC,happrox⟩ := uniform_literal_log_derivative hb N hN
  obtain ⟨σ,hσ,hs⟩ := compact_tilt_bound hb
  obtain ⟨A,hA,htail⟩ := uniform_polynomial_tail (fun s => derivativeJet s N)
    (derivative_jet_continuous N) (1+N+N*N) (N+1) (by omega)
    (fun s => derivative_jet_degree s N) σ
  refine ⟨H,hH,C+A,by positivity,?_⟩
  intro M hM x hx
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  let h : ℝ := (M:ℝ)⁻¹
  have hh : 0≤h := inv_nonneg.mpr hm.le
  have hh1 : h≤1 := inv_le_one_of_one_le₀ hm1
  have hx' : x∈Ioo (-(1/2):ℝ) (1/2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let s := UL.Ip x
  let P := (derivativeJet s N).eval (h:ℂ)
  let T : ℂ := ∑ j ∈ range (N+1),(derivativeJet s N).coeff j*(h:ℂ)^j
  have hc : ‖((deriv (φM M) x:ℝ):ℂ)-P‖≤C/(M:ℝ)^(N+1) := by
    dsimp [P,h,s]
    simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using happrox M hM x hx
  have ht : ‖P-T‖≤A*h^(N+1) := htail s h (hs x hx) hh hh1
  have hpow : h^(N+1)=1/(M:ℝ)^(N+1) := by dsimp [h]; rw [inv_pow,one_div]
  rw [hpow] at ht
  have hnorm := (norm_sub_le_norm_sub_add_norm_sub ((deriv (φM M) x:ℝ):ℂ) P T).trans
    (add_le_add hc ht)
  have hre : T.re=∑ j ∈ range (N+1),canonicalF j x*h^j := by
    unfold T
    change Complex.reAddGroupHom (∑ j ∈ range (N+1),_) =_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change ((derivativeJet s N).coeff j*(h:ℂ)^j).re=_
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [canonical_f_stable s N j (by have := mem_range.mp hj; omega)]
    dsimp [s]
    rw [UL.Lp_Ip hx']
  have hbnd := Complex.abs_re_le_norm (((deriv (φM M) x:ℝ):ℂ)-T)
  rw [Complex.sub_re,Complex.ofReal_re,hre] at hbnd
  exact hbnd.trans (hnorm.trans (le_of_eq (by ring)))

end EulerianBridge.Saddle.ActualCanonicalTruncation20261204
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.coeff_continuous_C
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.coeff_continuous_add
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.coeff_continuous_sub
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.coeff_continuous_mul
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.coeff_continuous_pow
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.coeff_continuous_sum
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.derivative_jet_continuous
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.derivative_jet_degree
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.uniform_polynomial_tail
#print axioms EulerianBridge.Saddle.ActualCanonicalTruncation20261204.uniform_canonical_derivative
