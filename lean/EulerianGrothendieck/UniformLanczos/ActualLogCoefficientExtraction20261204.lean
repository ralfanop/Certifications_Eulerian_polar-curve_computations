import UniformLanczos.ActualLogDerivativeExpansion20261204
import UniformLanczos.ActualProfilePolynomial20261202
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Polynomial Finset Set Filter MeasureTheory
open scoped Topology
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open EulerianBridge.Saddle.ActualNormalizedLogDensity20261204
open EulerianBridge.Saddle.ActualLogSeriesTruncation20261204
open EulerianBridge.Saddle.ActualLogDerivativeExpansion20261204
open UniformLanczos.ActualProfilePolynomial20261202
namespace EulerianBridge.Saddle.ActualLogCoefficientExtraction20261204

/-- Uniqueness along the literal reciprocal-integer scale. No
convergence of an infinite power series is used. -/
theorem asymptotic_polynomial_uniqueness (p : ℝ[X]) (N H : ℕ) (C : ℝ)
    (hC : 0≤C) (hp : ∀ M : ℕ,H≤M → 1≤M →
      |p.eval ((M:ℝ)⁻¹)|≤C/(M:ℝ)^N) :
    ∀ j<N,p.coeff j=0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hd : X^j ∣ p := Polynomial.X_pow_dvd_iff.mpr
      (fun k hk => ih k hk (hk.trans hj))
    obtain ⟨r,hr⟩ := hd
    have hcoeff : p.coeff j=r.coeff 0 := by
      rw [hr]
      simpa only [zero_add] using (Polynomial.coeff_X_pow_mul r j 0)
    have hbound : ∀ M : ℕ,H≤M → 1≤M →
        |r.eval ((M:ℝ)⁻¹)|≤C*(M:ℝ)⁻¹ := by
      intro M hM hM1
      have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
      have hm1 : 1≤(M:ℝ) := by exact_mod_cast hM1
      let t : ℝ := (M:ℝ)⁻¹
      have ht : 0<t := inv_pos.mpr hm
      have ht1 : t≤1 := inv_le_one_of_one_le₀ hm1
      have he : |p.eval t|=t^j*|r.eval t| := by
        rw [hr,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,abs_mul,abs_of_pos (pow_pos ht _)]
      have hh := hp M hM hM1
      change |p.eval t|≤_ at hh
      rw [he] at hh
      have htN : t^N=1/(M:ℝ)^N := by dsimp [t]; rw [inv_pow,one_div]
      have hs : t^N=t^j*t^(N-j) := by rw [← pow_add,Nat.add_sub_of_le hj.le]
      have hCeq : C / (M:ℝ)^N = C*(t^j*t^(N-j)) := by
        calc
          _ = C*(1/(M:ℝ)^N) := by ring
          _ = _ := by rw [← htN,hs]
      rw [hCeq] at hh
      have hh' : |r.eval t|≤C*t^(N-j) := by
        apply (mul_le_mul_left (pow_pos ht j)).mp
        calc
          _ ≤ C*(t^j*t^(N-j)) := hh
          _ = _ := by ring
      calc
        _ ≤ C*t^(N-j) := hh'
        _ ≤ C*t^1 := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht.le ht1 (by omega)) hC
        _ = _ := by rw [pow_one]
    have ht : Tendsto (fun M : ℕ => (M:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hcont : Tendsto (fun M : ℕ => r.eval ((M:ℝ)⁻¹)) atTop (𝓝 (r.eval 0)) :=
      r.continuous.continuousAt.tendsto.comp ht
    have htC : Tendsto (fun M : ℕ => C*(M:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul C
    have hzero : Tendsto (fun M : ℕ => r.eval ((M:ℝ)⁻¹)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at htC ⊢
      intro ε hε
      obtain ⟨K,hK⟩ := htC ε hε
      refine ⟨max H (max 1 K),?_⟩
      intro M hM
      have hM1 : 1≤M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
      have hh := hK M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hC (inv_nonneg.mpr (by positivity)))] at hh
      rw [Real.dist_eq,sub_zero]
      exact (hbound M ((le_max_left _ _).trans hM) hM1).trans_lt hh
    have heq := tendsto_nhds_unique hcont hzero
    rw [hcoeff,Polynomial.coeff_zero_eq_eval_zero,heq]

/-- Integrated coefficient equality, obtained by comparing independent
uniform expansions of actual log-density values and actual derivatives.
The proof never differentiates an O-term. -/
theorem integrated_log_coefficient_identity (N j : ℕ) (hN : 1≤N) (hj : j<N)
    {a b : ℝ} (ha : a∈Ioo (-(1/2):ℝ) (1/2)) (hb : b∈Ioo (-(1/2):ℝ) (1/2)) :
    ell N j b-ell N j a=∫ x in a..b,logDerivativeCoeff j x := by
  let r := (max |a| |b|+1/2)/2
  have haabs : |a|<1/2 := abs_lt.mpr ha
  have hbabs : |b|<1/2 := abs_lt.mpr hb
  have hr : r<1/2 := by dsimp [r]; linarith [max_lt haabs hbabs]
  have har : a∈Icc (-r) r := abs_le.mp (by
    dsimp [r]; linarith [le_max_left |a| |b|,max_lt haabs hbabs])
  have hbr : b∈Icc (-r) r := abs_le.mp (by
    dsimp [r]; linarith [le_max_right |a| |b|,max_lt haabs hbabs])
  have hsubset : uIcc a b ⊆ Icc (-r) r := by
    intro x hx
    change min a b ≤ x ∧ x ≤ max a b at hx
    exact ⟨(le_min har.1 hbr.1).trans hx.1,hx.2.trans (max_le har.2 hbr.2)⟩
  have hopen : uIcc a b ⊆ Ioo (-(1/2):ℝ) (1/2) := by
    intro x hx
    have hh := hsubset hx
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  obtain ⟨H,hH,C,hC,hval⟩ := uniform_log_series hr N hN
  obtain ⟨K,hK,D,hD,hder⟩ := uniform_log_derivative_series hr N hN
  let c : ℕ → ℝ := fun k => ell N k b-ell N k a-
    ∫ x in a..b,logDerivativeCoeff k x
  let p := profilePolynomial (fun k (_ : ℝ) => c k) 0 N
  have hpoly : ∀ M : ℕ,max H K≤M → 1≤M →
      |p.eval ((M:ℝ)⁻¹)|≤(2*C+D*|b-a|)/(M:ℝ)^N := by
    intro M hM hM1
    have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
    let h : ℝ := (M:ℝ)⁻¹
    have hMH : H≤M := (le_max_left _ _).trans hM
    have hMK : K≤M := (le_max_right _ _).trans hM
    have hM4 : 4≤M := hH.trans hMH
    have hia := hval M hMH a har
    have hib := hval M hMH b hbr
    let F : ℝ → ℝ := fun x => ∑ k ∈ range N,logDerivativeCoeff k x*h^k
    have hFcont : ContinuousOn F (uIcc a b) := by
      unfold F
      exact continuousOn_finset_sum _ (fun k hk =>
        ((log_derivative_coeff_continuous k).mono hopen).mul continuousOn_const)
    have hFi : IntervalIntegrable F volume a b := hFcont.intervalIntegrable
    have hDi : IntervalIntegrable (deriv (actualLog M)) volume a b :=
      ((actual_log_derivative_continuous hM4).mono hopen).intervalIntegrable
    have hFTC : (∫ x in a..b,deriv (actualLog M) x)=actualLog M b-actualLog M a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => (actualLog_hasDerivAt hM4 (hopen hx)).differentiableAt.hasDerivAt) hDi
    have hsum : (∫ x in a..b,F x)=
        ∑ k ∈ range N,(∫ x in a..b,logDerivativeCoeff k x)*h^k := by
      unfold F
      rw [intervalIntegral.integral_finset_sum (fun k hk =>
        (((log_derivative_coeff_continuous k).mono hopen).mul continuousOn_const).intervalIntegrable)]
      simp_rw [intervalIntegral.integral_mul_const]
    have herror : |(actualLog M b-actualLog M a)-
        ∑ k ∈ range N,(∫ x in a..b,logDerivativeCoeff k x)*h^k|≤
        (D/(M:ℝ)^N)*|b-a| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f:=fun x => deriv (actualLog M) x-F x)
        (C:=D/(M:ℝ)^N) (a:=a) (b:=b) (fun x hx => by
          rw [Real.norm_eq_abs]
          exact hder M hMK x (hsubset (uIoc_subset_uIcc hx)))
      rw [intervalIntegral.integral_sub hDi hFi,hFTC,hsum,Real.norm_eq_abs] at h
      exact h
    let A := ∑ k ∈ range N,ell N k a*h^k
    let B := ∑ k ∈ range N,ell N k b*h^k
    let E := ∑ k ∈ range N,(∫ x in a..b,logDerivativeCoeff k x)*h^k
    have he : p.eval h=B-A-E := by
      unfold p
      rw [profile_eval]
      dsimp [c,A,B,E]
      simp_rw [sub_mul,Finset.sum_sub_distrib]
    change |p.eval h|≤_
    rw [he,show B-A-E=(B-actualLog M b)+(actualLog M a-A)+
      (actualLog M b-actualLog M a-E) by ring]
    calc
      _ ≤ |(B-actualLog M b)+(actualLog M a-A)|+
        |actualLog M b-actualLog M a-E| := abs_add_le _ _
      _ ≤ (|B-actualLog M b|+|actualLog M a-A|)+
        |actualLog M b-actualLog M a-E| := add_le_add_right (abs_add_le _ _) _
      _ ≤ (C/(M:ℝ)^N+C/(M:ℝ)^N)+(D/(M:ℝ)^N)*|b-a| :=
        add_le_add (add_le_add (by rw [abs_sub_comm]; exact hib) hia) herror
      _ = _ := by ring
  have hz := asymptotic_polynomial_uniqueness p N (max H K) (2*C+D*|b-a|)
    (by positivity) hpoly j hj
  dsimp [p] at hz
  rw [profile_coeff,if_pos hj] at hz
  exact sub_eq_zero.mp hz

/-- Every finite log coefficient has its actual analytic derivative.
The positive-order derivative is minus the corresponding canonical
potential coefficient. -/
theorem ell_hasDerivAt (N j : ℕ) (hN : 1≤N) (hj : j<N) {x : ℝ}
    (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt (ell N j) (logDerivativeCoeff j x) x := by
  let r := (|x|+1/2)/2
  have hxabs : |x|<1/2 := abs_lt.mpr hx
  have hr : r<1/2 := by dsimp [r]; linarith
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hx' : x∈Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  have hc : ContinuousOn (logDerivativeCoeff j) (Icc (-r) r) :=
    (log_derivative_coeff_continuous j).mono (fun y hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have hrr : -r≤r := by linarith
  let f : ℝ → ℝ := fun y => logDerivativeCoeff j (projIcc (-r) r hrr y)
  have hf : Continuous f := hc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun y => (projIcc (-r) r hrr y).2)
  have hfe (y : ℝ) (hy : y∈Icc (-r) r) : f y=logDerivativeCoeff j y := by
    simp [f,projIcc_of_mem hrr hy]
  have hder := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable x x) hf.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt
  have hder' := hder.const_add (ell N j x)
  have he : (fun y => ell N j x+∫ t in x..y,f t)=ᶠ[𝓝 x] ell N j := by
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
    have hy' : y∈Ioo (-(1/2):ℝ) (1/2) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hI := integrated_log_coefficient_identity N j hN hj hx hy'
    have hsub : uIcc x y ⊆ Icc (-r) r := by
      intro z hz
      change min x y ≤ z ∧ z ≤ max x y at hz
      exact ⟨(le_min hx'.1.le hy.1.le).trans hz.1,hz.2.trans (max_le hx'.2.le hy.2.le)⟩
    have hcon : (∫ t in x..y,f t)=∫ t in x..y,logDerivativeCoeff j t :=
      intervalIntegral.integral_congr (fun t ht => hfe t (hsub ht))
    rw [hcon,← hI]
    ring
  rw [hfe x ⟨hx'.1.le,hx'.2.le⟩] at hder'
  exact hder'.congr_of_eventuallyEq he.symm

/-- Exact identification of all manuscript higher coefficients.
The logarithm is truncated at order q, which contains ell_(q-1);
log_power_vanish and the literal d_k identity justify formal
coefficient extraction at this order. -/
theorem canonical_f_manuscript (q : ℕ) (hq : 2≤q) {x : ℝ}
    (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    canonicalF q x= -deriv (ell q (q-1)) x := by
  have h := (ell_hasDerivAt q (q-1) (by omega) (by omega) hx).deriv
  rw [h]
  unfold logDerivativeCoeff
  rw [if_neg (by omega : q-1≠0),show q-1+1=q by omega,neg_neg]

end EulerianBridge.Saddle.ActualLogCoefficientExtraction20261204
#print axioms EulerianBridge.Saddle.ActualLogCoefficientExtraction20261204.asymptotic_polynomial_uniqueness
#print axioms EulerianBridge.Saddle.ActualLogCoefficientExtraction20261204.integrated_log_coefficient_identity
#print axioms EulerianBridge.Saddle.ActualLogCoefficientExtraction20261204.ell_hasDerivAt
#print axioms EulerianBridge.Saddle.ActualLogCoefficientExtraction20261204.canonical_f_manuscript
