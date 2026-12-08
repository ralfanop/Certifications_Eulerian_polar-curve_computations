import UniformLanczos.Theorem516AnalyticProfiles20261205
import UniformLanczos.ActualCanonicalTruncation20261204

noncomputable section
open Complex Polynomial Finset Set Filter
open scoped Topology Nat ContDiff
open EulerianBridge.Saddle
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
open EulerianBridge.Saddle.ActualUniformLogDerivative20261203
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.Theorem516AnalyticProfiles20261205
namespace UniformLanczos.Theorem515HolomorphicCoefficients20261206

/-- The identical finite Gaussian algebra at a complex tilt. The
Gaussian moments are rational functions of the second cumulant. -/
def rawC (s : ℂ) (N : ℕ) : ℂ[X] :=
  ∑ j ∈ range (N+1), C (if j=0 then 0 else
    ((j+2).factorial:ℂ)⁻¹*κc (j+2) s)*X^j

def momentR (v : ℝ) (n : ℕ) : ℝ :=
  if Even n then (-1:ℝ)^(n/2)*((n-1:ℕ)‼:ℝ)/v^(n/2) else 0

def momentC (v : ℂ) (n : ℕ) : ℂ :=
  if Even n then (-1:ℂ)^(n/2)*((n-1:ℕ)‼:ℂ)/v^(n/2) else 0

def normalC (s : ℂ) (N L r j : ℕ) : ℂ :=
  ∑ m ∈ range L,(m.factorial:ℂ)⁻¹*((rawC s N)^m).coeff j*
    momentC (κc 2 s) (r+j+2*m)

def denC (s : ℂ) (N : ℕ) : ℂ[X] :=
  ∑ q ∈ range (N+1), C (normalC s (2*N+1) (2*N+2) 0 (2*q))*X^q

def numC (s : ℂ) (N : ℕ) : ℂ[X] :=
  ∑ q ∈ range (N+1), C (normalC s (2*N+1) (2*N+2) 1 (2*q+1))*X^q

def jetC (s : ℂ) (N : ℕ) : ℂ[X] :=
  C s + X*quotientJet (numC s N) (denC s N) N

theorem complex_jet_literal (s : ℝ) (N : ℕ) :
    jetC (s:ℂ) N = derivativeJet s N := by
  have hr (K : ℕ) : rawC (s:ℂ) K = rawPhase s K := by
    rfl
  have hm (n : ℕ) : momentC (κc 2 (s:ℂ)) n = μ (κ 2 s) n := by
    rw [κc_ofReal]
    unfold momentC μ
    by_cases h : Even n
    · simp only [if_pos h]
      push_cast <;> rfl
    · simp [h]
  have hnorm (K L r j : ℕ) : normalC (s:ℂ) K L r j = normalizedCoeff s K L r j := by
    unfold normalC normalizedCoeff
    simp only [hr,hm]
  simp only [jetC,derivativeJet,denC,numC,denominatorJet,numeratorJet,hnorm]

/-- The local analytic coefficient property is used only for the
finite polynomial family of the saddlepoint construction. -/
private def AC (p : ℂ → ℂ[X]) (z : ℂ) : Prop :=
  ∀ j : ℕ, AnalyticAt ℂ (fun s => (p s).coeff j) z

private theorem ac_const (p : ℂ[X]) (z : ℂ) : AC (fun _ => p) z :=
  fun _ => analyticAt_const

private theorem ac_C (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) :
    AC (fun s => C (f s)) z := by
  intro j
  by_cases h : j=0
  · simpa only [Polynomial.coeff_C,if_pos h] using hf
  · simp only [Polynomial.coeff_C,if_neg h]
    exact analyticAt_const

private theorem ac_add {p q : ℂ → ℂ[X]} {z : ℂ} (hp : AC p z) (hq : AC q z) :
    AC (fun s => p s+q s) z := by
  intro j
  simpa only [Polynomial.coeff_add] using (hp j).add (hq j)

private theorem ac_sub {p q : ℂ → ℂ[X]} {z : ℂ} (hp : AC p z) (hq : AC q z) :
    AC (fun s => p s-q s) z := by
  intro j
  simpa only [Polynomial.coeff_sub] using (hp j).sub (hq j)

private theorem ac_mul {p q : ℂ → ℂ[X]} {z : ℂ} (hp : AC p z) (hq : AC q z) :
    AC (fun s => p s*q s) z := by
  intro j
  simp_rw [Polynomial.coeff_mul]
  exact (Finset.antidiagonal j).analyticAt_fun_sum (fun a _ => (hp a.1).mul (hq a.2))

private theorem ac_pow {p : ℂ → ℂ[X]} {z : ℂ} (hp : AC p z) (n : ℕ) :
    AC (fun s => p s^n) z := by
  induction n with
  | zero => simpa only [pow_zero] using ac_const (1:ℂ[X]) z
  | succ n ih => simpa only [pow_succ] using ac_mul ih hp

private theorem ac_sum {ι : Type*} (S : Finset ι) (p : ι → ℂ → ℂ[X]) (z : ℂ)
    (hp : ∀ i∈S,AC (p i) z) : AC (fun s => ∑ i ∈ S,p i s) z := by
  intro j
  simp_rw [Polynomial.finset_sum_coeff]
  exact S.analyticAt_fun_sum (fun i hi => hp i hi j)

theorem complex_jet_analytic (z : ℂ) (hz : z ∈ Udom) (hv : κc 2 z ≠ 0)
    (N j : ℕ) : AnalyticAt ℂ (fun s => (jetC s N).coeff j) z := by
  have hr (K : ℕ) : AC (fun s => rawC s K) z := by
    unfold rawC
    apply ac_sum
    intro k hk
    apply ac_mul
    · apply ac_C
      by_cases h : k=0
      · simp only [if_pos h]; exact analyticAt_const
      · simp only [if_neg h]
        exact analyticAt_const.mul (analyticOnNhd_κc (k+2) z hz)
    · exact ac_const _ _
  have hm (n : ℕ) : AnalyticAt ℂ (fun s => momentC (κc 2 s) n) z := by
    unfold momentC
    by_cases h : Even n
    · simp only [if_pos h]
      exact analyticAt_const.div ((analyticOnNhd_κc 2 z hz).pow _) (pow_ne_zero _ hv)
    · simp only [if_neg h]
      exact analyticAt_const
  have hn (K L r j : ℕ) : AnalyticAt ℂ (fun s => normalC s K L r j) z := by
    unfold normalC
    exact (range L).analyticAt_fun_sum (fun m _ =>
      (analyticAt_const.mul (ac_pow (hr K) m j)).mul (hm _))
  have hd : AC (fun s => denC s N) z := by
    unfold denC
    apply ac_sum
    intro k hk
    exact ac_mul (ac_C _ _ (hn _ _ _ _)) (ac_const _ _)
  have hnum : AC (fun s => numC s N) z := by
    unfold numC
    apply ac_sum
    intro k hk
    exact ac_mul (ac_C _ _ (hn _ _ _ _)) (ac_const _ _)
  have hQ : AC (fun s => quotientJet (numC s N) (denC s N) N) z := by
    unfold quotientJet
    apply ac_mul hnum
    apply ac_sum
    intro k hk
    exact ac_pow (ac_sub (ac_const _ _) hd) k
  exact ac_add (ac_C _ _ analyticAt_id) (ac_mul (ac_const _ _) hQ) j

/-- The normalized Gaussian coefficient is real because every finite
coefficient is obtained from real cumulants and real Gaussian moments. -/
theorem actual_jet_coeff_real (s : ℝ) (N j : ℕ) :
    ((derivativeJet s N).coeff j).im = 0 := by
  let T : ℂ →+* ℂ := starRingEnd ℂ
  have hr (K : ℕ) : (rawPhase s K).map T = rawPhase s K := by
    unfold rawPhase
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
    by_cases h : k=0
    · simp [h,T]
    · simp [h,ac_eq,T]
  have hm (n : ℕ) : T (μ (κ 2 s) n) = μ (κ 2 s) n := by
    unfold μ
    by_cases h : Even n <;> simp [h,T]
  have hn (K L r j : ℕ) : T (normalizedCoeff s K L r j) = normalizedCoeff s K L r j := by
    unfold normalizedCoeff
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm'
    rw [map_mul,map_mul,hm]
    have he : T (((rawPhase s K)^m).coeff j) = ((rawPhase s K)^m).coeff j := by
      rw [← Polynomial.coeff_map,Polynomial.map_pow,hr]
    rw [he]
    simp [T]
  have hd : (denominatorJet s N).map T = denominatorJet s N := by
    unfold denominatorJet
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,hn]
  have hnum : (numeratorJet s N).map T = numeratorJet s N := by
    unfold numeratorJet
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,hn]
  have hq : (quotientJet (numeratorJet s N) (denominatorJet s N) N).map T =
      quotientJet (numeratorJet s N) (denominatorJet s N) N := by
    unfold quotientJet
    simp only [Polynomial.map_mul,Polynomial.map_sum,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_one,hd,hnum]
  have he : (derivativeJet s N).map T = derivativeJet s N := by
    unfold derivativeJet
    simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,hq,T]
  have h := congrArg (fun p : ℂ[X] => p.coeff j) he
  change ((derivativeJet s N).map T).coeff j = (derivativeJet s N).coeff j at h
  rw [Polynomial.coeff_map] at h
  have hi := congrArg Complex.im h
  change (star ((derivativeJet s N).coeff j)).im = _ at hi
  rw [Complex.star_def,Complex.conj_im] at hi
  linarith

/-- Literal local holomorphic extension of each canonical f_q,
not merely an extension of a projected or auxiliary coefficient. -/
theorem canonical_local_holomorphic (q : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x:ℂ) ∧
      (∀ᶠ y : ℝ in 𝓝 x, F (y:ℂ) = (canonicalF q y:ℂ)) := by
  obtain ⟨S,hS,hs,_,hreal⟩ := saddle_local_holomorphic x hx
  have hu : S (x:ℂ) ∈ Udom := by rw [hs]; exact ofReal_mem_Udom _
  have hv : κc 2 (S (x:ℂ)) ≠ 0 := by
    rw [hs,κc_ofReal]
    exact Complex.ofReal_ne_zero.mpr (κ_two_pos _).ne'
  refine ⟨fun z => (jetC (S z) (q+1)).coeff q,
    AnalyticAt.comp' (g := fun s : ℂ => (jetC s (q+1)).coeff q) (f := S)
      (complex_jet_analytic _ hu hv (q+1) q) hS,?_⟩
  filter_upwards [hreal] with y hy
  rw [hy,complex_jet_literal]
  unfold canonicalF
  apply Complex.ext
  · rfl
  · simp [actual_jet_coeff_real]

theorem canonical_real_analytic (q : ℕ) :
    AnalyticOnNhd ℝ (canonicalF q) (Set.Ioo (-(1/2):ℝ) (1/2)) := by
  intro x hx
  obtain ⟨F,hF,hreal⟩ := canonical_local_holomorphic q hx
  have hc : ContDiffAt ℂ ω F (x:ℂ) := hF.contDiffAt
  apply hc.real_of_complex.analyticAt.congr
  filter_upwards [hreal] with y hy
  rw [hy,Complex.ofReal_re]

end UniformLanczos.Theorem515HolomorphicCoefficients20261206
#print axioms UniformLanczos.Theorem515HolomorphicCoefficients20261206.complex_jet_literal
#print axioms UniformLanczos.Theorem515HolomorphicCoefficients20261206.complex_jet_analytic
#print axioms UniformLanczos.Theorem515HolomorphicCoefficients20261206.actual_jet_coeff_real
#print axioms UniformLanczos.Theorem515HolomorphicCoefficients20261206.canonical_local_holomorphic
#print axioms UniformLanczos.Theorem515HolomorphicCoefficients20261206.canonical_real_analytic
