import UniformLanczos.Theorem516Contract20261205
import UniformLanczos.Theorem516Conditional20261207
import UniformLanczos.Theorem516ActualPairProducts20261206
import EulerianGrothendieck.KreinBilateralJacobi20261127

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Set Finset Complex
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem516Conditional20261207
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualStabilityInputs20261205
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open M12BilateralJacobi
namespace UniformLanczos.KreinMetric521Contract

def bonds (M : ℕ) (hM : 4 ≤ M) : Bonds :=
  ⟨actualBond M, actual_bond_global M hM⟩

def metric (M : ℕ) (hM : 4 ≤ M) (j : ℕ) (t : ℝ) : ℂ :=
  entry (NormedSpace.exp ℂ (((-(2*t):ℝ):ℂ) • J (bonds M hM))) j j

theorem metric_zero (M : ℕ) (hM : 4 ≤ M) (j : ℕ) :
    metric M hM j 0 = 1 := by
  unfold metric
  have hz : (((-(2*(0:ℝ)):ℝ):ℂ) • J (bonds M hM)) = (0:Op) := by simp
  rw [hz, NormedSpace.exp_zero]
  simp [entry, lp.single_apply]

/-- I_0(4tb) in its factorial-series normalization. -/
def besselLeading (b t : ℝ) : ℝ :=
  ∑' l : ℕ, (2*t*b)^(2*l)/((l.factorial:ℝ)^2)

def contourCoefficient (b : Profiles) (γ : ℝ → ℝ → ℂ)
    (a t : ℝ) (q : ℕ) : ℂ :=
  (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
    (∫ v in (0:ℝ)..1,
      Complex.exp (((2*t:ℝ):ℂ)*γ a v)*resolventJet b a (γ a v) q 0 0 *
        deriv (γ a) v)

def walkTerm (b : Profiles) (a t : ℝ) (q l : ℕ) : ℝ :=
  (2*t)^(2*l)/((2*l).factorial:ℝ) *
    ∑ w : Walk (2*l) 0,
      (∏ k : Fin (2*l), ∑ r ∈ range (q+1),
        Polynomial.monomial r (bondJet b a r (walkBondIndex 0 w k))).coeff q

/-- Exact conditional target of Theorem 5.21 in the 7 December manuscript.
ProfileConditions and FiniteRate are the recurrence inputs, not metric
conclusions. The actual coefficient identities, summability and uniform
metric remainder are still conclusions to be proved. -/
def FinalStatement : Prop :=
  ∀ N : ℕ, 0 < N →
    ∀ (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
      ProfileConditions b f γ N → FiniteRate b N →
      (∀ a > 0, ∀ t : ℝ, ∀ q < N,
        Summable (walkTerm b a t q) ∧
        contourCoefficient b γ a t q = ((∑' l, walkTerm b a t q l):ℝ)) ∧
      (∀ a > 0, ∀ t : ℝ,
        contourCoefficient b γ a t 0 = (besselLeading (b 0 a) t:ℂ)) ∧
      (∀ S : Set ℝ, IsCompact S → S ⊆ Ioi 0 → ∀ T > 0,
        ∃ C : ℝ, 0<C ∧ ∃ M0 : ℕ, 4≤M0 ∧
          ∀ M j : ℕ, ∀ hM : 4≤M, M0≤M →
          (j:ℝ)/(M:ℝ)∈S → ∀ t : ℝ, |t|≤T →
          ‖metric M hM j t -
            (besselLeading (b 0 ((j:ℝ)/(M:ℝ))) t:ℂ) -
            ∑ q ∈ range N, (if q=0 then 0 else
              contourCoefficient b γ ((j:ℝ)/(M:ℝ)) t q/(M:ℂ)^q)‖ ≤ C/(M:ℝ)^N)


/-- The authorized conditional recurrence theorem supplies the recurrence
premises of the metric transfer, with no new existence assumption. -/
theorem conditional_recurrence_inputs (N : ℕ) (hN : 0 < N)
    (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (h : ∀ n : ℕ, N = n+1 → AnalyticInputs f γ n) :
    ProfileConditions (actualProfile f γ) f γ N ∧
      FiniteRate (actualProfile f γ) N := by
  obtain ⟨hp, hr, _⟩ := theorem_5_16_conditional N hN f γ h
  exact ⟨hp,hr⟩

/-- Actual centered first insertion, on the polynomial of the actual
closed Jacobi walk. This is the finite coefficient underlying C1. -/
theorem metric_closed_first_average {n : ℕ} [Nonempty (Walk n 0)]
    (hn : 0<n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    average (fun w : Walk n 0 => (actualJetWalkProduct b a 0 w).coeff 1) =
      (b 0 a)^n*((n:ℝ)*((b 1 a + deriv (b 0) a/2)/(b 0 a))) := by
  simp_rw [actual_closed_jet_product]
  exact literal_walk_first_average hn hb _ _ _ _ _

/-- Actual centered second insertion, retaining the half-step shift,
the single second-order insertion and the unordered distinct pairs. -/
theorem metric_closed_second_average {n : ℕ} [Nonempty (Walk n 0)]
    (hn : 1<n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    let b0 := b 0 a
    let p := deriv (b 0) a
    let q := iteratedDeriv 2 (b 0) a
    let c1 := b 1 a + p/2
    let c2 := b 2 a + deriv (b 1) a/2 + q/8
    average (fun w : Walk n 0 => (actualJetWalkProduct b a 0 w).coeff 2) =
      b0^n*((n:ℝ)*(c2/b0)+(q/b0)/2*((n:ℝ)*(2*n-1)/12)+
      ((n:ℝ)*((n:ℝ)-1)/2*(c1/b0)^2+
        (p/b0)^2*((n:ℝ)*((n:ℝ)^2-(n:ℝ)+1)/24))) := by
  dsimp
  simp_rw [actual_closed_jet_product]
  exact literal_closed_second_average hn hb _ _ _ _ _

/-- The zeroth coefficient of the actual polynomial product is exactly
the constant-bond closed-walk weight. -/
theorem metric_walk_zero_coefficient {n : ℕ} (b : Profiles) (a : ℝ)
    (w : Walk n 0) :
    (actualJetWalkProduct b a 0 w).coeff 0 = (b 0 a)^n := by
  classical
  unfold actualJetWalkProduct
  let P : Fin n → Polynomial ℝ := fun k =>
    Polynomial.monomial 0 (bondJet b a 0 (walkBondIndex 0 w k)) +
    Polynomial.monomial 1 (bondJet b a 1 (walkBondIndex 0 w k)) +
    Polynomial.monomial 2 (bondJet b a 2 (walkBondIndex 0 w k))
  change (∏ k : Fin n, P k).coeff 0 = (b 0 a)^n
  have h (A : Finset (Fin n)) :
      (∏ k ∈ A, P k).coeff 0 = ∏ k ∈ A, (P k).coeff 0 := by
    induction A using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert k A hk ih =>
      rw [Finset.prod_insert hk, Polynomial.mul_coeff_zero, ih,
        Finset.prod_insert hk]
  rw [h Finset.univ]
  simp [P, bond_zero, Polynomial.coeff_monomial]

/-- The conditional metric theorem, once established, applies to the
actual recursively defined profiles from 5.16. This specialization
does not prove the conditional metric transfer itself. -/
theorem metric_conditional_specialization (hmetric : FinalStatement)
    (N : ℕ) (hN : 0<N) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (h : ∀ n : ℕ, N=n+1 → AnalyticInputs f γ n) :
    (∀ a > 0, ∀ t : ℝ, ∀ q < N,
      Summable (walkTerm (actualProfile f γ) a t q) ∧
      contourCoefficient (actualProfile f γ) γ a t q =
        ((∑' l, walkTerm (actualProfile f γ) a t q l):ℝ)) ∧
    (∀ a > 0, ∀ t : ℝ,
      contourCoefficient (actualProfile f γ) γ a t 0 =
        (besselLeading (actualProfile f γ 0 a) t:ℂ)) := by
  have hr := conditional_recurrence_inputs N hN f γ h
  have hm := hmetric N hN (actualProfile f γ) f γ hr.1 hr.2
  exact ⟨hm.1, hm.2.1⟩

/-- Zeroth coefficient of the literal all-order truncated product,
rather than the special quadratic truncation. -/
theorem metric_literal_zero_coefficient {n : ℕ} (b : Profiles) (a : ℝ)
    (q : ℕ) (w : Walk n 0) :
    (∏ k : Fin n, ∑ r ∈ range (q+1),
      Polynomial.monomial r (bondJet b a r (walkBondIndex 0 w k))).coeff 0 =
      (b 0 a)^n := by
  classical
  let P : Fin n → Polynomial ℝ := fun k =>
    ∑ r ∈ range (q+1),
      Polynomial.monomial r (bondJet b a r (walkBondIndex 0 w k))
  change (∏ k : Fin n, P k).coeff 0 = _
  have hp (k : Fin n) : (P k).coeff 0 = b 0 a := by
    dsimp [P]
    rw [Polynomial.finset_sum_coeff]
    simp [Polynomial.coeff_monomial,bond_zero]
  have h (s : Finset (Fin n)) :
      (∏ k ∈ s, P k).coeff 0 = ∏ k ∈ s, (P k).coeff 0 := by
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk,Polynomial.mul_coeff_zero,ih,Finset.prod_insert hk]
  rw [h Finset.univ]
  simp [hp]

/-- The endpoint of a Boolean walk is twice the number of upward steps
minus its length. -/
theorem metric_walk_endpoint_count {n : ℕ} (w : Fin n → Bool) :
    (∑ i, step (w i)) =
      2*((Finset.univ.filter (fun i => w i = true)).card:ℝ)-(n:ℝ) := by
  classical
  have h (i : Fin n) :
      step (w i) = 2*(if w i = true then (1:ℝ) else 0)-1 := by
    cases w i <;> norm_num [step]
  simp_rw [h,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [← Finset.sum_filter]
  simp

/-- Closed walks of length 2*l correspond bijectively to the
l-element subsets of their time indices. -/
def metric_balanced_walk_equiv (l : ℕ) :
    Walk (2*l) 0 ≃
      ↥(Finset.univ.powersetCard l : Finset (Finset (Fin (2*l)))) := by
  classical
  refine
    { toFun := fun w => ⟨Finset.univ.filter (fun i => w.val i = true), ?_⟩
      invFun := fun s => ⟨fun i => decide (i ∈ s.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _,?_⟩
    have h := metric_walk_endpoint_count w.val
    rw [w.property] at h
    exact_mod_cast (show ((Finset.univ.filter
      (fun i => w.val i = true)).card:ℝ) = (l:ℝ) by push_cast at h; linarith)
  · have hc := (Finset.mem_powersetCard.mp s.property).2
    rw [metric_walk_endpoint_count]
    have hf : Finset.univ.filter (fun i => decide (i ∈ s.val) = true) =
        s.val := by ext i; simp
    rw [hf,hc]
    push_cast
    ring
  · intro w
    apply Subtype.ext
    funext i
    change decide (i ∈ Finset.univ.filter (fun j => w.val j = true)) = w.val i
    cases h : w.val i <;> simp [h]
  · intro s
    apply Subtype.ext
    ext i
    simp

theorem metric_closed_walk_count (l : ℕ) :
    Fintype.card (Walk (2*l) 0) = (2*l).choose l := by
  classical
  rw [Fintype.card_congr (metric_balanced_walk_equiv l),Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

/-- Exact cancellation of the central binomial factor against the
exponential factorial. -/
theorem metric_central_factorial (l : ℕ) :
    (((2*l).choose l:ℕ):ℝ)/((2*l).factorial:ℝ) =
      1/((l.factorial:ℝ)^2) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=2*l) (k:=l) (by omega)
  have hs : 2*l-l=l := by omega
  rw [hs] at h
  have hc : (((2*l).choose l:ℕ):ℝ)*(l.factorial:ℝ)*(l.factorial:ℝ) =
      ((2*l).factorial:ℝ) := by exact_mod_cast h
  have h1 : (l.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((2*l).factorial:ℝ) ≠ 0 := by positivity
  field_simp [h1,h2]
  nlinarith only [hc]

/-- Leading closed-walk coefficient equals the literal Bessel
factorial-series summand for every length, including length zero. -/
theorem metric_walk_bessel_term (b : Profiles) (a t : ℝ) (l : ℕ) :
    walkTerm b a t 0 l =
      (2*t*b 0 a)^(2*l)/((l.factorial:ℝ)^2) := by
  classical
  unfold walkTerm
  simp_rw [metric_literal_zero_coefficient]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,metric_closed_walk_count]
  rw [mul_pow]
  have h := metric_central_factorial l
  calc
    _ = ((2*t)^(2*l)*(b 0 a)^(2*l)) *
        ((((2*l).choose l:ℕ):ℝ)/((2*l).factorial:ℝ)) := by ring
    _ = _ := by rw [h]; ring

theorem metric_walk_bessel_series (b : Profiles) (a t : ℝ) :
    (∑' l, walkTerm b a t 0 l) = besselLeading (b 0 a) t := by
  unfold besselLeading
  exact tsum_congr (metric_walk_bessel_term b a t)

/-- An exponential majorant for the literal leading closed-walk
summand. The extra factorial is retained in the Bessel series. -/
theorem metric_walk_bessel_majorant (b : Profiles) (a t : ℝ) (l : ℕ) :
    0 ≤ walkTerm b a t 0 l ∧
    walkTerm b a t 0 l ≤ ((2*t*b 0 a)^2)^l/(l.factorial:ℝ) := by
  rw [metric_walk_bessel_term, pow_mul]
  have hf : (1:ℝ) ≤ (l.factorial:ℝ) := by
    exact_mod_cast (show 1 ≤ l.factorial from Nat.factorial_pos l)
  have hp : 0 < (l.factorial:ℝ) := by positivity
  have hn : 0 ≤ ((2*t*b 0 a)^2)^l := by positivity
  refine ⟨div_nonneg hn (by positivity), ?_⟩
  apply div_le_div_of_nonneg_left hn hp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hf) hp.le]

/-- Absolute summability of the literal leading coefficient, including
the zero-time and zero-bond cases, via the existing exponential series. -/
theorem metric_walk_bessel_summable (b : Profiles) (a t : ℝ) :
    Summable (walkTerm b a t 0) := by
  exact Summable.of_nonneg_of_le
    (fun l => (metric_walk_bessel_majorant b a t l).1)
    (fun l => (metric_walk_bessel_majorant b a t l).2)
    (Real.summable_pow_div_factorial ((2*t*b 0 a)^2))

theorem metric_walk_bessel_hasSum (b : Profiles) (a t : ℝ) :
    HasSum (walkTerm b a t 0) (besselLeading (b 0 a) t) := by
  rw [← metric_walk_bessel_series b a t]
  exact (metric_walk_bessel_summable b a t).hasSum

/-- The leading contour identity follows from the all-order transfer
clause once that independent analytic obligation is established. -/
theorem metric_leading_from_transfer (b : Profiles) (γ : ℝ → ℝ → ℂ)
    (a t : ℝ)
    (h : contourCoefficient b γ a t 0 = ((∑' l, walkTerm b a t 0 l):ℝ)) :
    contourCoefficient b γ a t 0 = (besselLeading (b 0 a) t:ℂ) := by
  rw [h,metric_walk_bessel_series]

end UniformLanczos.KreinMetric521Contract
#print axioms UniformLanczos.KreinMetric521Contract.metric_zero

#print axioms UniformLanczos.KreinMetric521Contract.conditional_recurrence_inputs
#print axioms UniformLanczos.KreinMetric521Contract.metric_closed_first_average
#print axioms UniformLanczos.KreinMetric521Contract.metric_closed_second_average
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_zero_coefficient
#print axioms UniformLanczos.KreinMetric521Contract.metric_conditional_specialization

#print axioms UniformLanczos.KreinMetric521Contract.metric_literal_zero_coefficient
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_endpoint_count
#print axioms UniformLanczos.KreinMetric521Contract.metric_closed_walk_count
#print axioms UniformLanczos.KreinMetric521Contract.metric_central_factorial
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_bessel_term
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_bessel_series

#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_bessel_majorant
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_bessel_summable
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_bessel_hasSum
#print axioms UniformLanczos.KreinMetric521Contract.metric_leading_from_transfer
