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

/-- Uniform displacement bound for the integer bond crossed by a
closed walk of arbitrary length. -/
theorem metric_walk_bond_bound {n : ℕ} (w : Walk n 0) (k : Fin n) :
    |(walkBondIndex 0 w k : ℝ)| ≤ (n:ℝ)+1 := by
  rw [walkBondIndex_cast,centered_coordinate_prefix]
  norm_num
  let A : ℝ := ∑ i : Fin n, if i < k then increment w i else 0
  have hA : |A| ≤ (n:ℝ) := by
    calc
      |A| ≤ ∑ i : Fin n, |if i < k then increment w i else 0| := by
        dsimp [A]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold increment step
        split <;> cases w.val i <;> norm_num
      _ = _ := by simp
  have hk : |increment w k / 2 + 1/2| ≤ 1 := by
    unfold increment step
    cases w.val k <;> norm_num
  change |A + increment w k / 2 + 1/2| ≤ _
  calc
    _ = |A + (increment w k / 2 + 1/2)| := by rw [add_assoc]
    _ ≤ |A| + |increment w k / 2 + 1/2| := abs_add_le _ _
    _ ≤ _ := add_le_add hA hk

/-- Each literal Taylor bond coefficient grows at most like a fixed
power of the displacement scale, not a power proportional to the
walk length. The derivative constant is independent of the site. -/
theorem metric_bond_jet_majorant (b : Profiles) (a L : ℝ)
    (hL : 1 ≤ L) (q : ℕ) (m : ℤ) (hm : |(m:ℝ)| ≤ L) :
    |bondJet b a q m| ≤
      (∑ k ∈ range (q+1),
        |iteratedDeriv (q-k) (b k) a| / ((q-k).factorial:ℝ)) * L^q := by
  unfold bondJet
  calc
    _ ≤ ∑ k ∈ range (q+1),
        |(m:ℝ)^(q-k)/((q-k).factorial:ℝ)*iteratedDeriv (q-k) (b k) a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (q+1),
        (|iteratedDeriv (q-k) (b k) a| / ((q-k).factorial:ℝ)) * L^q := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((q-k).factorial:ℝ))]
      have hp : |(m:ℝ)|^(q-k) ≤ L^q :=
        (pow_le_pow_left₀ (abs_nonneg _) hm _).trans
          (pow_le_pow_right₀ hL (Nat.sub_le q k))
      calc
        _ = (|iteratedDeriv (q-k) (b k) a| / ((q-k).factorial:ℝ)) *
            |(m:ℝ)|^(q-k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Degree-respecting product bound. Only the extracted degree enters
the displacement exponent, even for arbitrarily long products. -/
theorem metric_product_coeff_majorant {ι : Type*} [DecidableEq ι]
    (P : ι → Polynomial ℝ) (Q : ℕ) (C L : ℝ)
    (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hP : ∀ i r, r ≤ Q → |(P i).coeff r| ≤ C*L^r)
    (S : Finset ι) (q : ℕ) (hq : q ≤ Q) :
    |(∏ i ∈ S, P i).coeff q| ≤ (C*((Q:ℝ)+1))^S.card * L^q := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
      cases q <;> simp [Polynomial.coeff_one] <;> positivity
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      let A : ℝ := C*((Q:ℝ)+1)
      let R : Polynomial ℝ := ∏ j ∈ S, P j
      have hconv : (P i * R).coeff q =
          ∑ k ∈ range (q+1), (P i).coeff k * R.coeff (q-k) := by
        rw [Polynomial.coeff_mul, Nat.antidiagonal_eq_map]
        simp
      change |(P i * R).coeff q| ≤ A^(S.card+1)*L^q
      rw [hconv]
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hL0 : 0 ≤ L := by linarith
      have hC0 : 0 ≤ C := by linarith
      have hqR : (q:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hq
      calc
        _ ≤ ∑ k ∈ range (q+1), |(P i).coeff k * R.coeff (q-k)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range (q+1), C*A^S.card*L^q := by
          apply Finset.sum_le_sum
          intro k hk
          have hkq : k ≤ q := by have := Finset.mem_range.mp hk; omega
          have h1 : k ≤ Q := hkq.trans hq
          have h2 : q-k ≤ Q := (Nat.sub_le q k).trans hq
          rw [abs_mul]
          have hr : |R.coeff (q-k)| ≤ A^S.card*L^(q-k) := ih (q-k) h2
          calc
            _ ≤ (C*L^k)*(A^S.card*L^(q-k)) :=
              mul_le_mul (hP i k h1) hr (abs_nonneg _) (by positivity)
            _ = C*A^S.card*(L^k*L^(q-k)) := by ring
            _ = _ := by rw [← pow_add,Nat.add_sub_of_le hkq]
        _ = ((q:ℝ)+1)*(C*A^S.card*L^q) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast <;> ring
        _ ≤ ((Q:ℝ)+1)*(C*A^S.card*L^q) :=
          mul_le_mul_of_nonneg_right (add_le_add_right hqR 1) (by positivity)
        _ = _ := by
          rw [pow_succ]
          dsimp [A]
          ring


/-- A site-independent majorant for every Taylor coefficient up to Q,
formed from the literal derivatives at the chosen proportional index. -/
def metricJetConstant (b : Profiles) (a : ℝ) (Q : ℕ) : ℝ :=
  1 + ∑ q ∈ range (Q+1), ∑ k ∈ range (q+1),
    |iteratedDeriv (q-k) (b k) a| / ((q-k).factorial:ℝ)

theorem metric_jet_constant_ge_one (b : Profiles) (a : ℝ) (Q : ℕ) :
    1 ≤ metricJetConstant b a Q := by
  unfold metricJetConstant
  have hn : 0 ≤ ∑ q ∈ range (Q+1), ∑ k ∈ range (q+1),
      |iteratedDeriv (q-k) (b k) a| / ((q-k).factorial:ℝ) :=
    Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun k _ => by positivity))
  linarith

theorem metric_jet_constant_bound (b : Profiles) (a L : ℝ)
    (hL : 1 ≤ L) (Q r : ℕ) (hr : r ≤ Q) (m : ℤ)
    (hm : |(m:ℝ)| ≤ L) :
    |bondJet b a r m| ≤ metricJetConstant b a Q * L^r := by
  apply (metric_bond_jet_majorant b a L hL r m hm).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := Finset.single_le_sum
    (s:=range (Q+1))
    (f:=fun q => ∑ k ∈ range (q+1),
      |iteratedDeriv (q-k) (b k) a| / ((q-k).factorial:ℝ))
    (fun q _ => Finset.sum_nonneg (fun k _ => by positivity))
    (Finset.mem_range.mpr (show r<Q+1 by omega))
  unfold metricJetConstant
  linarith

/-- The all-order coefficient of a literal truncated bond polynomial,
not an abstract substitute for the manuscript's walk weights. -/
theorem metric_literal_bond_coeff (b : Profiles) (a : ℝ)
    (Q r : ℕ) (hr : r ≤ Q) (m : ℤ) :
    (∑ k ∈ range (Q+1), Polynomial.monomial k (bondJet b a k m)).coeff r =
      bondJet b a r m := by
  classical
  rw [Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single r]
  · simp [Polynomial.coeff_monomial]
  · intro k hk hne
    simp [Polynomial.coeff_monomial,hne,Ne.symm hne]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- The polynomial majorant specialized to every actual closed walk.
The exponent of the displacement factor remains the extracted order. -/
theorem metric_literal_walk_majorant {n : ℕ} (b : Profiles) (a : ℝ)
    (q : ℕ) (w : Walk n 0) :
    |(∏ k : Fin n, ∑ r ∈ range (q+1),
      Polynomial.monomial r (bondJet b a r (walkBondIndex 0 w k))).coeff q| ≤
      (metricJetConstant b a q*((q:ℝ)+1))^n*((n:ℝ)+1)^q := by
  classical
  let P : Fin n → Polynomial ℝ := fun k =>
    ∑ r ∈ range (q+1), Polynomial.monomial r (bondJet b a r (walkBondIndex 0 w k))
  have hL : (1:ℝ) ≤ (n:ℝ)+1 := by
    have hn : (0:ℝ) ≤ n := by positivity
    linarith
  have hp : ∀ k r, r ≤ q →
      |(P k).coeff r| ≤ metricJetConstant b a q*((n:ℝ)+1)^r := by
    intro k r hr
    dsimp [P]
    rw [metric_literal_bond_coeff b a q r hr]
    exact metric_jet_constant_bound b a _ hL q r hr _
      (metric_walk_bond_bound w k)
  have h := metric_product_coeff_majorant P q (metricJetConstant b a q)
    ((n:ℝ)+1) (metric_jet_constant_ge_one b a q) hL hp Finset.univ q le_rfl
  simpa only [P,Finset.card_univ,Fintype.card_fin] using h

/-- Closed-walk series estimate at every order, before absorbing the
polynomial growth of the displacement into an exponential majorant. -/
theorem metric_walk_term_majorant (b : Profiles) (a t : ℝ)
    (q l : ℕ) :
    |walkTerm b a t q l| ≤
      (|2*t| *(metricJetConstant b a q*((q:ℝ)+1)))^(2*l) *
        (((2*l:ℕ):ℝ)+1)^q / ((l.factorial:ℝ)^2) := by
  classical
  let A := metricJetConstant b a q*((q:ℝ)+1)
  let L : ℝ := ((2*l:ℕ):ℝ)+1
  let P := fun w : Walk (2*l) 0 =>
    (∏ k : Fin (2*l), ∑ r ∈ range (q+1),
      Polynomial.monomial r (bondJet b a r (walkBondIndex 0 w k))).coeff q
  have hs : |∑ w, P w| ≤ (((2*l).choose l:ℕ):ℝ)*(A^(2*l)*L^q) := by
    calc
      _ ≤ ∑ w, |P w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : Walk (2*l) 0, A^(2*l)*L^q := by
        apply Finset.sum_le_sum
        intro w _
        exact metric_literal_walk_majorant b a q w
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,metric_closed_walk_count]
  unfold walkTerm
  change |(2*t)^(2*l)/((2*l).factorial:ℝ) * ∑ w, P w| ≤ _
  rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤((2*l).factorial:ℝ))]
  calc
    _ ≤ (|2*t| ^(2*l)/((2*l).factorial:ℝ)) *
        ((((2*l).choose l:ℕ):ℝ)*(A^(2*l)*L^q)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (|2*t| *A)^(2*l)*L^q *
        ((((2*l).choose l:ℕ):ℝ)/((2*l).factorial:ℝ)) := by
      rw [show (|2*t| * A)^(2*l) = |2*t| ^(2*l)*A^(2*l) from mul_pow _ _ _]
      dsimp only [A]
      simp only [mul_pow]
      ring
    _ = _ := by rw [metric_central_factorial] <;> dsimp [A,L] <;> ring


/-- The displacement factor can be absorbed into a fixed exponential
without changing the order of the coefficient. -/
theorem metric_displacement_exponential (l : ℕ) :
    ((2*l:ℕ):ℝ)+1 ≤ (3:ℝ)^l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
      rw [pow_succ]
      push_cast at ih ⊢
      have hl : (0:ℝ) ≤ l := by positivity
      nlinarith only [ih,hl]

/-- An exponential-series majorant for every extracted order q.
All constants depend on the finite jet and t, not the walk length. -/
theorem metric_walk_exponential_majorant (b : Profiles) (a t : ℝ)
    (q l : ℕ) :
    |walkTerm b a t q l| ≤
      ((|2*t| * (metricJetConstant b a q*((q:ℝ)+1)))^2 * (3:ℝ)^q)^l /
        (l.factorial:ℝ) := by
  let A : ℝ := |2*t| * (metricJetConstant b a q*((q:ℝ)+1))
  have hC := metric_jet_constant_ge_one b a q
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hf : (1:ℝ) ≤ (l.factorial:ℝ) := by
    exact_mod_cast (show 1 ≤ l.factorial from Nat.factorial_pos l)
  have hp : 0 < (l.factorial:ℝ) := by positivity
  have hL : 0 ≤ ((2*l:ℕ):ℝ)+1 := by positivity
  have hpow : (((2*l:ℕ):ℝ)+1)^q ≤ (3:ℝ)^(q*l) := by
    calc
      _ ≤ ((3:ℝ)^l)^q :=
        pow_le_pow_left₀ hL (metric_displacement_exponential l) q
      _ = _ := by rw [← pow_mul,Nat.mul_comm l q]
  change |walkTerm b a t q l| ≤ (A^2*(3:ℝ)^q)^l/(l.factorial:ℝ)
  calc
    _ ≤ A^(2*l)*(((2*l:ℕ):ℝ)+1)^q / ((l.factorial:ℝ)^2) :=
      metric_walk_term_majorant b a t q l
    _ ≤ A^(2*l)*(3:ℝ)^(q*l) / ((l.factorial:ℝ)^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (A^2*(3:ℝ)^q)^l / ((l.factorial:ℝ)^2) := by
      rw [pow_mul A 2 l,pow_mul (3:ℝ) q l]
      exact congrArg (fun x : ℝ => x / ((l.factorial:ℝ)^2))
        (mul_pow (A^2) ((3:ℝ)^q) l).symm
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) hp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hf) hp.le]

/-- Absolute summability of the actual all-order closed-walk series.
This proves the summability clause of Theorem 5.21 independently of
the contour exchange and of the uniform metric remainder. -/
theorem metric_walk_all_orders_abs_summable (b : Profiles) (a t : ℝ)
    (q : ℕ) : Summable (fun l => |walkTerm b a t q l|) := by
  exact Summable.of_nonneg_of_le
    (fun l => abs_nonneg _)
    (metric_walk_exponential_majorant b a t q)
    (Real.summable_pow_div_factorial
      ((|2*t| * (metricJetConstant b a q*((q:ℝ)+1)))^2 * (3:ℝ)^q))

theorem metric_walk_all_orders_summable (b : Profiles) (a t : ℝ)
    (q : ℕ) : Summable (walkTerm b a t q) := by
  have h : Summable (fun l => ‖walkTerm b a t q l‖) := by
    simpa only [Real.norm_eq_abs] using metric_walk_all_orders_abs_summable b a t q
  exact h.of_norm


/-- A compact bound on the literal finite jet constant. Only the
profiles through the requested order need be analytic. -/
theorem metric_compact_jet_constant (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S ⊆ Ioi 0) (q : ℕ)
    (hb : ∀ k ≤ q, AnalyticOnNhd ℝ (b k) (Ioi 0)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ S, metricJetConstant b a q ≤ C := by
  have hc : ContinuousOn (fun a => metricJetConstant b a q) S := by
    unfold metricJetConstant
    apply continuousOn_const.add
    apply continuousOn_finset_sum
    intro j hj
    apply continuousOn_finset_sum
    intro k hk
    have hjq : j ≤ q := by have := Finset.mem_range.mp hj; omega
    have hkj : k ≤ j := by have := Finset.mem_range.mp hk; omega
    exact ((UniformLanczos.ActualProfileRegularity20261205.derivative_continuity_on_open
      (b k) (Ioi 0) isOpen_Ioi (hb k (hkj.trans hjq)) (j-k)).mono hpos).abs.div_const _
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨1+|C|,by linarith [abs_nonneg C],?_⟩
  intro a ha
  have h := hC a ha
  rw [Real.norm_eq_abs,abs_of_nonneg
    ((show (0:ℝ)≤1 by norm_num).trans (metric_jet_constant_ge_one b a q))] at h
  linarith [le_abs_self C]

/-- A single factorial majorant on a compact proportional-index set
and a bounded time interval, with no dependence on the lattice size. -/
theorem metric_compact_walk_majorant (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S ⊆ Ioi 0) (q : ℕ)
    (hb : ∀ k ≤ q, AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a ∈ S, ∀ t : ℝ, |t| ≤ T → ∀ l : ℕ,
      |walkTerm b a t q l| ≤ D^l/(l.factorial:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := metric_compact_jet_constant b S hS hpos q hb
  have hC0 : 0 ≤ C := by linarith
  let D : ℝ := ((2*T)*(C*((q:ℝ)+1)))^2*(3:ℝ)^q
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro a ha t ht l
  have hc := metric_jet_constant_ge_one b a q
  have hca : 0 ≤ metricJetConstant b a q := by linarith
  have htime : |2*t| ≤ 2*T := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hbnd : |2*t| * (metricJetConstant b a q*((q:ℝ)+1)) ≤
      (2*T)*(C*((q:ℝ)+1)) :=
    mul_le_mul htime (mul_le_mul_of_nonneg_right (hbound a ha) (by positivity))
      (by positivity) (by positivity)
  have hs : (|2*t| * (metricJetConstant b a q*((q:ℝ)+1)))^2*(3:ℝ)^q ≤ D := by
    dsimp only [D]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbnd 2) (by positivity)
  apply (metric_walk_exponential_majorant b a t q l).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) hs l

/-- The uniform majorizing sequence is itself summable. This is the
Weierstrass bound needed for the compact-uniform analytic transfer. -/
theorem metric_compact_summable_majorant (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S ⊆ Ioi 0) (q : ℕ)
    (hb : ∀ k ≤ q, AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ d : ℕ → ℝ, Summable d ∧
      ∀ a ∈ S, ∀ t : ℝ, |t| ≤ T → ∀ l : ℕ, |walkTerm b a t q l| ≤ d l := by
  obtain ⟨D,_,hD⟩ := metric_compact_walk_majorant b S hS hpos q hb T hT
  exact ⟨fun l => D^l/(l.factorial:ℝ),Real.summable_pow_div_factorial D,hD⟩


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

#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_bond_bound
#print axioms UniformLanczos.KreinMetric521Contract.metric_bond_jet_majorant
#print axioms UniformLanczos.KreinMetric521Contract.metric_product_coeff_majorant

#print axioms UniformLanczos.KreinMetric521Contract.metric_jet_constant_ge_one
#print axioms UniformLanczos.KreinMetric521Contract.metric_jet_constant_bound
#print axioms UniformLanczos.KreinMetric521Contract.metric_literal_bond_coeff
#print axioms UniformLanczos.KreinMetric521Contract.metric_literal_walk_majorant
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_term_majorant

#print axioms UniformLanczos.KreinMetric521Contract.metric_displacement_exponential
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_exponential_majorant
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_all_orders_abs_summable
#print axioms UniformLanczos.KreinMetric521Contract.metric_walk_all_orders_summable

#print axioms UniformLanczos.KreinMetric521Contract.metric_compact_jet_constant
#print axioms UniformLanczos.KreinMetric521Contract.metric_compact_walk_majorant
#print axioms UniformLanczos.KreinMetric521Contract.metric_compact_summable_majorant
