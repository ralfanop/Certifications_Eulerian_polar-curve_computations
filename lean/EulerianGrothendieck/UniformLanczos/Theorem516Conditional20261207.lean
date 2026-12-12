import UniformLanczos.ActualLocalRecursionUniqueness20261205
import UniformLanczos.ActualUniformAssembly20261205
import UniformLanczos.Theorem516CommonContour20261206

noncomputable section
open Complex ComplexConjugate Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualUniformAssembly20261205
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualLocalRecursionUniqueness20261205
open UniformLanczos.Theorem59
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204

namespace UniformLanczos.Theorem516Conditional20261207

/-- Explicit unresolved analytic inputs for the author's authorized
conditional revision. The profiles are the actual staged recursion,
not arbitrary coefficients chosen to fit the estimate. No final
coefficient estimate or uniqueness assertion is an input. -/
structure AnalyticInputs (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) (n : ℕ) : Prop where
  analytic : ∀ q < n+1, AnalyticOnNhd ℝ (actualProfile f γ q) (Ioi 0)
  realAgreement : ∀ q < n+1, ∀ x ∈ Ioo (-(1/2):ℝ) (1/2),
    f q (x:ℂ) = (canonicalF q x:ℂ)
  admissible : ∀ a > 0, AdmissibleAt f γ (actualProfile f γ) (n+1) a
  summability : ∀ a > 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ q < n+1,
    ∀ k, 0 < k → k ≤ q → ∀ i j : ℤ,
      Summable (fun m : ℤ => frozenKernel (actualProfile f γ 0 a) (γ a t) i m *
        ((bondJet (actualProfile f γ) a k m:ℂ) *
          resolventJet (actualProfile f γ) a (γ a t) (q-k) (m-1) j +
         (bondJet (actualProfile f γ) a k (m+1):ℂ) *
          resolventJet (actualProfile f γ) a (γ a t) (q-k) (m+1) j))
  reality : ∀ a > 0, ∀ q < n+1, (contourG f γ (actualProfile f γ) a q).im = 0
  truncatedReality : ∀ a : ℝ, 0 < a → ∀ q : ℕ, q+1 < n+1 →
    (contourG f γ (withoutTop (actualProfile f γ) (q+1)) a (q+1)).im = 0
  windows : ∀ S : Set ℝ, IsCompact S → S ⊆ Ioi 0 →
    ∃ (c : Profiles) (M0 : ℕ) (δ t Ca Cb Cf : ℝ),
      4 ≤ M0 ∧ 0 < δ ∧ 0 < t ∧ 0 ≤ Ca ∧ 0 ≤ Cb ∧ 0 ≤ Cf ∧
      (∀ q < n+1, ∀ a ∈ S, c q a = actualProfile f γ q a) ∧
      (∀ M j : ℕ, M0 ≤ M → (j:ℝ)/(M:ℝ) ∈ S →
        ∃ L : ℕ, 2 ≤ L ∧ δ*(M:ℝ) ≤ L ∧
          Nonempty (WindowAnalyticData c M j L n t Ca Cb Cf))

/-- Conditional all-finite-order expansion, with uniqueness for fixed
holomorphic extension and contour. This is deliberately distinct from
the original unconditional FinalStatement. -/
def ConditionalStatement : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
    (∀ n : ℕ, N = n+1 → AnalyticInputs f γ n) →
    ProfileConditions (actualProfile f γ) f γ N ∧
    FiniteRate (actualProfile f γ) N ∧
    (∀ c : Profiles, ProfileConditions c f γ N →
      ∀ q < N, ∀ a > 0, c q a = actualProfile f γ q a)

theorem theorem_5_16_conditional : ConditionalStatement := by
  intro N hN f γ hInput
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have h := hInput n rfl
  let b := actualProfile f γ
  have hb : ProfileConditions b f γ (n+1) := by
    refine ⟨h.analytic,?_,h.realAgreement,h.admissible,h.summability,h.reality,?_⟩
    · intro a ha
      change profile (actualG f γ) 0 a = _
      rw [profile_zero]
      exact leading_sqrt ha
    · intro a ha q hq
      exact ⟨h.truncatedReality a ha q hq,actual_contour_recursion f γ q a⟩
  refine ⟨hb,?_,?_⟩
  · intro S hS hpos
    obtain ⟨c,M0,δ,t,Ca,Cb,Cf,hM0,hδ,ht,hCa,hCb,hCf,hAgree,hWindow⟩ :=
      h.windows S hS hpos
    obtain ⟨C,hC,hbound⟩ := compact_uniform_transfer b c S hpos n M0 hM0
      δ t Ca Cb Cf hδ ht hCa hCb hCf hAgree hWindow
    exact ⟨C,hC,M0,hM0,hbound⟩
  · intro c hc q hq a ha
    exact recursive_unique_fixed_contour c b f γ (n+1) hc hb q hq ha

/-- R1. Choose actual common extensions and contours without assuming
AnalyticInputs. Admissibility depends only on the leading profile, so
the construction is not circular in the recursive coefficients. -/
theorem actual_canonical_admissibility (N : ℕ) :
    ∃ (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
      (∀ q<N, ∀ x ∈ Ioo (-(1/2):ℝ) (1/2),
        f q (x:ℂ) = (canonicalF q x:ℂ)) ∧
      (∀ a>0, AdmissibleAt f γ (actualProfile f γ) N a) := by
  let c : Profiles := fun _ => leading
  obtain ⟨f,γ,hf,hγ⟩ :=
    UniformLanczos.Theorem516CommonContour20261206.canonical_admissible_contours
      c N (fun _ _ => rfl)
  refine ⟨f,γ,hf,?_⟩
  intro a ha
  have hb : actualProfile f γ 0 a = leading a := by
    change profile (actualG f γ) 0 a = _
    rw [profile_zero]
  have h := hγ a ha
  unfold AdmissibleAt at h ⊢
  rw [hb]
  exact h

/-- R2. Simultaneous reality of the literal and top-deleted
coefficients for a reflected elliptic contour. Reflection of the
actual holomorphic extensions is the remaining analytic premise. -/
theorem actual_ellipse_reality_pair (f : ℕ → ℂ → ℂ) (r e a : ℝ) (q : ℕ)
    (hf : ∀ k ≤ q+1, ∀ t : ℝ,
      conj (f k (UniformLanczos.Theorem516CommonContour20261206.ellipse r e t)) =
        f k (conj (UniformLanczos.Theorem516CommonContour20261206.ellipse r e t))) :
    let γ : ℝ → ℝ → ℂ := fun _ =>
      UniformLanczos.Theorem516CommonContour20261206.ellipse r e
    (∀ p ≤ q+1, (contourG f γ (actualProfile f γ) a p).im = 0) ∧
    (contourG f γ (withoutTop (actualProfile f γ) (q+1)) a (q+1)).im = 0 := by
  dsimp only
  constructor
  · intro p hp
    exact UniformLanczos.Theorem516CommonContour20261206.ellipse_contour_real
      f _ a r e p (fun k hk => hf k (hk.trans hp))
  · exact UniformLanczos.Theorem516CommonContour20261206.ellipse_contour_real
      f _ a r e (q+1) hf

/-- R3. Finite-order analytic data can be zero-extended in the order
index. The global Taylor estimates need no analytic hypotheses on
coefficients that do not occur in the requested finite expansion. -/
def finiteProfile (b : Profiles) (N : ℕ) : Profiles :=
  fun k => if k<N then b k else fun _ => 0

theorem finite_profile_analytic (b : Profiles) (N : ℕ)
    (hb : ∀ k<N, AnalyticOnNhd ℝ (b k) (Ioi 0)) :
    ∀ k, AnalyticOnNhd ℝ (finiteProfile b N k) (Ioi 0) := by
  intro k
  by_cases hk : k<N
  · simpa [finiteProfile,hk] using hb k hk
  · simpa [finiteProfile,hk] using
      (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) (Ioi 0))

theorem finite_profile_jet (b : Profiles) (N q : ℕ) (hq : q<N)
    (a : ℝ) (m : ℤ) :
    bondJet (finiteProfile b N) a q m = bondJet b a q m := by
  apply bond_prefix
  intro k hk
  simp [finiteProfile,hk.trans_lt hq]

theorem finite_profile_resolvent (b : Profiles) (N q : ℕ) (hq : q<N)
    (a : ℝ) (z : ℂ) :
    resolventJet (finiteProfile b N) a z q = resolventJet b a z q := by
  apply resolvent_prefix
  intro k hk
  simp [finiteProfile,hk.trans_lt hq]

theorem finite_profile_contour (b : Profiles) (N q : ℕ) (hq : q<N)
    (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) (a : ℝ) :
    contourG f γ (finiteProfile b N) a q = contourG f γ b a q := by
  apply contour_prefix
  intro k hk
  simp [finiteProfile,hk.trans_lt hq]

/-- R4. The recursive uniqueness induction works across arbitrary
admissible extensions once the contour functional is invariant for
the same profile. No equality of global extensions is required.
The contour deformation itself remains an independent obligation. -/
theorem recursive_unique_contour_transport
    (b c : Profiles) (f g : ℕ → ℂ → ℂ) (γ η : ℝ → ℝ → ℂ) (N : ℕ)
    (hb : ProfileConditions b f γ N) (hc : ProfileConditions c g η N)
    (htransport : ∀ (d : Profiles) (a : ℝ), 0<a → ∀ q<N,
      contourG f γ d a q = contourG g η d a q) :
    ∀ q<N, EqOn (b q) (c q) (Ioi 0) := by
  obtain ⟨_,hb0,_,_,_,_,hbrec⟩ := hb
  obtain ⟨_,hc0,_,_,_,_,hcrec⟩ := hc
  intro q hq
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro a ha
    have hap : 0<a := ha
    cases q with
    | zero => exact (hb0 a hap).trans (hc0 a hap).symm
    | succ n =>
      have hp : ∀ k < n+1, EqOn (b k) (c k) (Ioi 0) :=
        fun k hk => ih k hk (hk.trans hq)
      have hzero : b 0 a = c 0 a := hp 0 (by omega) ha
      have ht : ∀ k ≤ n+1, EqOn (withoutTop b (n+1) k)
          (withoutTop c (n+1) k) (Ioi 0) := by
        intro k hk x hx
        by_cases he : k=n+1
        · simp [withoutTop,he]
        · simpa only [withoutTop,if_neg he] using hp k (by omega) hx
      have htop : actualG f γ (withoutTop b (n+1)) a (n+1) =
          actualG g η (withoutTop c (n+1)) a (n+1) := by
        apply congrArg Complex.re
        exact (contour_prefix_positive f γ _ _ a ha (n+1) ht).trans
          (htransport _ a hap (n+1) hq)
      have hsum : (∑ k ∈ range n, b (k+1) a*actualG f γ b a (n-k)) =
          ∑ k ∈ range n, c (k+1) a*actualG g η c a (n-k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have hG : actualG f γ b a (n-k) = actualG g η c a (n-k) := by
          apply congrArg Complex.re
          exact (contour_prefix_positive f γ b c a ha (n-k)
            (fun l hl => hp l (by omega))).trans
            (htransport c a hap (n-k) (by omega))
        rw [hp (k+1) (by omega) ha,hG]
      change b (n+1) a = c (n+1) a
      rw [(hbrec a hap n hq).2,(hcrec a hap n hq).2,hzero,htop,hsum]


end UniformLanczos.Theorem516Conditional20261207

#print axioms UniformLanczos.Theorem516Conditional20261207.theorem_5_16_conditional

#print axioms UniformLanczos.Theorem516Conditional20261207.actual_canonical_admissibility
#print axioms UniformLanczos.Theorem516Conditional20261207.actual_ellipse_reality_pair
#print axioms UniformLanczos.Theorem516Conditional20261207.finite_profile_analytic
#print axioms UniformLanczos.Theorem516Conditional20261207.finite_profile_jet
#print axioms UniformLanczos.Theorem516Conditional20261207.finite_profile_resolvent
#print axioms UniformLanczos.Theorem516Conditional20261207.finite_profile_contour
#print axioms UniformLanczos.Theorem516Conditional20261207.recursive_unique_contour_transport
