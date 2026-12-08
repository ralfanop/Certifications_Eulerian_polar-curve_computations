import UniformLanczos.ActualLocalRecursionUniqueness20261205
import UniformLanczos.ActualUniformAssembly20261205

noncomputable section
open Complex Set Finset MeasureTheory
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

end UniformLanczos.Theorem516Conditional20261207

#print axioms UniformLanczos.Theorem516Conditional20261207.theorem_5_16_conditional
