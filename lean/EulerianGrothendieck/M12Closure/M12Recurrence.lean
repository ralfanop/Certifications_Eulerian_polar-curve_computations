import UniformLanczos.M12RevisedCanonicalAssembly
noncomputable section
open Complex ComplexConjugate Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualUniformAssembly20261205
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualLocalRecursionUniqueness20261205
open UniformLanczos.Theorem59
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204


open UniformLanczos.M12RevisedCanonicalAssembly
open UniformLanczos.M12FullWindowUniformAssembly
open UniformLanczos.M12EffectiveRateUniqueness
namespace UniformLanczos.M12RevisedTransfer
structure Inputs (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) (n : ℕ) : Prop where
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

  windows : FullWindows (actualProfile f γ) n

theorem recurrence (n : ℕ) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (h : Inputs f γ n) :
    ProfileConditions (actualProfile f γ) f γ (n+1) ∧
    FiniteRate (actualProfile f γ) (n+1) ∧
    (∀ c : Profiles, (∀ q<n+1, ContinuousOn (c q) (Set.Ioi (0:ℝ))) →
      FiniteRate c (n+1) → ∀ q<n+1, EqOn (actualProfile f γ q) (c q) (Set.Ioi (0:ℝ))) := by
  let b := actualProfile f γ
  have hb : ProfileConditions b f γ (n+1) := by
    refine ⟨h.analytic,?_,h.realAgreement,h.admissible,h.summability,h.reality,?_⟩
    · intro a ha
      change profile (actualG f γ) 0 a = _
      rw [profile_zero]
      exact leading_sqrt ha
    · intro a ha q hq
      exact ⟨h.truncatedReality a ha q hq,actual_contour_recursion f γ q a⟩

  have hr := finite_rate_from_full_windows b n h.windows
  exact ⟨hb,hr,fun c hc hrc => effective_rate_unique (n+1) b c
    (fun q hq => (hb.1 q hq).continuousOn) hc hr hrc⟩
#print axioms recurrence
end UniformLanczos.M12RevisedTransfer
