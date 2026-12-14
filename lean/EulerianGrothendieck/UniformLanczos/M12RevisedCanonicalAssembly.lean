import UniformLanczos.M12FullWindowUniformAssembly
import UniformLanczos.M12EffectiveRateUniqueness
import UniformLanczos.Theorem516Conditional20261207

noncomputable section
open Set
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem516Conditional20261207
open UniformLanczos.M12FullWindowUniformAssembly UniformLanczos.M12EffectiveRateUniqueness
namespace UniformLanczos.M12RevisedCanonicalAssembly

/-- Explicit remaining window data, now with a lower bound on the complete
averaged operator, as approved in the revised manuscript. -/
def FullWindows (b : Profiles) (n : ℕ) : Prop :=
  ∀ S : Set ℝ, IsCompact S → S ⊆ Set.Ioi (0:ℝ) →
    ∃ (c : Profiles) (M0 : ℕ) (δ t κ Ca Cb Cf : ℝ),
      4 ≤ M0 ∧ 0 < δ ∧ 0 < t ∧ 0 < κ ∧ 0 ≤ Ca ∧ 0 ≤ Cb ∧ 0 ≤ Cf ∧
      (∀ q < n+1, ∀ a ∈ S, c q a = b q a) ∧
      (∀ M j : ℕ, M0 ≤ M → (j:ℝ)/(M:ℝ) ∈ S →
        ∃ L : ℕ, 2 ≤ L ∧ δ*(M:ℝ) ≤ L ∧
          Nonempty (FullWindowAnalyticData c M j L n t κ Ca Cb Cf))

/-- Assemble the revised statement from actual staged recursion and
the full-window construction. Neither an arbitrary formal recursion nor
an asserted error estimate is sufficient. The analytic inputs remain
explicit, and this is not yet an unconditional final theorem. -/
theorem revised_from_canonical_windows
    (h : ∀ n : ℕ, ∃ (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
      ProfileConditions (actualProfile f γ) f γ (n+1) ∧
      FullWindows (actualProfile f γ) n) :
    RevisedStatement := by
  apply revised_from_existence
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  obtain ⟨f,γ,hp,hw⟩ := h n
  exact ⟨actualProfile f γ,f,γ,hp,
    finite_rate_from_full_windows (actualProfile f γ) n hw⟩

end UniformLanczos.M12RevisedCanonicalAssembly
#print axioms UniformLanczos.M12RevisedCanonicalAssembly.revised_from_canonical_windows
