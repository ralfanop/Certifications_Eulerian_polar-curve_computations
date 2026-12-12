import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import UniformLanczos.Theorem516Conditional20261207

noncomputable section
open Set
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
namespace UniformLanczos.M12FollowupR2

/-- Discharge the insertion summability field on every admissible
contour of the literal leading profile. -/
theorem admissible_insertion_summable (b : Profiles)
    (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) (N : ℕ)
    (a : ℝ) (ha : 0<a) (hb : b 0 a=leading a)
    (hγ : AdmissibleAt f γ b N a) (t : ℝ) (ht : t∈Icc 0 1)
    (q k : ℕ) (i j : ℤ) :
    Summable (fun m : ℤ => frozenKernel (b 0 a) (γ a t) i m *
      ((bondJet b a k m:ℂ)*resolventJet b a (γ a t) (q-k) (m-1) j +
       (bondJet b a k (m+1):ℂ)*resolventJet b a (γ a t) (q-k) (m+1) j)) := by
  obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hw⟩ := hγ
  have h0 : 0 ≤ b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a ≤ 1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  have hz : γ a t ∈ frozenDomain (b 0 a) := by
    intro hm
    obtain ⟨x,hx,he⟩ := hm
    exact (havoid t ht).2 x hx he.symm
  exact (actual_resolvent_insertion_summable b a h0 h1 (q-k) k i j (γ a t) hz).of_norm

/-- Specialization to the actual recursive profiles, with no
summability hypothesis among the inputs. -/
theorem actual_admissible_insertions (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ)
    (hγ : ∀ a>0,AdmissibleAt f γ (actualProfile f γ) N a) :
    ∀ a>0, ∀ t∈Icc (0:ℝ) 1, ∀ q<N, ∀ k, 0<k → k≤q → ∀ i j : ℤ,
      Summable (fun m : ℤ => frozenKernel (actualProfile f γ 0 a) (γ a t) i m *
        ((bondJet (actualProfile f γ) a k m:ℂ)*
          resolventJet (actualProfile f γ) a (γ a t) (q-k) (m-1) j +
        (bondJet (actualProfile f γ) a k (m+1):ℂ)*
          resolventJet (actualProfile f γ) a (γ a t) (q-k) (m+1) j)) := by
  intro a ha t ht q hq k hk hkq i j
  apply admissible_insertion_summable _ f γ N a ha _ (hγ a ha) t ht q k i j
  change profile (actualG f γ) 0 a = leading a
  rw [profile_zero]

end UniformLanczos.M12FollowupR2
#print axioms UniformLanczos.M12FollowupR2.admissible_insertion_summable
#print axioms UniformLanczos.M12FollowupR2.actual_admissible_insertions
