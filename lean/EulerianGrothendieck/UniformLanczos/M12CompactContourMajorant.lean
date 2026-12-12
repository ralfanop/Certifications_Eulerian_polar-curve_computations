import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import UniformLanczos.Theorem516Contract20261205
import UniformLanczos.ActualRecursiveProfile20261204

set_option maxHeartbeats 6000000
noncomputable section
open Set Filter spectrum
open scoped Topology
open M12BilateralJacobi M12JacobiPropagation M12GeneralContourComposition
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ActualInfiniteJetHolomorphy20261208
open UniformLanczos.ActualFrozenHolomorphicDomain20261208

namespace UniformLanczos.M12CompactContourMajorant

/-- Compactness of the actual admissible path yields one frozen
exponential localization bound, not a different bound for each point. -/
theorem admissible_uniform_frozen_decay (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a) :
    ∃ A c : ℝ, 0≤A ∧ 0<c ∧
      ∀ t∈Icc (0:ℝ) 1, ∀ i j : ℤ,
        ‖frozenKernel (b 0 a) (γ a t) i j‖≤A*Real.exp (-c*d i j) := by
  obtain ⟨U,ho,hc,hband,hf,hs,hcont,hclose,havoid,hw⟩ := hγ
  have h0 : 0≤b 0 a := by rw [hb]; exact (leading_positive ha).le
  have h1 : b 0 a≤1/2 := by
    rw [hb]
    exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha).2.le.trans (by norm_num)
  let T := J (frozenBonds (b 0 a) h0 h1)
  have hz : ∀ t∈Icc (0:ℝ) 1, γ a t∈frozenDomain (b 0 a) := by
    intro t ht hm
    obtain ⟨x,hx,he⟩ := hm
    exact (havoid t ht).2 x hx he.symm
  have hr : ContinuousOn (fun z : ℂ => ‖resolvent T z‖) (frozenDomain (b 0 a)) := by
    intro z hzd
    exact ((actual_resolvent_holomorphic T z
      (frozen_domain_resolvent (b 0 a) h0 h1 z hzd)).continuousAt.norm).continuousWithinAt
  have hrc : ContinuousOn (fun t : ℝ => ‖resolvent T (γ a t)‖) (Icc 0 1) :=
    hr.comp hcont hz
  have hK : IsCompact ((fun t : ℝ => ‖resolvent T (γ a t)‖) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hrc
  obtain ⟨C,hC⟩ := hK.bddAbove
  have hbound (t : ℝ) (ht : t∈Icc 0 1) : ‖resolvent T (γ a t)‖ ≤ max C 0 :=
    (hC (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)
  obtain ⟨c,hc',hdec⟩ := literal_frozen_uniform_decay (max C 0) (le_max_right _ _)
  refine ⟨2*max C 0,c,by positivity,hc',?_⟩
  intro t ht i j
  exact hdec (b 0 a) h0 h1 (γ a t)
    (frozen_domain_avoids_symbol (b 0 a) h0 (γ a t) (hz t ht))
    (frozen_domain_resolvent (b 0 a) h0 h1 (γ a t) (hz t ht))
    (hbound t ht) i j

/-- Uniform normal summability of actual insertion terms on the
whole admissible path; a single lattice majorant is independent of
the contour parameter. This is the bound needed before exchanging
the insertion sum and contour integral. -/
theorem admissible_insertion_normal_majorant (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a)
    (p k : ℕ) (i j : ℤ) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ t∈Icc (0:ℝ) 1, ∀ m : ℤ,
      ‖frozenKernel (b 0 a) (γ a t) i m *
        ((bondJet b a k m:ℂ)*resolventJet b a (γ a t) p (m-1) j +
         (bondJet b a k (m+1):ℂ)*resolventJet b a (γ a t) p (m+1) j)‖≤M m := by
  obtain ⟨A,c,hA,hc,hdec⟩ := admissible_uniform_frozen_decay b f γ N a ha hb hγ
  let V : Set ℂ := (γ a) '' Icc (0:ℝ) 1
  have hK : ∀ z∈V, ∀ i m : ℤ, ‖frozenKernel (b 0 a) z i m‖≤A*Real.exp (-c*d i m) := by
    intro z hz i m
    obtain ⟨t,ht,rfl⟩ := hz
    exact hdec t ht i m
  obtain ⟨M,hM,hbound⟩ := insertion_normal_majorant b a V A c hA hc hK p k i j
  exact ⟨M,hM,fun t ht m => hbound m (γ a t) (Set.mem_image_of_mem _ ht)⟩

end UniformLanczos.M12CompactContourMajorant
#print axioms UniformLanczos.M12CompactContourMajorant.admissible_uniform_frozen_decay
#print axioms UniformLanczos.M12CompactContourMajorant.admissible_insertion_normal_majorant
