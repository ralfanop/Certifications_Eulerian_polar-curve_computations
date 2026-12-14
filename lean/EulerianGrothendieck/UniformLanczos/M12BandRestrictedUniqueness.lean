import UniformLanczos.Theorem516Conditional20261207

noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem516Conditional20261207
open UniformLanczos.ActualLocalRecursionUniqueness20261205
namespace UniformLanczos.M12BandRestrictedUniqueness

/-- Recursion uniqueness needs contour transport only for profiles
with the common prescribed frozen spectral band at the point.
Transport for arbitrary profiles, whose spectral band can cross either
path, is neither necessary nor assumed. -/
theorem recursive_unique_on_common_band
    (b c : Profiles) (f g : ℕ → ℂ → ℂ) (γ η : ℝ → ℝ → ℂ) (N : ℕ)
    (hb : ProfileConditions b f γ N) (hc : ProfileConditions c g η N)
    (htransport : ∀ (d : Profiles) (a : ℝ), 0<a → d 0 a = Real.sqrt (UniformLanczos.Profile.F a) → ∀ q<N,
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
          (htransport (withoutTop c (n+1)) a hap (by
            simpa [withoutTop] using hc0 a hap) (n+1) hq)
      have hsum : (∑ k ∈ range n, b (k+1) a*actualG f γ b a (n-k)) =
          ∑ k ∈ range n, c (k+1) a*actualG g η c a (n-k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hG : actualG f γ b a (n-k) = actualG g η c a (n-k) := by
          apply congrArg Complex.re
          exact (contour_prefix_positive f γ b c a ha (n-k)
            (fun l hl => hp l (by omega))).trans
            (htransport c a hap (hc0 a hap) (n-k) (by omega))
        rw [hp (k+1) (by omega) ha,hG]
      change b (n+1) a = c (n+1) a
      rw [(hbrec a hap n hq).2,(hcrec a hap n hq).2,hzero,htop,hsum]

end UniformLanczos.M12BandRestrictedUniqueness
#print axioms UniformLanczos.M12BandRestrictedUniqueness.recursive_unique_on_common_band
