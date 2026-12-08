import UniformLanczos.Theorem516Contract20261205
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Complex Finset Set
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.ActualLocalRecursionUniqueness20261205

/-- Equality on the positive proportional-index domain suffices.
The proof does not require agreement of arbitrary global extensions. -/
theorem bond_prefix_positive (b c : Profiles) (α : ℝ) (hα : α ∈ Set.Ioi (0:ℝ))
    (q : ℕ) (m : ℤ)
    (h : ∀ k ≤ q, EqOn (b k) (c k) (Set.Ioi (0:ℝ))) :
    bondJet b α q m = bondJet c α q m := by
  unfold bondJet
  apply Finset.sum_congr rfl
  intro k hk
  have hkq : k ≤ q := by have hh := mem_range.mp hk; omega
  rw [(h k hkq).iteratedDeriv_of_isOpen isOpen_Ioi (q-k) hα]

theorem resolvent_prefix_positive (b c : Profiles) (α : ℝ)
    (hα : α ∈ Set.Ioi (0:ℝ)) (z : ℂ) (q : ℕ)
    (h : ∀ k ≤ q, EqOn (b k) (c k) (Set.Ioi (0:ℝ))) :
    resolventJet b α z q = resolventJet c α z q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero =>
      rw [resolvent_zero,resolvent_zero,h 0 le_rfl hα]
    | succ q =>
      funext i j
      rw [resolventJet,resolventJet]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : q-k.val < q+1 := by omega
      rw [ih (q-k.val) hlt (fun l hl => h l (by omega))]
      unfold resolventStep
      rw [h 0 (by omega) hα]
      apply tsum_congr
      intro m
      have hk' : k.val+1 ≤ q+1 := by have hh := k.isLt; omega
      rw [bond_prefix_positive b c α hα (k.val+1) m
        (fun l hl => h l (hl.trans hk')),
        bond_prefix_positive b c α hα (k.val+1) (m+1)
          (fun l hl => h l (hl.trans hk'))]

theorem contour_prefix_positive (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (b c : Profiles) (α : ℝ) (hα : α ∈ Set.Ioi (0:ℝ)) (q : ℕ)
    (h : ∀ k ≤ q, EqOn (b k) (c k) (Set.Ioi (0:ℝ))) :
    contourG f γ b α q = contourG f γ c α q := by
  unfold contourG
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  apply congrArg (fun w : ℂ => w * deriv (γ α) t)
  apply Finset.sum_congr rfl
  intro k hk
  rw [resolvent_prefix_positive b c α hα (γ α t) (q-k)
    (fun l hl => h l (by omega))]

/-- Uniqueness of the actual recursive coefficients for fixed f and
contour. The further equality across admissible contours requires
the contour-deformation result, not a global extension assumption. -/
theorem recursive_unique_fixed_contour (b c : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ)
    (hb : ProfileConditions b f γ N) (hc : ProfileConditions c f γ N) :
    ∀ q < N, EqOn (b q) (c q) (Set.Ioi (0:ℝ)) := by
  obtain ⟨_,hb0,_,_,_,_,hbrec⟩ := hb
  obtain ⟨_,hc0,_,_,_,_,hcrec⟩ := hc
  intro q hq
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro α hα
    have ha : 0 < α := hα
    cases q with
    | zero =>
      exact (hb0 α ha).trans (hc0 α ha).symm
    | succ n =>
      have hp : ∀ k < n+1, EqOn (b k) (c k) (Set.Ioi (0:ℝ)) :=
        fun k hk => ih k hk (hk.trans hq)
      have hzero : b 0 α = c 0 α := hp 0 (by omega) hα
      have ht : ∀ k ≤ n+1, EqOn (withoutTop b (n+1) k)
          (withoutTop c (n+1) k) (Set.Ioi (0:ℝ)) := by
        intro k hk x hx
        by_cases he : k=n+1
        · simp [withoutTop,he]
        · simpa only [withoutTop,if_neg he] using hp k (by omega) hx
      have htop : actualG f γ (withoutTop b (n+1)) α (n+1) =
          actualG f γ (withoutTop c (n+1)) α (n+1) :=
        congrArg Complex.re (contour_prefix_positive f γ _ _ α hα (n+1) ht)
      have hsum : (∑ k ∈ range n, b (k+1) α*actualG f γ b α (n-k)) =
          ∑ k ∈ range n, c (k+1) α*actualG f γ c α (n-k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have hG : actualG f γ b α (n-k) = actualG f γ c α (n-k) :=
          congrArg Complex.re (contour_prefix_positive f γ b c α hα (n-k)
            (fun l hl => hp l (by omega)))
        rw [hp (k+1) (by omega) hα,hG]
      change b (n+1) α = c (n+1) α
      rw [(hbrec α ha n hq).2,(hcrec α ha n hq).2,hzero,htop,hsum]

end UniformLanczos.ActualLocalRecursionUniqueness20261205
#print axioms UniformLanczos.ActualLocalRecursionUniqueness20261205.bond_prefix_positive
#print axioms UniformLanczos.ActualLocalRecursionUniqueness20261205.resolvent_prefix_positive
#print axioms UniformLanczos.ActualLocalRecursionUniqueness20261205.contour_prefix_positive
#print axioms UniformLanczos.ActualLocalRecursionUniqueness20261205.recursive_unique_fixed_contour
