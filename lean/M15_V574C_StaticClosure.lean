import M15_V574C_HamiltonianThreshold

/-! Semantic closure of the main identities of Proposition 11.12:
the unique entire extension of the operator trace-log germ is the
complete integral-minor series, equals the limit of the normalized
Volterra solution, and detects the exact whole-line Hamiltonian threshold. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace M15.Normalized.Generator
open M15.Fredholm M15.Jost522.Fredholm
variable (g : Generator)
local notation "H" => Ltwo g.staticMassMeasure

theorem static_ordered_minor_exact (n : ℕ) (x : TupleSpace (n+1)) (hx : Monotone x) :
    g.staticMinor x = (g.staticJ (x (Fin.last n)):ℂ) *
      ∏ j : Fin n, ((g.staticJ (x j.castSucc):ℂ)-(g.staticJ (x j.succ):ℂ)) :=
  static_ordered_minor g.staticJ n x hx

variable [IsFiniteMeasure g.staticMassMeasure]

theorem staticDet_exists_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H) :
    ∃! F : ℂ → ℂ, Differentiable ℂ F ∧
      F =ᶠ[𝓝 0] fun ξ : ℂ => absoluteDet e (ξ • g.staticOp) := by
  refine ⟨g.staticMinorDet,⟨g.staticMinorDet_entire,(g.staticDet_germ e).symm⟩,?_⟩
  intro F hF
  exact g.staticDet_unique_entire e F hF.1 hF.2

theorem staticDet_entire_basis_independent {ι κ : Type*}
    (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ H) (S : ℂ → ℂ)
    (hS : Differentiable ℂ S)
    (he : S =ᶠ[𝓝 0] fun ξ : ℂ => absoluteDet e (ξ • g.staticOp)) :
    S =ᶠ[𝓝 0] fun ξ : ℂ => absoluteDet f (ξ • g.staticOp) := by
  rw [g.staticDet_unique_entire e S hS he]
  exact (g.staticDet_germ f).symm

theorem static_full_resonance_operator_equivalence (ξ : ℂ) :
    (¬ IsUnit (1-ξ • g.staticOp)) ↔
      ∃ B : ℝ, ∀ x : ℝ, ‖g.staticFullPsi ξ x‖ ≤ B := by
  rw [g.staticPencil_unit_iff,not_ne_iff]
  exact g.staticFullResonance_iff ξ

theorem Hamiltonian_threshold_from_determinant (c : ℝ) :
    (∀ z : (g.Hamiltonian c).domain, 0 ≤ (⟪g.Hamiltonian c z,z.val⟫_ℂ).re) ↔
      ∀ s < c, g.staticMinorDet (s:ℂ) ≠ 0 := by
  rw [g.Hamiltonian_exact_threshold]
  constructor
  · intro hc s hs
    exact g.staticMinorDet_nonzero_before_threshold s (hs.trans_le hc)
  · intro h
    by_contra! hc
    exact h _ hc g.staticCritical_zero

end M15.Normalized.Generator

namespace M15.Normalized
open M15.Fredholm M15.Jost522.Fredholm
open M15.ClosedForm

theorem normalized_static_Jost_Pais (n : ℕ) (hn : 0 < n) {ι : Type*}
    (e : HilbertBasis ι ℂ (Ltwo (normalizedGenerator n).staticMassMeasure)) :
    ∃! F : ℂ → ℂ, Differentiable ℂ F ∧
      (F =ᶠ[𝓝 0] fun ξ : ℂ => absoluteDet e (ξ • (normalizedGenerator n).staticOp)) ∧
      ∀ ξ : ℂ, Tendsto ((normalizedGenerator n).staticY ξ) atTop (𝓝 (F ξ)) := by
  letI := normalized_staticMass_finite n hn
  let g := normalizedGenerator n
  refine ⟨g.staticMinorDet,⟨g.staticMinorDet_entire,(g.staticDet_germ e).symm,g.staticY_limit⟩,?_⟩
  intro F hF
  exact g.staticDet_unique_entire e F hF.1 hF.2.1

theorem normalized_static_full_resonance (n : ℕ) (hn : 0 < n) (ξ : ℂ) :
    letI := normalized_staticMass_finite n hn
    (¬ IsUnit (1-ξ • (normalizedGenerator n).staticOp)) ↔
      ∃ B : ℝ, ∀ x : ℝ, ‖(normalizedGenerator n).staticFullPsi ξ x‖ ≤ B := by
  letI := normalized_staticMass_finite n hn
  exact (normalizedGenerator n).static_full_resonance_operator_equivalence ξ

theorem normalized_Hamiltonian_determinant_threshold (n : ℕ) (hn : 0 < n) (c : ℝ) :
    (∀ z : ((normalizedGenerator n).Hamiltonian c).domain,
      0 ≤ (⟪(normalizedGenerator n).Hamiltonian c z,z.val⟫_ℂ).re) ↔
      ∀ s < c, (normalizedGenerator n).staticMinorDet (s:ℂ) ≠ 0 := by
  letI := normalized_staticMass_finite n hn
  exact (normalizedGenerator n).Hamiltonian_threshold_from_determinant c

end M15.Normalized
