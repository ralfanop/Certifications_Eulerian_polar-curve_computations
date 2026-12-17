import M16GeometricMultiplier

/-! M16 geometric heat bridge. The classical spectral theorem for the
round coclosed Hodge operator supplies a real orthonormal eigenfamily,
and the classical heat regularity theorem supplies its L²-to-L∞ bound.
We do not reprove those theorems. The exact heat multiplier, its real
restriction, compactness, and its use with the constructed background
map are derived here. Classical geometric inputs remain explicit. -/
noncomputable section
open M16KreinGraphGap M16KreinDomains M16KreinSpectralGraphClosure
open M16SpectralClosureCompact M16KreinGeometricRealization
open M16ComplexHilbert M16ComplexHilbert.Complexification
open M16ComplexificationDensityCompact M16GeometricMultiplier M16SmoothedCurrentBridge
open Manuscript16.V166L2SpectralInverse
open Manuscript16.DiracMaxwellCoefficientModel20261124
open MeasureTheory
open scoped ENNReal BigOperators

namespace M16GeometricHeat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

abbrev CE := Complexification E

/-- Transport the already certified diagonal heat to the geometric
Hilbert space through the supplied classical eigenbasis. -/
def geometricHeat (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (t : ℝ) (ht : 0 ≤ t) : Complexification E →L[ℂ] Complexification E :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((heat t ht).comp b.repr.toLinearIsometry.toContinuousLinearMap)

theorem geometricHeat_coeff (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (t : ℝ) (ht : 0 ≤ t) (x : Complexification E) (j : HodgeIndex) :
    b.repr (geometricHeat b t ht x) j = heatSymbol t j * b.repr x j := by
  change b.repr (b.repr.symm (heat t ht (b.repr x))) j = _
  rw [b.repr.apply_symm_apply]
  exact diagonal_apply _ _ _ _ _ _

theorem geometricHeat_compact (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (t : ℝ) (ht : 0 < t) : IsCompactOperator (geometricHeat b t ht.le) :=
  ((heat_compact t ht).comp_clm b.repr.toLinearIsometry.toContinuousLinearMap).clm_comp
    b.repr.symm.toLinearIsometry.toContinuousLinearMap

theorem geometricHeat_norm (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (t : ℝ) (ht : 0 ≤ t) : ‖geometricHeat b t ht‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖b.repr.symm (heat t ht (b.repr x))‖ ≤ _
  rw [b.repr.symm.norm_map,one_mul]
  calc
    _ ≤ ‖heat t ht‖ * ‖b.repr x‖ := (heat t ht).le_opNorm _
    _ ≤ _ := by
      rw [b.repr.norm_map]
      have h : ‖heat t ht‖ ≤ 1 := diagonal_norm_le _ _ _ _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg x)

theorem geometricHeat_symmetric (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (t : ℝ) (ht : 0 ≤ t) (x y : Complexification E) :
    inner ℂ (geometricHeat b t ht x) y = inner ℂ x (geometricHeat b t ht y) := by
  rw [← b.repr.inner_map_map (geometricHeat b t ht x) y,
    ← b.repr.inner_map_map x (geometricHeat b t ht y),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  rw [geometricHeat_coeff,geometricHeat_coeff,RCLike.inner_apply,RCLike.inner_apply]
  simp only [heatSymbol,map_mul,Complex.conj_ofReal] <;> ring

/-- The actual closed differential graph is determined by its
classical complete orthonormal eigenfamily. The graph theorem is reused. -/
theorem geometric_hodge_graph
    (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (G : Submodule ℂ (Complexification E × Complexification E))
    (hc : IsClosed (G : Set (Complexification E × Complexification E)))
    (he : ∀ j, (b j,(hodgeEigen j : ℂ) • b j) ∈ G)
    (hs : ∀ p q : Complexification E × Complexification E, p ∈ G → q ∈ G →
      inner ℂ p.1 q.2 = inner ℂ p.2 q.1) :
    G = spectralGraph b hodgeEigen := by
  ext p
  exact (closed_symmetric_eigenbasis_graph b hodgeEigen G hc he hs p.1 p.2).trans
    (mem_spectralGraph b hodgeEigen p.1 p.2).symm

/-- Uniqueness identifies the transported heat with any classical
functional-calculus realization: symmetry and its action on the
geometric modes suffice. -/
theorem geometricHeat_identification
    (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (t : ℝ) (ht : 0 ≤ t) (T : Complexification E →L[ℂ] Complexification E)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (he : ∀ j, T (b j) = heatSymbol t j • b j) :
    T = geometricHeat b t ht := by
  apply ContinuousLinearMap.ext
  intro x
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [geometricHeat_coeff,b.repr_apply_apply,← hs,he,inner_smul_left]
  simp only [heatSymbol,Complex.conj_ofReal,b.repr_apply_apply]

/-- Coordinates in a real eigenbasis are real on the real subspace. -/
theorem repr_ofReal (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (v : HodgeIndex → E) (hb : ∀ j, b j = ofReal (v j))
    (x : E) (j : HodgeIndex) :
    b.repr (ofReal x) j = (inner ℝ (v j) x : ℂ) := by
  rw [b.repr_apply_apply,hb j]
  apply Complex.ext <;> simp [inner_re,inner_im]

theorem real_heat_preserved
    (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (v : HodgeIndex → E) (hb : ∀ j, b j = ofReal (v j))
    (t : ℝ) (ht : 0 ≤ t) (x : E) :
    ofReal (geometricHeat b t ht (ofReal x)).1 =
      geometricHeat b t ht (ofReal x) := by
  let y := geometricHeat b t ht (ofReal x)
  change ofReal y.1 = y
  apply b.repr.injective
  apply lp.ext
  funext j
  have hy : (b.repr y j).im = 0 := by
    change (b.repr (geometricHeat b t ht (ofReal x)) j).im = 0
    rw [geometricHeat_coeff,repr_ofReal b v hb]
    simp only [heatSymbol,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero]
  apply Complex.ext
  · rw [repr_ofReal b v hb,b.repr_apply_apply,hb j]
    simp [inner_re]
  · rw [repr_ofReal b v hb,hy]
    simp

/-- Bounded real heat on the transverse real Hilbert space. -/
def realHeat (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (t : ℝ) (ht : 0 ≤ t) : E →L[ℝ] E :=
  fstL.comp (((geometricHeat b t ht).restrictScalars ℝ).comp
    ofRealLi.toContinuousLinearMap)

theorem realHeat_embeds
    (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (v : HodgeIndex → E) (hb : ∀ j, b j = ofReal (v j))
    (t : ℝ) (ht : 0 ≤ t) (x : E) :
    ofReal (realHeat b t ht x) = geometricHeat b t ht (ofReal x) :=
  real_heat_preserved b v hb t ht x

theorem realHeat_compact (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (t : ℝ) (ht : 0 < t) : IsCompactOperator (realHeat b t ht.le) := by
  exact ((geometricHeat_compact b t ht).comp_clm
    (ofRealLi.toContinuousLinearMap : E →L[ℝ] Complexification E)).clm_comp
    (fstL : Complexification E →L[ℝ] E)

theorem realHeat_selfadjoint
    (b : HilbertBasis HodgeIndex ℂ (Complexification E))
    (v : HodgeIndex → E) (hb : ∀ j, b j = ofReal (v j))
    (t : ℝ) (ht : 0 ≤ t) :
    ContinuousLinearMap.adjoint (realHeat b t ht) = realHeat b t ht := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h := congrArg Complex.re (geometricHeat_symmetric b t ht (ofReal x) (ofReal y))
  rw [← realHeat_embeds b v hb t ht x,← realHeat_embeds b v hb t ht y] at h
  simpa [inner_re] using h

/-- Restrict the constructed L² multiplier to the specified transverse
submodule (the classical coclosed space). -/
def transverseMultiplier (μ : Measure RoundSphere) (T : Submodule ℝ (FormL2 μ))
    (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) : T →L[ℝ] SpinL2 μ :=
  (backgroundMap μ ψ C hC hb).comp T.subtypeL

/-- The heat smoothing estimate in the actual transverse L² space
implies (147), not merely an assumed bound on an abstract M. -/
theorem concrete_smoothed_bound (μ : Measure RoundSphere)
    (T : Submodule ℝ (FormL2 μ)) [CompleteSpace T]
    (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C)
    (H : T →L[ℝ] T) (e K : ℝ) (hK : 0 ≤ K)
    (hheat : ∀ a : T, ∀ᵐ x ∂μ, ‖((H a : T) : FormL2 μ) x‖ ≤ K*‖a‖) :
    ‖couplingYC (transverseMultiplier μ T ψ C hC hb) H e‖ ≤ |e| * K * ‖ψ‖ := by
  apply coupling_background_bound _ _ e K ‖ψ‖ hK (norm_nonneg _)
  intro a
  change ‖backgroundMap μ ψ C hC hb ((H a : T) : FormL2 μ)‖ ≤ _
  calc
    _ ≤ (K*‖a‖)*‖ψ‖ := backgroundMap_heat_bound μ ψ C hC hb _ _ (hheat a)
    _ = _ := by ring

/-- Specialize the compact and adjoint-compatible coupling to the
constructed multiplier and actual transported heat. The classical
real transverse basis and heat smoothing estimate are explicit. -/
theorem concrete_geometric_couplings (μ : Measure RoundSphere)
    (T : Submodule ℝ (FormL2 μ)) [CompleteSpace T]
    (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C)
    (b : HilbertBasis HodgeIndex ℂ (Complexification T))
    (v : HodgeIndex → T) (hv : ∀ j, b j = ofReal (v j))
    (t : ℝ) (ht : 0 < t) (e K : ℝ) (hK : 0 ≤ K)
    (hheat : ∀ a : T, ∀ᵐ x ∂μ,
      ‖((realHeat b t ht.le a : T) : FormL2 μ) x‖ ≤ K*‖a‖) :
    let M := transverseMultiplier μ T ψ C hC hb
    let H := realHeat b t ht.le
    couplingXC M H e = (-2:ℂ) • ContinuousLinearMap.adjoint (couplingYC M H e) ∧
    IsCompactOperator (couplingXC M H e : Complexification (SpinL2 μ) → Complexification T) ∧
    IsCompactOperator (couplingYC M H e : Complexification T → Complexification (SpinL2 μ)) ∧
    ‖couplingYC M H e‖ ≤ |e| * K * ‖ψ‖ := by
  dsimp only
  have hh := realHeat_selfadjoint b v hv t ht.le
  obtain ⟨hx,hy⟩ := coupling_complex_compact
    (transverseMultiplier μ T ψ C hC hb) (realHeat b t ht.le) e
    (realHeat_compact b t ht)
  exact ⟨coupling_complex_adjoint _ _ e hh,hx,hy,
    concrete_smoothed_bound μ T ψ C hC hb _ e K hK hheat⟩

#print axioms geometricHeat_coeff
#print axioms geometricHeat_compact
#print axioms geometricHeat_norm
#print axioms geometricHeat_symmetric
#print axioms geometric_hodge_graph
#print axioms geometricHeat_identification
#print axioms repr_ofReal
#print axioms real_heat_preserved
#print axioms realHeat_embeds
#print axioms realHeat_compact
#print axioms realHeat_selfadjoint
#print axioms transverseMultiplier
#print axioms concrete_smoothed_bound
#print axioms concrete_geometric_couplings
end M16GeometricHeat
