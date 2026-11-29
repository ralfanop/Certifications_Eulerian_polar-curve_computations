import M16KreinGeometricRealization

/-! Given an independently obtained orthonormal geometric eigenfamily,
this constructs the closed graph from its finite-mode core and constructs
the compact inverse. The eigenfamily and identification with the
differential core on S³ are not assumptions hidden in a typeclass:
they remain explicit geometric obligations. -/

noncomputable section
open scoped BigOperators
open Filter Topology
open M16KreinGraphGap M16KreinGeometricRealization
open Manuscript16.V166L2SpectralInverse
open Manuscript16.DiracMaxwellCoefficientModel20261124

namespace M16SpectralClosureCompact

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def spectralPair (b : HilbertBasis ι ℂ E) :
    E × E →ₗ[ℂ] L2 ι × L2 ι where
  toFun p := (b.repr p.1,b.repr p.2)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

def spectralGraph (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) :
    Submodule ℂ (E × E) :=
  (multOp (fun j => (lam j : ℂ))).graph.comap (spectralPair b)

theorem mem_spectralGraph (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (x y : E) :
    (x,y) ∈ spectralGraph b lam ↔
      ∀ j, b.repr y j = (lam j : ℂ) * b.repr x j := by
  change (b.repr x,b.repr y) ∈ (multOp (fun j => (lam j : ℂ))).graph ↔ _
  exact mem_graph_multOp_iff _ _

theorem spectralGraph_closed (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) :
    IsClosed (spectralGraph b lam : Set (E × E)) := by
  have h : (spectralGraph b lam : Set (E × E)) =
      (fun p : E × E => (b.repr p.1,b.repr p.2)) ⁻¹'
        ((multOp (fun j => (lam j : ℂ))).graph : Set (L2 ι × L2 ι)) := rfl
  rw [h]
  have hc : IsClosed ((multOp (fun j => (lam j : ℂ))).graph : Set (L2 ι × L2 ι)) :=
    multOp_isClosed _
  exact hc.preimage ((b.repr.continuous.comp continuous_fst).prodMk
    (b.repr.continuous.comp continuous_snd))

theorem spectralGraph_singleValued (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (x y z : E) (hy : (x,y) ∈ spectralGraph b lam)
    (hz : (x,z) ∈ spectralGraph b lam) : y = z := by
  apply b.repr.injective
  apply lp.ext
  funext j
  exact ((mem_spectralGraph b lam x y).mp hy j).trans
    (((mem_spectralGraph b lam x z).mp hz j).symm)

theorem spectralGraph_domain (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (x : E) :
    (∃ y, (x,y) ∈ spectralGraph b lam) ↔
      Memℓp (fun j => (lam j : ℂ) * b.repr x j) 2 := by
  constructor
  · rintro ⟨y,hy⟩
    have h : (fun j => (lam j : ℂ) * b.repr x j) = (b.repr y : ι → ℂ) :=
      funext fun j => ((mem_spectralGraph b lam x y).mp hy j).symm
    rw [h]
    exact lp.memℓp _
  · intro h
    let v : L2 ι := ⟨fun j => (lam j : ℂ) * b.repr x j,h⟩
    refine ⟨b.repr.symm v,(mem_spectralGraph b lam _ _).mpr ?_⟩
    intro j
    rw [b.repr.apply_symm_apply]

/-- Finite truncations of both coordinates converge in the graph topology.
This is the graph-core approximation, stronger than density in E. -/
theorem graph_finite_truncations (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (x y : E) (h : (x,y) ∈ spectralGraph b lam) :
    Tendsto (fun s : Finset ι =>
      ((∑ j ∈ s, b.repr x j • b j),
       (∑ j ∈ s, ((lam j : ℂ) * b.repr x j) • b j))) atTop (𝓝 (x,y)) := by
  have hh := (mem_spectralGraph b lam x y).mp h
  have hx := b.hasSum_repr x
  have hy := b.hasSum_repr y
  change Tendsto (fun s : Finset ι => ∑ j ∈ s, b.repr x j • b j) atTop (𝓝 x) at hx
  change Tendsto (fun s : Finset ι => ∑ j ∈ s, b.repr y j • b j) atTop (𝓝 y) at hy
  simp_rw [← hh]
  exact hx.prodMk_nhds hy

/-- Compact inverse constructed by finite-rank approximation of its diagonal
and then conjugation with the Hilbert basis. No compact inverse is assumed. -/
theorem compact_spectral_inverse (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (g : ℝ) (hg : 0 < g) (hl : ∀ j, g ≤ |lam j|)
    (hfin : ∀ ε : ℝ, 0 < ε → {j | ε < ‖(lam j : ℂ)⁻¹‖}.Finite) :
    ∃ R : E →L[ℂ] E,
      GraphResolvent (spectralGraph b lam : Set (E × E)) 0 R ∧
      IsCompactOperator R ∧ ‖R‖ ≤ 1/g := by
  let w : ι → ℂ := fun j => (lam j : ℂ)⁻¹
  have hne (j : ι) : (lam j : ℂ) ≠ 0 := by
    intro h
    have hh : lam j = 0 := by exact_mod_cast h
    have hj := hl j
    rw [hh,abs_zero] at hj
    linarith
  have hw (j : ι) : ‖w j‖ ≤ 1/g := by
    change ‖(lam j : ℂ)⁻¹‖ ≤ 1/g
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,← one_div]
    exact one_div_le_one_div_of_le hg (hl j)
  let A := diagonal w (1/g) (by positivity) hw
  let R : E →L[ℂ] E :=
    b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
      (A.comp b.repr.toLinearIsometry.toContinuousLinearMap)
  have hc : IsCompactOperator A :=
    diagonal_isCompactOperator w (1/g) (by positivity) hw hfin
  refine ⟨R,?_,?_,?_⟩
  · intro x f
    simp only [zero_smul,add_zero,SetLike.mem_coe]
    rw [mem_spectralGraph]
    constructor
    · intro h
      apply b.repr.injective
      change b.repr x = b.repr (b.repr.symm (A (b.repr f)))
      rw [b.repr.apply_symm_apply]
      apply lp.ext
      funext j
      rw [diagonal_apply,h j]
      dsimp [w]
      rw [← mul_assoc,inv_mul_cancel₀ (hne j),one_mul]
    · intro h j
      have hh : b.repr x = A (b.repr f) := by
        rw [h]
        exact b.repr.apply_symm_apply _
      rw [hh,diagonal_apply]
      dsimp [w]
      rw [← mul_assoc,mul_inv_cancel₀ (hne j),one_mul]
  · exact (hc.comp_clm b.repr.toLinearIsometry.toContinuousLinearMap).clm_comp
      b.repr.symm.toLinearIsometry.toContinuousLinearMap
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖b.repr.symm (A (b.repr x))‖ ≤ (1/g)*‖x‖
    rw [b.repr.symm.norm_map]
    calc
      _ ≤ ‖A‖*‖b.repr x‖ := A.le_opNorm _
      _ ≤ _ := by
        rw [b.repr.norm_map]
        exact mul_le_mul_of_nonneg_right (diagonal_norm_le _ _ _ _) (norm_nonneg _)

theorem dirac_inverse_finite (ε : ℝ) (hε : 0 < ε) :
    {j : DiracIndex | ε < ‖(diracEigen j : ℂ)⁻¹‖}.Finite := by
  apply (dirac_finite ε hε).subset
  intro j hj
  change ε < ‖(diracEigen j : ℂ)⁻¹‖ at hj
  change ε < |diracWeight j|
  rw [diracWeight_eq_inv,abs_inv]
  simpa only [norm_inv,Complex.norm_real,Real.norm_eq_abs] using hj

theorem hodge_inverse_finite (ε : ℝ) (hε : 0 < ε) :
    {j : HodgeIndex | ε < ‖(hodgeEigen j : ℂ)⁻¹‖}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  apply (hodge_finite_levels N).subset
  intro j hj
  change ε < ‖(hodgeEigen j : ℂ)⁻¹‖ at hj
  have hp : 0 < hodgeEigen j := lt_of_lt_of_le (by norm_num) (hodgeEigen_lower j)
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hj
  have hh := mul_lt_mul_of_pos_right hj hp
  rw [inv_mul_cancel₀ hp.ne'] at hh
  have hbound : hodgeEigen j < 1/ε :=
    (lt_div_iff₀ hε).mpr (by simpa [mul_comm] using hh)
  have hn : (j.1 : ℝ) ≤ hodgeEigen j := by
    unfold hodgeEigen
    nlinarith [Nat.cast_nonneg (α := ℝ) j.1]
  change j.1 < N
  exact_mod_cast (lt_of_le_of_lt hn (lt_trans hbound hN))

/-- These applications require a Hilbert basis of actual geometric modes.
They construct inverses on that Hilbert space, rather than merely on lp. -/
theorem hodge_compact_inverse (b : HilbertBasis HodgeIndex ℂ E) :
    ∃ R : E →L[ℂ] E,
      GraphResolvent (spectralGraph b hodgeEigen : Set (E × E)) 0 R ∧
      IsCompactOperator R ∧ ‖R‖ ≤ 1/4 := by
  apply compact_spectral_inverse b hodgeEigen 4 (by norm_num) ?_ hodge_inverse_finite
  intro j
  rw [abs_of_nonneg (le_trans (by norm_num) (hodgeEigen_lower j))]
  exact hodgeEigen_lower j

theorem dirac_compact_inverse (b : HilbertBasis DiracIndex ℂ E) :
    ∃ R : E →L[ℂ] E,
      GraphResolvent (spectralGraph b diracEigen : Set (E × E)) 0 R ∧
      IsCompactOperator R ∧ ‖R‖ ≤ 2/3 := by
  have h := compact_spectral_inverse b diracEigen (3/2) (by norm_num)
    diracEigen_lower dirac_inverse_finite
  simpa only [show (1:ℝ)/(3/2) = 2/3 by norm_num] using h

#print axioms spectralPair
#print axioms spectralGraph
#print axioms mem_spectralGraph
#print axioms spectralGraph_closed
#print axioms spectralGraph_singleValued
#print axioms spectralGraph_domain
#print axioms graph_finite_truncations
#print axioms compact_spectral_inverse
#print axioms dirac_inverse_finite
#print axioms hodge_inverse_finite
#print axioms hodge_compact_inverse
#print axioms dirac_compact_inverse

/-- An eigengraph vector has no coefficients outside its spectral level. -/
theorem eigengraph_support (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (x : E) (μ : ℝ) (h : (x,(μ : ℂ) • x) ∈ spectralGraph b lam)
    (j : ι) (hj : lam j ≠ μ) : b.repr x j = 0 := by
  have hh := (mem_spectralGraph b lam _ _).mp h j
  have he : (μ : ℂ) * b.repr x j = (lam j : ℂ) * b.repr x j := by
    have hm : b.repr ((μ : ℂ) • x) = (μ : ℂ) • b.repr x := map_smul b.repr _ _
    rw [hm] at hh
    exact hh
  have hz : ((μ : ℂ) - (lam j : ℂ)) * b.repr x j = 0 := by
    rw [sub_mul,he,sub_self]
  refine (mul_eq_zero.mp hz).resolve_left ?_
  intro h0
  have h1 : (μ : ℂ) = (lam j : ℂ) := sub_eq_zero.mp h0
  exact hj (by exact_mod_cast h1.symm)

theorem hodge_level_injective (i j : HodgeIndex) :
    hodgeEigen i = hodgeEigen j ↔ i.1 = j.1 := by
  constructor
  · intro h
    unfold hodgeEigen at h
    have hi : 0 ≤ (i.1 : ℝ) + 2 := by positivity
    have hj : 0 ≤ (j.1 : ℝ) + 2 := by positivity
    have he := (sq_eq_sq₀ hi hj).mp h
    have hh : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact_mod_cast hh
  · intro h
    simp [hodgeEigen,h]

def hodge_level_card_equiv (n : ℕ) :
    {j : HodgeIndex // j.1 = n} ≃ Fin (2*((n+2)^2-1)) where
  toFun j := j.property ▸ j.val.2
  invFun k := ⟨⟨n,k⟩,rfl⟩
  left_inv j := by
    rcases j with ⟨⟨m,k⟩,h⟩
    change m = n at h
    subst m
    rfl
  right_inv k := rfl

def dirac_level_card_equiv (n : ℕ) (s : Bool) :
    {j : DiracIndex // j.1 = n ∧ j.2.1 = s} ≃ Fin ((n+1)*(n+2)) where
  toFun j := j.property.1 ▸ j.val.2.2
  invFun k := ⟨⟨n,s,k⟩,rfl,rfl⟩
  left_inv j := by
    rcases j with ⟨⟨m,t,k⟩,hm,ht⟩
    change m = n at hm
    change t = s at ht
    subst m
    subst t
    rfl
  right_inv k := rfl

#print axioms eigengraph_support
#print axioms hodge_level_injective
#print axioms hodge_level_card_equiv
#print axioms dirac_level_card_equiv

end M16SpectralClosureCompact
