import M16SymmetricPowerGenerators

/-! Schur classification for the explicit finite-degree infinitesimal
modules. Maps are represented on sequences and required to intertwine
on the source degree space only. Different degrees are separated by
their Casimir; equal degrees are classified by the highest weight and
the lowering chain. Connecting Haar-averaged group intertwiners to
these coefficient maps requires the differentiated group action. -/
noncomputable section
open M16SymmetricPowerGenerators
open scoped BigOperators

namespace M16InfinitesimalSchur

def Intertwines (n m : ℕ) (T : Seq →ₗ[ℂ] Seq) : Prop :=
  (∀ v ∈ degreeSpace n, weight m (T v) = T (weight n v)) ∧
  (∀ v ∈ degreeSpace n, raising (T v) = T (raising v)) ∧
  (∀ v ∈ degreeSpace n, lowering m (T v) = T (lowering n v))

theorem casimir_intertwines (n m : ℕ) (T : Seq →ₗ[ℂ] Seq)
    (hT : Intertwines n m T) (v : Seq) (hv : v ∈ degreeSpace n) :
    ((m:ℂ)*((m:ℂ)+2)) • T v =
      ((n:ℂ)*((n:ℂ)+2)) • T v := by
  calc
    _ = weight m (weight m (T v)) +
        (2:ℂ) • (raising (lowering m (T v))+lowering m (raising (T v))) :=
      (orbital_casimir m (T v)).symm
    _ = T (weight n (weight n v) +
        (2:ℂ) • (raising (lowering n v)+lowering n (raising v))) := by
      rw [hT.1 v hv,hT.1 _ (weight_preserves n v hv),
        hT.2.2 v hv,hT.2.1 _ (lowering_preserves n v hv),
        hT.2.1 v hv,hT.2.2 _ (raising_preserves n v hv)]
      simp
    _ = _ := by rw [orbital_casimir,map_smul]

theorem casimir_separates (n m : ℕ) (h : n ≠ m) :
    (m:ℂ)*((m:ℂ)+2) - (n:ℂ)*((n:ℂ)+2) ≠ 0 := by
  have he : (m:ℂ)*((m:ℂ)+2) - (n:ℂ)*((n:ℂ)+2) =
      ((m:ℂ)-(n:ℂ))*((m:ℂ)+(n:ℂ)+2) := by ring
  rw [he]
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    exact_mod_cast h.symm
  · have hr : (m:ℝ)+(n:ℝ)+2 ≠ 0 := by positivity
    exact_mod_cast hr

/-- Off-diagonal Schur result: all intertwiners between inequivalent
degree modules vanish on the source module. -/
theorem distinct_degree_zero (n m : ℕ) (T : Seq →ₗ[ℂ] Seq)
    (hT : Intertwines n m T) (hne : n ≠ m)
    (v : Seq) (hv : v ∈ degreeSpace n) : T v = 0 := by
  have hz : ((m:ℂ)*((m:ℂ)+2)-(n:ℂ)*((n:ℂ)+2)) • T v = 0 := by
    rw [sub_smul,casimir_intertwines n m T hT v hv,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (casimir_separates n m hne)

/-- The highest-weight eigenspace of H is the single monomial line. -/
theorem highest_weight_line (n : ℕ) (v : Seq)
    (h : weight n v = (n:ℂ) • v) : v = v 0 • monomial 0 := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [monomial,Pi.smul_apply,smul_eq_mul]
  · have hh := congrFun h j
    change ((n:ℂ)-2*(j:ℂ))*v j = (n:ℂ)*v j at hh
    have hz : (2*(j:ℂ))*v j = 0 := by
      calc
        _ = (n:ℂ)*v j - ((n:ℂ)-2*(j:ℂ))*v j := by ring
        _ = 0 := by rw [hh,sub_self]
    have hcast : (j:ℂ) ≠ 0 := by exact_mod_cast hj
    have hv : v j = 0 := (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (by norm_num) hcast)
    simp [hv,monomial,hj,Pi.smul_apply,smul_eq_mul]

theorem intertwiner_highest (n : ℕ) (T : Seq →ₗ[ℂ] Seq)
    (hT : Intertwines n n T) :
    T (monomial 0) = (T (monomial 0) 0) • monomial 0 := by
  apply highest_weight_line n
  rw [hT.1 _ (monomial_mem n 0 (Nat.zero_le n)),monomial_weight,map_smul]
  simp

theorem intertwiner_monomials (n : ℕ) (T : Seq →ₗ[ℂ] Seq)
    (hT : Intertwines n n T) :
    ∀ k ≤ n, T (monomial k) = (T (monomial 0) 0) • monomial k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact intertwiner_highest n T hT
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := by omega
    have h := hT.2.2 (monomial k) (monomial_mem n k hk')
    rw [ih hk',map_smul,monomial_lowering,map_smul,monomial_lowering,smul_smul] at h
    have he : ((n:ℂ)-(k:ℂ)) •
        (T (monomial (k+1)) - (T (monomial 0) 0) • monomial (k+1)) = 0 := by
      rw [smul_sub,smul_smul,← h, mul_comm ((n:ℂ)-(k:ℂ)) (T (monomial 0) 0),sub_self]
    have hcast : (n:ℂ) ≠ (k:ℂ) := by
      exact_mod_cast (show n ≠ k by omega)
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hcast))

/-- Diagonal Schur result: every endomorphism intertwining the three
generators acts by a scalar on the entire finite-degree module. -/
theorem same_degree_scalar (n : ℕ) (T : Seq →ₗ[ℂ] Seq)
    (hT : Intertwines n n T) :
    ∃ c : ℂ, ∀ v ∈ degreeSpace n, T v = c • v := by
  refine ⟨T (monomial 0) 0,?_⟩
  intro v hv
  conv_lhs => rw [degree_expansion n v hv]
  rw [map_sum]
  simp_rw [map_smul]
  have hsum : (∑ k ∈ Finset.range (n+1), v k • T (monomial k)) =
      ∑ k ∈ Finset.range (n+1), (T (monomial 0) 0) • (v k • monomial k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [intertwiner_monomials n T hT k (by
      have hh := Finset.mem_range.mp hk
      omega),smul_smul,smul_smul,mul_comm (v k)]
  rw [hsum,← Finset.smul_sum,← degree_expansion n v hv]

#print axioms casimir_intertwines
#print axioms casimir_separates
#print axioms distinct_degree_zero
#print axioms highest_weight_line
#print axioms intertwiner_highest
#print axioms intertwiner_monomials
#print axioms same_degree_scalar
end M16InfinitesimalSchur
