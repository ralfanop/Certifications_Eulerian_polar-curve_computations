import Mathlib
import Peters2024

/-! Peters et al. (2024), §5.6, p. 800.
A concrete quarter-turn of the round sphere, and its application to
the fixed-endpoint kernel and its Abel boundary. Covariance of the
chosen regularized geometric propagator is an explicit classical input
(e.g. from an invariant self-adjoint Hamiltonian and a unique continuous
kernel). Pointwise real-time boundary values are NOT asserted to exist.
This avoids a new proof of the spectral theorem or heat-kernel theory.
-/
namespace Peters2024
noncomputable section
open Metric Filter Topology

abbrev RoundAmbient := EuclideanSpace ℝ (Fin 3)

def roundBasis := EuclideanSpace.basisFun (Fin 3) ℝ

def roundAxis (i : Fin 3) : Sphere 2 :=
  ⟨roundBasis i, mem_sphere_zero_iff_norm.mpr (roundBasis.orthonormal.1 i)⟩

/-- The quarter-turn (x,y,z) ↦ (-y,x,z), represented as an exact
linear isometry: exchange the first two axes and negate the first. -/
def roundQuarterTurn : RoundAmbient ≃ₗᵢ[ℝ] RoundAmbient :=
  (roundBasis.equiv roundBasis (Equiv.swap 0 1)).trans
    (LinearIsometryEquiv.piLpCongrRight 2
      (fun i : Fin 3 => if i = 0 then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
        else LinearIsometryEquiv.refl ℝ ℝ))

def roundQuarterTurnSphere (p : Sphere 2) : Sphere 2 :=
  ⟨roundQuarterTurn p.val, mem_sphere_zero_iff_norm.mpr
    ((roundQuarterTurn.norm_map p.val).trans (mem_sphere_zero_iff_norm.mp p.property))⟩

/-- The precise endpoint transformation needed for the article. -/
theorem roundQuarterTurn_initial :
    roundQuarterTurnSphere (roundAxis 0) = roundAxis 1 := by
  apply Subtype.ext
  change roundQuarterTurn (roundBasis 0) = roundBasis 1
  unfold roundQuarterTurn
  rw [LinearIsometryEquiv.trans_apply, OrthonormalBasis.equiv_apply_basis]
  have hswap : Equiv.swap (0 : Fin 3) 1 0 = 1 := Equiv.swap_apply_left _ _
  rw [hswap]
  simp only [roundBasis, EuclideanSpace.basisFun_apply, ← EuclideanSpace.toLp_single,
    LinearIsometryEquiv.piLpCongrRight_single,
    if_neg (by decide : (1 : Fin 3) ≠ 0), LinearIsometryEquiv.refl_apply]

theorem roundQuarterTurn_intermediate :
    roundQuarterTurnSphere (roundAxis 2) = roundAxis 2 := by
  apply Subtype.ext
  change roundQuarterTurn (roundBasis 2) = roundBasis 2
  unfold roundQuarterTurn
  rw [LinearIsometryEquiv.trans_apply, OrthonormalBasis.equiv_apply_basis]
  have hswap : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [hswap]
  simp only [roundBasis, EuclideanSpace.basisFun_apply, ← EuclideanSpace.toLp_single,
    LinearIsometryEquiv.piLpCongrRight_single,
    if_neg (by decide : (2 : Fin 3) ≠ 0), LinearIsometryEquiv.refl_apply]

/-- §5.6: rotational covariance, rather than an assumed radial formula,
is sufficient for the particular distinct initial points and common
intermediate point. No classical rotational covariance theorem is reproved. -/
theorem thm_5_6_quarterTurn_kernel
    (K : Sphere 2 → Sphere 2 → ℂ)
    (hcov : ∀ b a, K (roundQuarterTurnSphere b) (roundQuarterTurnSphere a) = K b a) :
    K (roundAxis 2) (roundAxis 0) = K (roundAxis 2) (roundAxis 1) := by
  have h := hcov (roundAxis 2) (roundAxis 0)
  rw [roundQuarterTurn_intermediate, roundQuarterTurn_initial] at h
  exact h.symm

/-- The same equality persists at any existing pointwise Abel boundary.
Strong L² convergence alone is NOT a hypothesis sufficient to obtain it. -/
theorem thm_5_6_quarterTurn_abel_boundary {D : Type*} (l : Filter D) [l.NeBot]
    (Kε : D → Sphere 2 → Sphere 2 → ℂ) (K : Sphere 2 → Sphere 2 → ℂ)
    (hcov : ∀ d b a, Kε d (roundQuarterTurnSphere b) (roundQuarterTurnSphere a) = Kε d b a)
    (h0 : Tendsto (fun d => Kε d (roundAxis 2) (roundAxis 0)) l
      (𝓝 (K (roundAxis 2) (roundAxis 0))))
    (h1 : Tendsto (fun d => Kε d (roundAxis 2) (roundAxis 1)) l
      (𝓝 (K (roundAxis 2) (roundAxis 1)))) :
    K (roundAxis 2) (roundAxis 0) = K (roundAxis 2) (roundAxis 1) := by
  have heq : (fun d => Kε d (roundAxis 2) (roundAxis 0)) =
      (fun d => Kε d (roundAxis 2) (roundAxis 1)) :=
    funext fun d => thm_5_6_quarterTurn_kernel (Kε d) (hcov d)
  rw [← heq] at h1
  exact tendsto_nhds_unique h0 h1

end
end Peters2024

#print axioms Peters2024.roundQuarterTurn_initial
#print axioms Peters2024.roundQuarterTurn_intermediate
#print axioms Peters2024.thm_5_6_quarterTurn_kernel
#print axioms Peters2024.thm_5_6_quarterTurn_abel_boundary
