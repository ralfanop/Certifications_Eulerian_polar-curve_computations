import SpecialImaginaryPoint.EulerianJacobiSpectral
import Mathlib.Tactic

/-! Explicit normalization and complete finite resolution of the identity.
The proof is finite trigonometric telescoping, without a spectral theorem
or an assumed orthonormal basis. -/
namespace M14.EulerianSpin
noncomputable section
open Matrix
open scoped BigOperators

theorem sine_cos_telescoping (t : ℝ) (n : ℕ) :
    2*Real.sin t*(∑ j ∈ Finset.range n, Real.cos (2*((j:ℝ)+1)*t)) =
      Real.sin ((2*(n:ℝ)+1)*t)-Real.sin t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    have h : Real.sin ((2*((n:ℝ)+1)+1)*t) -
        Real.sin ((2*(n:ℝ)+1)*t) =
          2*Real.sin t*Real.cos (2*((n:ℝ)+1)*t) := by
      rw [show (2*((n:ℝ)+1)+1)*t=2*((n:ℝ)+1)*t+t by ring,
          show (2*(n:ℝ)+1)*t=2*((n:ℝ)+1)*t-t by ring,
          Real.sin_add,Real.sin_sub]
      ring
    linarith

theorem jacobi_double_boundary (N : ℕ) (k : Fin N) :
    Real.sin ((2*(N:ℝ)+1)*jacobiAngle N k) = -Real.sin (jacobiAngle N k) := by
  let t := jacobiAngle N k
  have h : ((N:ℝ)+1)*t = ((k.val+1:ℕ):ℝ)*Real.pi := by
    unfold t jacobiAngle
    push_cast
    field_simp <;> ring
  have he : (2*(N:ℝ)+1)*t = (((2*(k.val+1):ℕ):ℝ)*Real.pi)-t := by
    push_cast
    push_cast at h
    linarith
  change Real.sin ((2*(N:ℝ)+1)*t) = -Real.sin t
  rw [he,Real.sin_nat_mul_pi_sub,pow_mul]
  norm_num

theorem jacobi_cos_sum (N : ℕ) (k : Fin N) :
    (∑ j ∈ Finset.range N, Real.cos (2*((j:ℝ)+1)*jacobiAngle N k)) = -1 := by
  have h := sine_cos_telescoping (jacobiAngle N k) N
  rw [jacobi_double_boundary] at h
  have hr := jacobiAngle_range N k
  have hp := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have he : 2*Real.sin (jacobiAngle N k)*
      ((∑ j ∈ Finset.range N, Real.cos (2*((j:ℝ)+1)*jacobiAngle N k))+1)=0 := by
    linarith
  have hn : 2*Real.sin (jacobiAngle N k) ≠ 0 := by positivity
  have hh := (mul_eq_zero.mp he).resolve_left hn
  linarith

theorem jacobiSine_norm_sq (N : ℕ) (k : Fin N) :
    jacobiSine N k ⬝ᵥ jacobiSine N k = ((N:ℝ)+1)/2 := by
  let t := jacobiAngle N k
  unfold dotProduct jacobiSine
  have he : (∑ j : Fin N, Real.sin (((j.val:ℝ)+1)*t)*Real.sin (((j.val:ℝ)+1)*t)) =
      ∑ j ∈ Finset.range N, Real.sin (((j:ℝ)+1)*t)^2 := by
    simp only [← pow_two]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.sin (((j:ℝ)+1)*t)^2) N
  change (∑ j : Fin N, Real.sin (((j.val:ℝ)+1)*t)*Real.sin (((j.val:ℝ)+1)*t)) = _
  rw [he]
  have hh : ∀ j : ℕ, Real.sin (((j:ℝ)+1)*t)^2 =
      (1-Real.cos (2*((j:ℝ)+1)*t))/2 := by
    intro j
    rw [show 2*((j:ℝ)+1)*t=2*(((j:ℝ)+1)*t) by ring,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (((j:ℝ)+1)*t)]
  simp_rw [hh]
  rw [← Finset.sum_div,Finset.sum_sub_distrib]
  change ((∑ _j ∈ Finset.range N, (1:ℝ))-
    (∑ j ∈ Finset.range N, Real.cos (2*((j:ℝ)+1)*jacobiAngle N k)))/2 = _
  rw [jacobi_cos_sum]
  simp <;> ring

theorem jacobiSine_index_symmetric (N : ℕ) (i k : Fin N) :
    jacobiSine N k i = jacobiSine N i k := by
  unfold jacobiSine jacobiAngle
  congr 1
  ring

def normalizedJacobiSine (N : ℕ) (k i : Fin N) : ℝ :=
  Real.sqrt (2/((N:ℝ)+1))*jacobiSine N k i

theorem normalizedJacobi_dot (N : ℕ) (k l : Fin N) :
    normalizedJacobiSine N k ⬝ᵥ normalizedJacobiSine N l =
      if k=l then 1 else 0 := by
  classical
  let a := Real.sqrt (2/((N:ℝ)+1))
  have h : normalizedJacobiSine N k ⬝ᵥ normalizedJacobiSine N l =
      a^2*(jacobiSine N k ⬝ᵥ jacobiSine N l) := by
    unfold dotProduct normalizedJacobiSine
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring
  rw [h]
  by_cases hk : k=l
  · subst l
    rw [if_pos rfl,jacobiSine_norm_sq]
    dsimp [a]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  · rw [if_neg hk,jacobiSine_orthogonal N k l hk,mul_zero]

theorem normalizedJacobi_symmetric (N : ℕ) (i k : Fin N) :
    normalizedJacobiSine N k i = normalizedJacobiSine N i k := by
  unfold normalizedJacobiSine
  rw [jacobiSine_index_symmetric]

theorem normalizedJacobi_resolution (N : ℕ) (i j : Fin N) :
    (∑ k : Fin N, normalizedJacobiSine N k i*normalizedJacobiSine N k j) =
      if i=j then 1 else 0 := by
  calc
    _ = ∑ k : Fin N, normalizedJacobiSine N i k*normalizedJacobiSine N j k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [normalizedJacobi_symmetric N i k,normalizedJacobi_symmetric N j k]
    _ = _ := normalizedJacobi_dot N i j

theorem normalizedJacobi_eigenvector (N : ℕ) (k : Fin N) :
    finiteJacobi N *ᵥ normalizedJacobiSine N k =
      Real.cos (jacobiAngle N k) • normalizedJacobiSine N k := by
  have he : normalizedJacobiSine N k =
      Real.sqrt (2/((N:ℝ)+1)) • jacobiSine N k := rfl
  rw [he,Matrix.mulVec_smul,finiteJacobi_eigenvector,smul_smul,smul_smul,mul_comm]

theorem normalizedJacobi_weight (N : ℕ) (k : Fin N) (h : 0 < N) :
    normalizedJacobiSine N k ⟨0,h⟩^2 =
      (2/((N:ℝ)+1))*Real.sin (jacobiAngle N k)^2 := by
  unfold normalizedJacobiSine jacobiSine
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simp

theorem jacobi_weights_sum (N : ℕ) (h : 0 < N) :
    (∑ k : Fin N, (2/((N:ℝ)+1))*Real.sin (jacobiAngle N k)^2) = 1 := by
  let i : Fin N := ⟨0,h⟩
  have hh := normalizedJacobi_resolution N i i
  rw [if_pos rfl] at hh
  change (∑ k : Fin N, normalizedJacobiSine N k ⟨0,h⟩*normalizedJacobiSine N k ⟨0,h⟩) = 1 at hh
  simp_rw [← pow_two,normalizedJacobi_weight N _ h] at hh
  exact hh

#print axioms sine_cos_telescoping
#print axioms jacobi_double_boundary
#print axioms jacobi_cos_sum
#print axioms jacobiSine_norm_sq
#print axioms jacobiSine_index_symmetric
#print axioms normalizedJacobi_dot
#print axioms normalizedJacobi_symmetric
#print axioms normalizedJacobi_resolution
#print axioms normalizedJacobi_eigenvector
#print axioms normalizedJacobi_weight
#print axioms jacobi_weights_sum
end
end M14.EulerianSpin
