import SpecialImaginaryPoint.EulerianJacobiNormalization
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! The finite spectral resolvent is an actual two-sided inverse of the
positive shifted square of the Jacobi matrix. No invertibility hypothesis,
spectral decomposition premise or formal inverse placeholder. -/
namespace M14.EulerianSpin
noncomputable section
open Matrix
open scoped BigOperators

def jacobiShift (N : ℕ) (s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1+s • (finiteJacobi N*finiteJacobi N)

def jacobiShiftEigenvalue (N : ℕ) (s : ℝ) (k : Fin N) : ℝ :=
  1+s*Real.cos (jacobiAngle N k)^2

def jacobiSpectralResolvent (N : ℕ) (s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => ∑ k : Fin N,
    normalizedJacobiSine N k i * normalizedJacobiSine N k j /
      jacobiShiftEigenvalue N s k

theorem jacobiShiftEigenvalue_pos (N : ℕ) (s : ℝ) (hs : 0 ≤ s) (k : Fin N) :
    0 < jacobiShiftEigenvalue N s k := by
  unfold jacobiShiftEigenvalue
  positivity

theorem normalizedJacobi_square (N : ℕ) (k : Fin N) :
    (finiteJacobi N*finiteJacobi N) *ᵥ normalizedJacobiSine N k =
      Real.cos (jacobiAngle N k)^2 • normalizedJacobiSine N k := by
  rw [← Matrix.mulVec_mulVec,normalizedJacobi_eigenvector,Matrix.mulVec_smul,
    normalizedJacobi_eigenvector,smul_smul,pow_two]

theorem jacobiShift_eigenvector (N : ℕ) (s : ℝ) (k : Fin N) :
    jacobiShift N s *ᵥ normalizedJacobiSine N k =
      jacobiShiftEigenvalue N s k • normalizedJacobiSine N k := by
  unfold jacobiShift jacobiShiftEigenvalue
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    normalizedJacobi_square,smul_smul]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem jacobiShift_symmetric (N : ℕ) (s : ℝ) :
    (jacobiShift N s)ᵀ = jacobiShift N s := by
  unfold jacobiShift
  rw [Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,
    Matrix.transpose_mul,finiteJacobi_symmetric]

theorem jacobiSpectralResolvent_symmetric (N : ℕ) (s : ℝ) :
    (jacobiSpectralResolvent N s)ᵀ = jacobiSpectralResolvent N s := by
  ext i j
  change (∑ k : Fin N, normalizedJacobiSine N k j*normalizedJacobiSine N k i /
      jacobiShiftEigenvalue N s k) =
    ∑ k : Fin N, normalizedJacobiSine N k i*normalizedJacobiSine N k j /
      jacobiShiftEigenvalue N s k
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem jacobiShift_mul_spectralResolvent (N : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    jacobiShift N s * jacobiSpectralResolvent N s = 1 := by
  classical
  ext i j
  let A := jacobiShift N s
  let u := normalizedJacobiSine N
  let d := jacobiShiftEigenvalue N s
  change (∑ l : Fin N, A i l * (∑ k : Fin N, u k l*u k j/d k)) =
    (if i=j then 1 else 0)
  calc
    _ = ∑ k : Fin N, (∑ l : Fin N, A i l*u k l)* (u k j/d k) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ k : Fin N, (d k*u k i)*(u k j/d k) := by
      apply Finset.sum_congr rfl
      intro k _
      have h := congrFun (jacobiShift_eigenvector N s k) i
      change (∑ l : Fin N, A i l*u k l) = d k*u k i at h
      rw [h]
    _ = ∑ k : Fin N, u k i*u k j := by
      apply Finset.sum_congr rfl
      intro k _
      have hd : d k ≠ 0 := (jacobiShiftEigenvalue_pos N s hs k).ne'
      field_simp [hd] <;> ring
    _ = _ := normalizedJacobi_resolution N i j

theorem jacobiSpectralResolvent_mul_shift (N : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    jacobiSpectralResolvent N s * jacobiShift N s = 1 := by
  have h := congrArg Matrix.transpose (jacobiShift_mul_spectralResolvent N s hs)
  simpa only [Matrix.transpose_mul,jacobiShift_symmetric,
    jacobiSpectralResolvent_symmetric,Matrix.transpose_one] using h

theorem jacobiSpectralResolvent_eq_inv (N : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    jacobiSpectralResolvent N s = (jacobiShift N s)⁻¹ := by
  exact Matrix.inv_eq_right_inv (jacobiShift_mul_spectralResolvent N s hs) |>.symm

def jacobiSpectralScalar (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k : Fin N, ((2/((N:ℝ)+1))*Real.sin (jacobiAngle N k)^2) /
    jacobiShiftEigenvalue N s k

theorem jacobi_resolvent_entry (N : ℕ) (s : ℝ) (hs : 0 ≤ s) (hN : 0 < N) :
    ((jacobiShift N s)⁻¹) ⟨0,hN⟩ ⟨0,hN⟩ = jacobiSpectralScalar N s := by
  rw [← jacobiSpectralResolvent_eq_inv N s hs]
  unfold jacobiSpectralResolvent jacobiSpectralScalar
  apply Finset.sum_congr rfl
  intro k _
  rw [← pow_two,normalizedJacobi_weight N k hN]

theorem jacobi_spectralScalar_zero (N : ℕ) (hN : 0 < N) :
    jacobiSpectralScalar N 0 = 1 := by
  unfold jacobiSpectralScalar jacobiShiftEigenvalue
  simp only [zero_mul,add_zero,div_one]
  exact jacobi_weights_sum N hN

theorem jacobi_spectralScalar_bounds (N : ℕ) (s : ℝ) (hs : 0 ≤ s) (hN : 0 < N) :
    1/(1+s) ≤ jacobiSpectralScalar N s ∧ jacobiSpectralScalar N s ≤ 1 := by
  let w := fun k : Fin N => (2/((N:ℝ)+1))*Real.sin (jacobiAngle N k)^2
  let d := jacobiShiftEigenvalue N s
  have hw : ∀ k, 0 ≤ w k := by intro k; dsimp [w]; positivity
  have hsum : ∑ k : Fin N, w k = 1 := jacobi_weights_sum N hN
  change 1/(1+s) ≤ ∑ k : Fin N, w k/d k ∧ (∑ k : Fin N, w k/d k) ≤ 1
  constructor
  · calc
      _ = (∑ k : Fin N,w k)/(1+s) := by rw [hsum]
      _ = ∑ k : Fin N,w k/(1+s) := by rw [Finset.sum_div]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        have hd := jacobiShiftEigenvalue_pos N s hs k
        have h1 : Real.cos (jacobiAngle N k)^2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (jacobiAngle N k),sq_nonneg (Real.sin (jacobiAngle N k))]
        have hd1 : d k ≤ 1+s := by
          dsimp [d,jacobiShiftEigenvalue]
          nlinarith [mul_nonneg hs (sub_nonneg.mpr h1)]
        exact div_le_div_of_nonneg_left (hw k) hd hd1
  · calc
      _ ≤ ∑ k : Fin N,w k := by
        apply Finset.sum_le_sum
        intro k _
        have hd : 1 ≤ d k := by dsimp [d,jacobiShiftEigenvalue]; nlinarith [mul_nonneg hs (sq_nonneg (Real.cos (jacobiAngle N k)))]
        apply (div_le_iff₀ (jacobiShiftEigenvalue_pos N s hs k)).2
        nlinarith [mul_nonneg (hw k) (sub_nonneg.mpr hd)]
      _ = _ := hsum

#print axioms jacobiShiftEigenvalue_pos
#print axioms normalizedJacobi_square
#print axioms jacobiShift_eigenvector
#print axioms jacobiShift_symmetric
#print axioms jacobiSpectralResolvent_symmetric
#print axioms jacobiShift_mul_spectralResolvent
#print axioms jacobiSpectralResolvent_mul_shift
#print axioms jacobiSpectralResolvent_eq_inv
#print axioms jacobi_resolvent_entry
#print axioms jacobi_spectralScalar_zero
#print axioms jacobi_spectralScalar_bounds
end
end M14.EulerianSpin
