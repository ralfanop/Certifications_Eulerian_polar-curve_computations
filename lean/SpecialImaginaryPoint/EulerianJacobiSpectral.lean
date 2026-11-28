import SpecialImaginaryPoint.EulerianPadeChebyshevPoles
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The actual finite Jacobi matrix of the Catalan measure: eigenvectors,
distinct eigenvalues, and orthogonality. No spectral decomposition premise. -/
namespace M14.EulerianSpin
noncomputable section
open Matrix
open scoped BigOperators

def finiteJacobi (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (if i.val+1=j.val then 1/2 else 0) +
    (if j.val+1=i.val then 1/2 else 0)

theorem finiteJacobi_symmetric (N : ℕ) :
    (finiteJacobi N)ᵀ = finiteJacobi N := by
  ext i j
  change (if j.val+1=i.val then (1:ℝ)/2 else 0) +
    (if i.val+1=j.val then 1/2 else 0) =
    (if i.val+1=j.val then 1/2 else 0) +
    (if j.val+1=i.val then 1/2 else 0)
  ring

def jacobiAngle (N : ℕ) (k : Fin N) : ℝ :=
  ((k.val:ℝ)+1)*Real.pi/((N:ℝ)+1)

def jacobiSine (N : ℕ) (k i : Fin N) : ℝ :=
  Real.sin (((i.val:ℝ)+1)*jacobiAngle N k)

theorem jacobiAngle_range (N : ℕ) (k : Fin N) :
    0 < jacobiAngle N k ∧ jacobiAngle N k < Real.pi := by
  unfold jacobiAngle
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<(N:ℝ)+1)).2
    have hk : (k.val:ℝ) < N := by exact_mod_cast k.isLt
    nlinarith [mul_pos Real.pi_pos (show 0 < (N:ℝ)-(k.val:ℝ) by linarith)]

theorem jacobiSine_boundary (N : ℕ) (k : Fin N) :
    Real.sin (((N:ℝ)+1)*jacobiAngle N k) = 0 := by
  have h : ((N:ℝ)+1)*jacobiAngle N k = ((k.val+1:ℕ):ℝ)*Real.pi := by
    unfold jacobiAngle
    push_cast
    field_simp
    <;> ring
  rw [h,Real.sin_nat_mul_pi]

theorem jacobiSine_nonzero (N : ℕ) (k : Fin N) :
    jacobiSine N k ≠ 0 := by
  intro h
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  let i : Fin N := ⟨0,hN⟩
  have hz := congrFun h i
  change Real.sin (((i.val:ℝ)+1)*jacobiAngle N k) = 0 at hz
  have hr := jacobiAngle_range N k
  have hp := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  simp [i] at hz
  linarith

theorem finiteJacobi_right_sum (N : ℕ) (i : Fin N) (v : Fin N → ℝ)
    (h : i.val+1 < N) :
    (∑ j : Fin N, (if i.val+1=j.val then (1:ℝ)/2 else 0)*v j) =
      (1/2)*v ⟨i.val+1,h⟩ := by
  let j0 : Fin N := ⟨i.val+1,h⟩
  rw [Finset.sum_eq_single j0]
  · simp [j0]
  · intro j _ hj
    have hne : i.val+1 ≠ j.val := by
      intro he
      apply hj
      apply Fin.ext
      exact he.symm
    simp [hne]
  · simp

theorem finiteJacobi_left_sum (N : ℕ) (i : Fin N) (v : Fin N → ℝ)
    (h : 0 < i.val) :
    (∑ j : Fin N, (if j.val+1=i.val then (1:ℝ)/2 else 0)*v j) =
      (1/2)*v ⟨i.val-1,by omega⟩ := by
  let j0 : Fin N := ⟨i.val-1,by omega⟩
  rw [Finset.sum_eq_single j0]
  · have he : j0.val+1=i.val := by dsimp [j0]; omega
    simp [he,j0]
  · intro j _ hj
    have hne : j.val+1 ≠ i.val := by
      intro he
      apply hj
      apply Fin.ext
      change j.val=i.val-1
      omega
    simp [hne]
  · simp

theorem finiteJacobi_sine_apply (N : ℕ) (k i : Fin N) :
    (finiteJacobi N *ᵥ jacobiSine N k) i =
      (1/2)*Real.sin ((i.val:ℝ)*jacobiAngle N k) +
      (1/2)*Real.sin (((i.val:ℝ)+2)*jacobiAngle N k) := by
  classical
  let t := jacobiAngle N k
  have hi := i.isLt
  change (∑ j : Fin N, ((if i.val+1=j.val then (1:ℝ)/2 else 0) +
    (if j.val+1=i.val then 1/2 else 0))*jacobiSine N k j) = _
  simp only [add_mul,Finset.sum_add_distrib]
  have hR : (∑ j : Fin N, (if i.val+1=j.val then (1:ℝ)/2 else 0)*jacobiSine N k j) =
      (1/2)*Real.sin (((i.val:ℝ)+2)*t) := by
    by_cases h : i.val+1<N
    · rw [finiteJacobi_right_sum N i _ h]
      unfold jacobiSine
      change (1/2)*Real.sin ((((i.val+1:ℕ):ℝ)+1)*t) = _
      push_cast
      congr 2 <;> ring
    · have hz : i.val+1=N := by omega
      have he : ∀ j : Fin N, i.val+1 ≠ j.val := fun j => by
        have hj := j.isLt
        omega
      simp only [he,if_false,zero_mul,Finset.sum_const_zero]
      have hz' : (i.val:ℝ)+1 = N := by exact_mod_cast hz
      have harg : ((i.val:ℝ)+2)*t = ((N:ℝ)+1)*jacobiAngle N k := by
        dsimp [t]
        rw [show (i.val:ℝ)+2=(N:ℝ)+1 by linarith]
      rw [harg,jacobiSine_boundary,mul_zero]
  have hL : (∑ j : Fin N, (if j.val+1=i.val then (1:ℝ)/2 else 0)*jacobiSine N k j) =
      (1/2)*Real.sin ((i.val:ℝ)*t) := by
    by_cases h : 0 < i.val
    · rw [finiteJacobi_left_sum N i _ h]
      unfold jacobiSine
      change (1/2)*Real.sin ((((i.val-1:ℕ):ℝ)+1)*t) = _
      rw [Nat.cast_sub (by omega : 1 ≤ i.val)]
      push_cast
      congr 2 <;> ring
    · have hz : i.val=0 := by omega
      have he : ∀ j : Fin N, j.val+1 ≠ i.val := fun j => by omega
      simp [he,hz]
  rw [hR,hL]
  change (1/2)*Real.sin (((i.val:ℝ)+2)*t)+(1/2)*Real.sin ((i.val:ℝ)*t) =
    (1/2)*Real.sin ((i.val:ℝ)*t)+(1/2)*Real.sin (((i.val:ℝ)+2)*t)
  ring

theorem finiteJacobi_eigenvector (N : ℕ) (k : Fin N) :
    finiteJacobi N *ᵥ jacobiSine N k = Real.cos (jacobiAngle N k) • jacobiSine N k := by
  funext i
  rw [finiteJacobi_sine_apply]
  let t := jacobiAngle N k
  change (1/2)*Real.sin ((i.val:ℝ)*t)+(1/2)*Real.sin (((i.val:ℝ)+2)*t) =
    Real.cos t*Real.sin (((i.val:ℝ)+1)*t)
  rw [show (i.val:ℝ)*t=((i.val:ℝ)+1)*t-t by ring,
      show ((i.val:ℝ)+2)*t=((i.val:ℝ)+1)*t+t by ring,
      Real.sin_sub,Real.sin_add]
  ring

theorem jacobiAngle_injective (N : ℕ) : Function.Injective (jacobiAngle N) := by
  intro k l h
  unfold jacobiAngle at h
  have he : ((k.val:ℝ)+1)*Real.pi = ((l.val:ℝ)+1)*Real.pi := by
    have hn : (N:ℝ)+1 ≠ 0 := by positivity
    exact (div_left_inj' hn).mp h
  have hh : (k.val:ℝ)=(l.val:ℝ) := by
    exact (mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi*(k.val:ℝ)=Real.pi*(l.val:ℝ)))
  apply Fin.ext
  exact_mod_cast hh

theorem jacobiEigenvalue_injective (N : ℕ) :
    Function.Injective (fun k : Fin N => Real.cos (jacobiAngle N k)) := by
  intro k l h
  apply jacobiAngle_injective N
  have hk := jacobiAngle_range N k
  have hl := jacobiAngle_range N l
  exact Real.strictAntiOn_cos.injOn ⟨hk.1.le,hk.2.le⟩ ⟨hl.1.le,hl.2.le⟩ h

theorem jacobi_dot_symmetric (N : ℕ) (v w : Fin N → ℝ) :
    v ⬝ᵥ (finiteJacobi N *ᵥ w) = (finiteJacobi N *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec,← Matrix.mulVec_transpose,finiteJacobi_symmetric]

theorem jacobiSine_orthogonal (N : ℕ) (k l : Fin N) (hkl : k ≠ l) :
    jacobiSine N k ⬝ᵥ jacobiSine N l = 0 := by
  have h := jacobi_dot_symmetric N (jacobiSine N k) (jacobiSine N l)
  rw [finiteJacobi_eigenvector,finiteJacobi_eigenvector] at h
  have he : Real.cos (jacobiAngle N k) ≠ Real.cos (jacobiAngle N l) :=
    fun hh => hkl (jacobiEigenvalue_injective N hh)
  have hs : ∀ (a : ℝ) (v w : Fin N → ℝ),
      v ⬝ᵥ (a • w) = a*(v ⬝ᵥ w) := by
    intro a v w
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs,dotProduct_comm (Real.cos (jacobiAngle N k) • jacobiSine N k),hs,
    dotProduct_comm (jacobiSine N l) (jacobiSine N k)] at h
  apply (mul_eq_zero.mp (show (Real.cos (jacobiAngle N k)-Real.cos (jacobiAngle N l))*
    (jacobiSine N k ⬝ᵥ jacobiSine N l)=0 by linarith)).resolve_left
  exact sub_ne_zero.mpr he

/-- The squared Jacobi matrix acts by the squared eigenvalues. -/
theorem finiteJacobi_square_eigenvector (N : ℕ) (k : Fin N) :
    (finiteJacobi N * finiteJacobi N) *ᵥ jacobiSine N k =
      (Real.cos (jacobiAngle N k))^2 • jacobiSine N k := by
  rw [← Matrix.mulVec_mulVec,finiteJacobi_eigenvector,Matrix.mulVec_smul,
    finiteJacobi_eigenvector,smul_smul,pow_two]

#print axioms finiteJacobi_symmetric
#print axioms jacobiAngle_range
#print axioms jacobiSine_boundary
#print axioms jacobiSine_nonzero
#print axioms finiteJacobi_right_sum
#print axioms finiteJacobi_left_sum
#print axioms finiteJacobi_sine_apply
#print axioms finiteJacobi_eigenvector
#print axioms jacobiAngle_injective
#print axioms jacobiEigenvalue_injective
#print axioms jacobi_dot_symmetric
#print axioms jacobiSine_orthogonal
#print axioms finiteJacobi_square_eigenvector
end
end M14.EulerianSpin
