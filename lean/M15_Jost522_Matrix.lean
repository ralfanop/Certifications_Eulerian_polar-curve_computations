import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact finite Fredholm determinant identities for arbitrary complex matrices.
The regular-centre inverse is an explicit inverse witness. -/
noncomputable section
open Matrix Polynomial
namespace M15.Jost522.Fredholm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def finiteDet (B : Matrix ι ι ℂ) (z : ℂ) : ℂ := (1-z • B).det

theorem finiteDet_zero (B : Matrix ι ι ℂ) : finiteDet B 0 = 1 := by
  simp [finiteDet]

theorem finite_relative (A C Q : Matrix ι ι ℂ) (hQ : A*Q=1)
    (z : ℂ) :
    (A - z • C).det = A.det * finiteDet (Q*C) z := by
  have h : A * (1-z • (Q*C)) = A-z • C := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      hQ, Matrix.one_mul]
  rw [← h, Matrix.det_mul, finiteDet]

theorem finiteDet_deriv_zero (B : Matrix ι ι ℂ) :
    HasDerivAt (finiteDet B) (-B.trace) 0 := by
  let P : ℂ[X] := Matrix.det (1 + (Polynomial.X : ℂ[X]) • (-B).map Polynomial.C)
  have hp (z : ℂ) : P.eval z = finiteDet B z := by
    unfold P finiteDet
    change (Polynomial.evalRingHom z) (Matrix.det (1 + (Polynomial.X : ℂ[X]) • (-B).map Polynomial.C)) = (1-z • B).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.one_apply]
      ring
    · simp [Matrix.one_apply, h]
      ring
  have hd : P.derivative.eval 0 = -B.trace := by
    unfold P
    rw [Matrix.derivative_det_one_add_X_smul, Matrix.trace_neg]
  simpa only [hd, hp] using P.hasDerivAt (0:ℂ)

theorem finiteDet_regular_derivative (B Q : Matrix ι ι ℂ) (d : ℂ)
    (hQ : (1-d • B)*Q=1) :
    HasDerivAt (finiteDet B) (-(finiteDet B d) * (Q*B).trace) d := by
  have hd : HasDerivAt (fun z : ℂ => z-d) 1 d := by
    simpa using (hasDerivAt_id d).sub_const d
  have h0 := (finiteDet_deriv_zero (Q*B)).comp_of_eq d hd (by simp)
  have h1 := h0.const_mul (finiteDet B d)
  have heq (z : ℂ) : finiteDet B d * finiteDet (Q*B) (z-d) = finiteDet B z := by
    rw [finiteDet, ← finite_relative (1-d • B) B Q hQ (z-d)]
    congr 1
    ext i j
    simp
    ring
  have h2 : (fun z : ℂ => finiteDet B d * finiteDet (Q*B) (z-d)) =
      finiteDet B := funext heq
  have h3 : HasDerivAt (finiteDet B) (finiteDet B d * (- (Q*B).trace * 1)) d := by
    convert h1 using 1
    exact h2.symm
  convert h3 using 1
  ring

theorem finiteDet_log_derivative (B Q : Matrix ι ι ℂ) (d : ℂ)
    (hQ : (1-d • B)*Q=1) (hd : finiteDet B d ≠ 0) :
    deriv (finiteDet B) d / finiteDet B d = -(Q*B).trace := by
  rw [(finiteDet_regular_derivative B Q d hQ).deriv]
  field_simp
  ring

theorem sign_power_trace (B : Matrix ι ι ℂ) (n : ℕ) :
    ((-B)^n).trace = (-1:ℂ)^n * (B^n).trace := by
  rw [← neg_one_smul ℂ B, smul_pow, Matrix.trace_smul]
  simp

end M15.Jost522.Fredholm
