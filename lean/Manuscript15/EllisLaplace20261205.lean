import Mathlib

noncomputable section
open MeasureTheory intervalIntegral

namespace Manuscript15.EllisLaplace20261205

def w (n : ℕ) (x : ℝ) : ℝ := Real.sin (x / 2) ^ (2 * n)

def v (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) * (Real.sin (x / 2) ^ (2 * n + 1) * Real.cos (x / 2))

def moment (n : ℕ) (s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), Real.exp (-s * x) * w n x

theorem w_succ_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (w (n + 1)) (v n x) x := by
  have hx : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hs := hx.sin
  unfold w v
  rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  convert hs.pow (2 * n + 2) using 1 <;>
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.add_sub_cancel,
      show 2 * n + 2 - 1 = 2 * n + 1 by omega] <;> ring

theorem v_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (v n)
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 2 * w n x -
        ((n : ℝ) + 1)^2 * w (n + 1) x) x := by
  have hx : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hs := hx.sin
  have hc := hx.cos
  unfold v w
  rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  convert ((hs.pow (2 * n + 1)).mul hc).const_mul ((n : ℝ) + 1) using 1
  all_goals
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    first
    | ring
    | have ht : Real.cos (x / 2)^2 = 1 - Real.sin (x / 2)^2 := by
        linarith [Real.sin_sq_add_cos_sq (x / 2)]
      linear_combination (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 2 *
        Real.sin (x / 2) ^ (2 * n)) * (Eq.symm ht)
    | have ht : Real.cos (x / 2)^2 = 1 - Real.sin (x / 2)^2 := by
        linarith [Real.sin_sq_add_cos_sq (x / 2)]
      linear_combination (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 2 *
        Real.sin (x / 2) ^ (2 * n)) * ht


def primitive (n : ℕ) (s x : ℝ) : ℝ :=
  Real.exp (-s * x) * (v n x + s * w (n + 1) x)

theorem primitive_derivative (n : ℕ) (s x : ℝ) :
    HasDerivAt (primitive n s)
      (Real.exp (-s*x) *
        (((n : ℝ)+1)*(2*(n : ℝ)+1)/2*w n x -
         (s^2+((n : ℝ)+1)^2)*w (n+1) x)) x := by
  have he : HasDerivAt (fun t : ℝ => -s*t) (-s) x := by
    simpa using (hasDerivAt_id x).const_mul (-s)
  unfold primitive
  convert he.exp.mul ((v_derivative n x).add ((w_succ_derivative n x).const_mul s))
    using 1 <;> simp only [Pi.add_apply] <;> ring

theorem primitive_zero (n : ℕ) (s : ℝ) : primitive n s 0 = 0 := by
  simp [primitive, v, w, Nat.mul_succ, pow_succ]

theorem primitive_end (n : ℕ) (s : ℝ) : primitive n s (2 * Real.pi) = 0 := by
  simp [primitive, v, w, Nat.mul_succ, pow_succ,
    show 2 * Real.pi / 2 = Real.pi by ring]

/-- The actual integral recurrence, including the zero Laplace parameter. -/
theorem moment_recurrence (n : ℕ) (s : ℝ) :
    (s^2+((n : ℝ)+1)^2) * moment (n+1) s =
    ((n : ℝ)+1)*(2*(n : ℝ)+1)/2 * moment n s := by
  let c : ℝ := ((n : ℝ)+1)*(2*(n : ℝ)+1)/2
  let d : ℝ := s^2+((n : ℝ)+1)^2
  let f : ℝ → ℝ := fun x => c * (Real.exp (-s*x)*w n x)
  let g : ℝ → ℝ := fun x => d * (Real.exp (-s*x)*w (n+1) x)
  have hf : Continuous f := by dsimp [f, w]; fun_prop
  have hg : Continuous g := by dsimp [g, w]; fun_prop
  have hd : ∀ x : ℝ, HasDerivAt (primitive n s) (f x - g x) x := by
    intro x
    convert primitive_derivative n s x using 1 <;> dsimp [f, g, c, d] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2 * Real.pi) (fun x _ => hd x)
    ((hf.sub hg).intervalIntegrable _ _)
  rw [primitive_zero, primitive_end, sub_zero,
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at hi
  have hh : c * moment n s - d * moment (n+1) s = 0 := by
    simpa only [f, g, moment, intervalIntegral.integral_const_mul] using hi
  change d * moment (n+1) s = c * moment n s
  linarith

end Manuscript15.EllisLaplace20261205

#print axioms Manuscript15.EllisLaplace20261205.w_succ_derivative
#print axioms Manuscript15.EllisLaplace20261205.v_derivative
#print axioms Manuscript15.EllisLaplace20261205.primitive_derivative
#print axioms Manuscript15.EllisLaplace20261205.primitive_zero
#print axioms Manuscript15.EllisLaplace20261205.primitive_end
#print axioms Manuscript15.EllisLaplace20261205.moment_recurrence
