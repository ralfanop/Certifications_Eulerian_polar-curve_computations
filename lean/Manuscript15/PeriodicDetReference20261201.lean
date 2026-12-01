import Mathlib

/-! M15 grav-massive-det, grav-tensor-monodromy-det, grav-antipodal-modaldet.
Construct the constant positive potential reference solutions and their
monodromy, with the actual logarithmic derivative. This is a reference
normalization step; the zeta/Fredholm identity and Forman relative
determinant theorem for variable coefficients remain unproved. -/
noncomputable section
namespace Manuscript15.PeriodicDetReference20261201

def u (w t : ℝ) := Real.cosh (w*t)
def v (w t : ℝ) := Real.sinh (w*t)/w
def p (w t : ℝ) := w*Real.sinh (w*t)
def q (w t : ℝ) := Real.cosh (w*t)

theorem u_deriv (w t : ℝ) : HasDerivAt (u w) (p w t) t := by
  have h := (hasDerivAt_id t).const_mul w
  convert (Real.hasDerivAt_cosh (w*t)).comp t h using 1 <;>
    (try funext x) <;> simp [u,p,Function.comp_def] <;> ring

theorem v_deriv (w t : ℝ) (hw : w ≠ 0) : HasDerivAt (v w) (q w t) t := by
  have h := (hasDerivAt_id t).const_mul w
  have hh := ((Real.hasDerivAt_sinh (w*t)).comp t h).div_const w
  convert hh using 1 <;> (try funext x) <;>
    simp [v,q,Function.comp_def] <;> field_simp [hw] <;> ring

theorem p_deriv (w t : ℝ) : HasDerivAt (p w) (w^2*u w t) t := by
  have h := (hasDerivAt_id t).const_mul w
  have hh := ((Real.hasDerivAt_sinh (w*t)).comp t h).const_mul w
  convert hh using 1 <;> (try funext x) <;> simp [p,u,Function.comp_def] <;> ring

theorem q_deriv (w t : ℝ) (hw : w ≠ 0) :
    HasDerivAt (q w) (w^2*v w t) t := by
  have h := (hasDerivAt_id t).const_mul w
  convert (Real.hasDerivAt_cosh (w*t)).comp t h using 1 <;>
    (try funext x) <;> simp [q,v,Function.comp_def] <;> field_simp [hw] <;> ring

def M (w t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u w t, v w t; p w t, q w t]

theorem initial_identity (w : ℝ) : M w 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M,u,v,p,q,Matrix.one_apply]

theorem determinant_one (w t : ℝ) (hw : w ≠ 0) : (M w t).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [M,u,v,p,q]
  have h := Real.cosh_sq_sub_sinh_sq (w*t)
  calc
    _ = Real.cosh (w*t)^2-Real.sinh (w*t)^2 := by field_simp [hw] <;> ring
    _ = 1 := h

theorem trace_identity (w T : ℝ) :
    Matrix.trace (M w T)-2 = 4*(Real.sinh (w*T/2))^2 := by
  have h := Real.cosh_two_mul (w*T/2)
  rw [show 2*(w*T/2)=w*T by ring] at h
  have h' := Real.cosh_sq_sub_sinh_sq (w*T/2)
  simp [Matrix.trace, Fin.sum_univ_two,M,u,q]
  nlinarith

theorem trace_positive (w T : ℝ) (hw : 0 < w) (hT : 0 < T) :
    0 < Matrix.trace (M w T)-2 := by
  rw [trace_identity]
  have hp : 0 < Real.sinh (w*T/2) := Real.sinh_pos_iff.mpr (by positivity)
  positivity

theorem periodic_characteristic (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : A.det=1) :
    ((1:Matrix (Fin 2) (Fin 2) ℝ)-A).det = 2-Matrix.trace A := by
  rw [Matrix.det_fin_two] at hd ⊢
  simp [Matrix.sub_apply,Matrix.one_apply,Matrix.trace,Fin.sum_univ_two]
  nlinarith

def logReference (T w : ℝ) := Real.log (4*(Real.sinh (w*T/2))^2)

theorem log_reference_derivative (T w : ℝ) (hT : 0 < T) (hw : 0 < w) :
    HasDerivAt (logReference T) (T*Real.cosh (w*T/2)/Real.sinh (w*T/2)) w := by
  have hh := ((hasDerivAt_id w).mul_const T).div_const (2:ℝ)
  have hs := (Real.hasDerivAt_sinh (w*T/2)).comp w hh
  have h := (hs.pow 2).const_mul (4:ℝ)
  have hp : 0 < Real.sinh (w*T/2) := Real.sinh_pos_iff.mpr (by positivity)
  have hn : 4*(Real.sinh (w*T/2))^2 ≠ 0 := by positivity
  have hd := h.log hn
  convert hd using 1
  · rfl
  · simp only [Pi.pow_apply, Function.comp_def, id_eq, Nat.cast_ofNat, pow_one]
    field_simp [hp.ne'] <;> ring

end Manuscript15.PeriodicDetReference20261201

#print axioms Manuscript15.PeriodicDetReference20261201.u_deriv
#print axioms Manuscript15.PeriodicDetReference20261201.v_deriv
#print axioms Manuscript15.PeriodicDetReference20261201.p_deriv
#print axioms Manuscript15.PeriodicDetReference20261201.q_deriv
#print axioms Manuscript15.PeriodicDetReference20261201.initial_identity
#print axioms Manuscript15.PeriodicDetReference20261201.determinant_one
#print axioms Manuscript15.PeriodicDetReference20261201.trace_identity
#print axioms Manuscript15.PeriodicDetReference20261201.trace_positive
#print axioms Manuscript15.PeriodicDetReference20261201.periodic_characteristic
#print axioms Manuscript15.PeriodicDetReference20261201.log_reference_derivative
