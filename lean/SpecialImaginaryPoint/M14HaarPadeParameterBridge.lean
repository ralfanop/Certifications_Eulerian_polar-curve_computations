import SpecialImaginaryPoint.EulerianPrintedAsymptoticLimits
import SpecialImaginaryPoint.EulerianPadePoleExhaustion
import SpecialImaginaryPoint.EulerianSpinSharpAsymptotics

/-! Literal nonnegative physical parameter in the M14 Haar continued
fraction. The known r-parametrized certificate is imported, not reproved.
The two-step gaps and a posteriori enclosure concern the actual convergents. -/
noncomputable section
namespace Manuscript14.HaarPadeParameterBridge
open M14.EulerianSpin Filter
open scoped Topology

def rho (u : ℝ) := haarPadeParameter u
def F (u : ℝ) := haarTransform u
def Q (u : ℝ) (n : ℕ) := padeIter (rho u) n

theorem rho_zero : rho 0=0 := by norm_num [rho,haarPadeParameter]
theorem rho_range (u : ℝ) (hu : 0 ≤ u) : 0 ≤ rho u ∧ rho u < 1 := by
  rcases eq_or_lt_of_le hu with h|h
  · subst u; rw [rho_zero]; norm_num
  · obtain ⟨hp,hq⟩ := haarPadeParameter_pos_lt_one u h
    exact ⟨hp.le,hq⟩

theorem rho_pos (u : ℝ) (hu : 0<u) : 0<rho u :=
  (haarPadeParameter_pos_lt_one u hu).1

theorem rho_parameter (u : ℝ) (hu : 0 ≤ u) :
    4*rho u/(1-rho u)^2=u := haarPadeParameter_inverse u hu

theorem rho_quarter (u : ℝ) (hu : 0 ≤ u) :
    rho u/(1-rho u)^2=u/4 := by
  have h := rho_parameter u hu
  linarith only [show 4*(rho u/(1-rho u)^2)=u by simpa [mul_div_assoc] using h]

theorem F_eq_one_sub (u : ℝ) (hu : 0≤u) : F u=1-rho u := by
  unfold F rho haarPadeParameter
  rw [haarTransform_closed u hu]
  have h : 1+Real.sqrt (1+u) ≠ 0 := by positivity
  field_simp [h]
  ring

theorem F_pos (u : ℝ) (hu : 0≤u) : 0<F u := by
  rw [F_eq_one_sub u hu]
  exact sub_pos.mpr (rho_range u hu).2

theorem F_le_one (u : ℝ) (hu : 0≤u) : F u≤1 := by
  rw [F_eq_one_sub u hu]
  linarith [(rho_range u hu).1]

theorem F_fixed_polynomial (u : ℝ) (hu : 0≤u) :
    F u+u/4*(F u)^2=1 := by
  rw [F_eq_one_sub u hu]
  have hn := sub_ne_zero.mpr (ne_of_gt (rho_range u hu).2)
  have he := rho_quarter u hu
  rw [← he]
  field_simp [hn]
  ring

theorem F_fixed_fraction (u : ℝ) (hu : 0≤u) :
    F u=1/(1+u/4*F u) := by
  apply (eq_div_iff (by have := F_pos u hu; positivity)).2
  nlinarith only [F_fixed_polynomial u hu]

theorem F_fixed_unique (u x : ℝ) (hu : 0≤u) (hx : 0≤x)
    (he : x+u/4*x^2=1) : x=F u := by
  have hp := F_fixed_polynomial u hu
  have hh : (x-F u)*(1+u/4*(x+F u))=0 := by
    linear_combination he-hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by have := F_pos u hu; positivity))

theorem Q_zero_order (u : ℝ) : Q u 0=1 := rfl
theorem Q_zero_parameter (n : ℕ) : Q 0 n=1 := by
  unfold Q
  rw [rho_zero,padeIter_zero_parameter]

theorem Q_succ (u : ℝ) (hu : 0≤u) (n : ℕ) :
    Q u (n+1)=1/(1+u/4*Q u n) := by
  unfold Q
  rw [padeIter,padeStep,rho_quarter u hu]

theorem Q_pos (u : ℝ) (hu : 0≤u) (n : ℕ) : 0<Q u n := by
  induction n with
  | zero => rw [Q_zero_order]; norm_num
  | succ n ih =>
    rw [Q_succ u hu]
    positivity

theorem Q_le_one (u : ℝ) (hu : 0≤u) (n : ℕ) : Q u n≤1 := by
  cases n with
  | zero => rw [Q_zero_order]
  | succ n =>
    rw [Q_succ u hu]
    have hp := Q_pos u hu n
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hu hp.le]

theorem Q_lower_bound (u : ℝ) (hu : 0≤u) (n : ℕ) :
    1/(1+u/4) ≤ Q u n := by
  cases n with
  | zero =>
    rw [Q_zero_order]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  | succ n =>
    rw [Q_succ u hu]
    have hp := Q_pos u hu n
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg hu (sub_nonneg.mpr (Q_le_one u hu n))]

theorem Q_continuant (u : ℝ) (hu : 0≤u) (n : ℕ) :
    Q u n=contEval (u/4) n/contEval (u/4) (n+1) := by
  rcases eq_or_lt_of_le hu with h|h
  · subst u
    rw [Q_zero_parameter]
    norm_num [continuant_eval_zero]
  · unfold Q
    rw [pade_continuant _ (rho_pos u h) (rho_range u hu).2,rho_quarter u hu]

theorem Q_one (u : ℝ) (hu : 0≤u) : Q u 1=1/(1+u/4) := by
  rw [Q_succ u hu 0,Q_zero_order,mul_one]

theorem Q_two (u : ℝ) (hu : 0≤u) :
    Q u 2=(1+u/4)/(1+u/2) := by
  rw [Q_succ u hu 1,Q_one u hu]
  have hn : 1+u/4≠0 := by positivity
  have hm : 1+u/2≠0 := by positivity
  have hp : 1+u/4*(1/(1+u/4))≠0 := by positivity
  field_simp [hn,hm,hp] <;> ring

theorem Q_three (u : ℝ) (hu : 0≤u) :
    Q u 3=(1+u/2)/(1+3*u/4+u^2/16) := by
  rw [Q_continuant u hu,contEval_four,contEval_rec _ 1,contEval_rec _ 0,contEval_one,contEval_zero]
  ring_nf

theorem Q_signed_error (u : ℝ) (hu : 0<u) (n : ℕ) :
    Q u n-F u=(1-(rho u)^2)*(-rho u)^n*rho u/(1-(-rho u)^(n+2)) := by
  rw [F_eq_one_sub u hu.le]
  exact padeIter_error _ (rho_pos u hu) (rho_range u hu.le).2 n

theorem Q_gap_exact (u : ℝ) (hu : 0≤u) (n : ℕ) :
    Q u n-Q u (n+1)=(-u/4)^(n+1)*(-1)/
      (contEval (u/4) (n+1)*contEval (u/4) (n+2)) := by
  rw [Q_continuant u hu,Q_continuant u hu]
  have h1 := ((contEval_positive_pair (u/4) (by positivity) n).2).ne'
  have h2 := ((contEval_positive_pair (u/4) (by positivity) (n+1)).2).ne'
  have h := contEval_cassini (u/4) n
  field_simp [h1,h2]
  linear_combination -h

theorem Q_even_upper (u : ℝ) (hu : 0<u) (k : ℕ) :
    F u<Q u (2*k) := by
  rw [F_eq_one_sub u hu.le]
  exact pade_even_upper _ (rho_pos u hu) (rho_range u hu.le).2 k

theorem Q_odd_lower (u : ℝ) (hu : 0<u) (k : ℕ) :
    Q u (2*k+1)<F u := by
  rw [F_eq_one_sub u hu.le]
  exact pade_odd_lower _ (rho_pos u hu) (rho_range u hu.le).2 k

theorem Q_even_odd_enclose (u : ℝ) (hu : 0<u) (k : ℕ) :
    Q u (2*k+1)<F u ∧ F u<Q u (2*k) :=
  ⟨Q_odd_lower u hu k,Q_even_upper u hu k⟩

theorem Q_even_odd_gap (u : ℝ) (hu : 0<u) (k : ℕ) :
    Q u (2*k)-Q u (2*k+1)=
      (u/4)^(2*k+1)/(contEval (u/4) (2*k+1)*contEval (u/4) (2*k+2)) := by
  rw [Q_gap_exact u hu.le]
  rw [pow_succ,pow_mul,show (-u/4)^2=(u/4)^2 by ring,← pow_mul,pow_succ]
  ring

theorem Q_even_error_enclosure (u : ℝ) (hu : 0<u) (k : ℕ) :
    |Q u (2*k)-F u| < Q u (2*k)-Q u (2*k+1) := by
  rw [abs_of_pos (sub_pos.mpr (Q_even_upper u hu k))]
  linarith [Q_odd_lower u hu k]

theorem Q_odd_error_enclosure (u : ℝ) (hu : 0<u) (k : ℕ) :
    |Q u (2*k+1)-F u| < Q u (2*k)-Q u (2*k+1) := by
  rw [abs_of_neg (sub_neg.mpr (Q_odd_lower u hu k))]
  linarith [Q_even_upper u hu k]

theorem Q_converges (u : ℝ) (hu : 0≤u) : Tendsto (Q u) atTop (𝓝 (F u)) :=
  pade_tendsto_Haar_nonneg u hu

theorem Q_jacobi (u : ℝ) (hu : 0≤u) (n : ℕ) :
    Q u n=jacobiSpectralScalar (n+1) u :=
  (jacobi_pade_all_nonneg u hu n).symm

theorem Q_jacobi_entry (u : ℝ) (hu : 0≤u) (n : ℕ) :
    Q u n=((jacobiShift (n+1) u)⁻¹) ⟨0,by omega⟩ ⟨0,by omega⟩ :=
  (jacobi_matrix_pade_all_nonneg u hu n).symm

theorem spin_F_identity (j : ℝ) (hj : 0<j) :
    spinReference j=4*j+2+F (1/j) := by
  have hroot : Real.sqrt (1+1/j)*j=Real.sqrt (j*(j+1)) := by
    have hsq : (Real.sqrt (1+1/j)*j)^2=j*(j+1) := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      field_simp [hj.ne'] <;> ring
    rw [← hsq,Real.sqrt_sq (by positivity)]
  have he : F (1/j)=2*j*(Real.sqrt (1+1/j)-1) := by
    unfold F
    rw [haarTransform_closed _ (by positivity)]
    have h := Real.sq_sqrt (show 0≤1+1/j by positivity)
    apply (div_eq_iff (by positivity : 1+Real.sqrt (1+1/j)≠0)).2
    have hs : j*(Real.sqrt (1+1/j))^2=j+1 := by rw [h]; field_simp [hj.ne']
    nlinarith only [hs]
  unfold spinReference
  rw [he,← hroot]
  ring

def spinPade (j : ℝ) (n : ℕ) := 4*j+2+Q (1/j) n

theorem spinPade_even_upper (j : ℝ) (hj : 0<j) (k : ℕ) :
    spinReference j<spinPade j (2*k) := by
  rw [spin_F_identity j hj]
  unfold spinPade
  linarith [Q_even_upper (1/j) (by positivity) k]

theorem spinPade_odd_lower (j : ℝ) (hj : 0<j) (k : ℕ) :
    spinPade j (2*k+1)<spinReference j := by
  rw [spin_F_identity j hj]
  unfold spinPade
  linarith [Q_odd_lower (1/j) (by positivity) k]

theorem spinPade_converges (j : ℝ) (hj : 0<j) :
    Tendsto (spinPade j) atTop (𝓝 (spinReference j)) := by
  rw [spin_F_identity j hj]
  exact (Q_converges (1/j) (by positivity)).const_add (4*j+2)

theorem spinPade_error_bound (j : ℝ) (hj : 0<j) (n : ℕ) :
    |spinPade j n-spinReference j|≤rho (1/j)^(n+1) := by
  rw [spin_F_identity j hj]
  unfold spinPade
  rw [add_sub_add_left_eq_sub,F_eq_one_sub _ (by positivity)]
  exact pade_geometric_bound _ (rho_pos _ (by positivity)) (rho_range _ (by positivity)).2 n

end Manuscript14.HaarPadeParameterBridge

#print axioms Manuscript14.HaarPadeParameterBridge.rho
#print axioms Manuscript14.HaarPadeParameterBridge.F
#print axioms Manuscript14.HaarPadeParameterBridge.Q
#print axioms Manuscript14.HaarPadeParameterBridge.rho_zero
#print axioms Manuscript14.HaarPadeParameterBridge.rho_range
#print axioms Manuscript14.HaarPadeParameterBridge.rho_pos
#print axioms Manuscript14.HaarPadeParameterBridge.rho_parameter
#print axioms Manuscript14.HaarPadeParameterBridge.rho_quarter
#print axioms Manuscript14.HaarPadeParameterBridge.F_eq_one_sub
#print axioms Manuscript14.HaarPadeParameterBridge.F_pos
#print axioms Manuscript14.HaarPadeParameterBridge.F_le_one
#print axioms Manuscript14.HaarPadeParameterBridge.F_fixed_polynomial
#print axioms Manuscript14.HaarPadeParameterBridge.F_fixed_fraction
#print axioms Manuscript14.HaarPadeParameterBridge.F_fixed_unique
#print axioms Manuscript14.HaarPadeParameterBridge.Q_zero_order
#print axioms Manuscript14.HaarPadeParameterBridge.Q_zero_parameter
#print axioms Manuscript14.HaarPadeParameterBridge.Q_succ
#print axioms Manuscript14.HaarPadeParameterBridge.Q_pos
#print axioms Manuscript14.HaarPadeParameterBridge.Q_le_one
#print axioms Manuscript14.HaarPadeParameterBridge.Q_lower_bound
#print axioms Manuscript14.HaarPadeParameterBridge.Q_continuant
#print axioms Manuscript14.HaarPadeParameterBridge.Q_one
#print axioms Manuscript14.HaarPadeParameterBridge.Q_two
#print axioms Manuscript14.HaarPadeParameterBridge.Q_three
#print axioms Manuscript14.HaarPadeParameterBridge.Q_signed_error
#print axioms Manuscript14.HaarPadeParameterBridge.Q_gap_exact
#print axioms Manuscript14.HaarPadeParameterBridge.Q_even_upper
#print axioms Manuscript14.HaarPadeParameterBridge.Q_odd_lower
#print axioms Manuscript14.HaarPadeParameterBridge.Q_even_odd_enclose
#print axioms Manuscript14.HaarPadeParameterBridge.Q_even_odd_gap
#print axioms Manuscript14.HaarPadeParameterBridge.Q_even_error_enclosure
#print axioms Manuscript14.HaarPadeParameterBridge.Q_odd_error_enclosure
#print axioms Manuscript14.HaarPadeParameterBridge.Q_converges
#print axioms Manuscript14.HaarPadeParameterBridge.Q_jacobi
#print axioms Manuscript14.HaarPadeParameterBridge.Q_jacobi_entry
#print axioms Manuscript14.HaarPadeParameterBridge.spin_F_identity
#print axioms Manuscript14.HaarPadeParameterBridge.spinPade
#print axioms Manuscript14.HaarPadeParameterBridge.spinPade_even_upper
#print axioms Manuscript14.HaarPadeParameterBridge.spinPade_odd_lower
#print axioms Manuscript14.HaarPadeParameterBridge.spinPade_converges
#print axioms Manuscript14.HaarPadeParameterBridge.spinPade_error_bound
