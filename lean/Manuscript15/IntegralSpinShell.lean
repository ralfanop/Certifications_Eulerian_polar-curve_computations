import Mathlib
/-! M15 20261215 DEDEKIND_COMPLETE, thm:ph-shell-holonomy,
cor:ph-shell-lagrange, prop:ph-krein-shell, prop:ph-lattice-energy
and prop:ph-frame-inertia. Scalar/coordinate proofs only: no proof of the
classical hyperbolic distance formula, spin connection, or Jacobi construction. -/
noncomputable section
namespace Manuscript15.IntegralSpinShell

def gramTrace (a b c d : ℤ) : ℤ := a^2+b^2+c^2+d^2
def gramOff (a b c d : ℤ) : ℤ := a*b+c*d
def gramLeft (a c : ℤ) : ℤ := a^2+c^2
def gramRight (b d : ℤ) : ℤ := b^2+d^2

theorem gram_determinant (a b c d : ℤ) (h : a*d-b*c=1) :
    gramLeft a c*gramRight b d-gramOff a b c d ^ 2=1 := by
  unfold gramLeft gramRight gramOff
  calc
    _=(a*d-b*c)^2 := by ring
    _=1 := by rw [h]; norm_num

theorem gram_trace_sum (a b c d : ℤ) :
    gramTrace a b c d=gramLeft a c+gramRight b d := by
  unfold gramTrace gramLeft gramRight
  ring

theorem gram_left_positive (a b c d : ℤ) (h : a*d-b*c=1) :
    0<gramLeft a c := by
  unfold gramLeft
  by_contra! hn
  have ha : a=0 := by nlinarith [sq_nonneg c]
  have hc : c=0 := by nlinarith [sq_nonneg a]
  simp [ha,hc] at h

theorem gram_right_positive (a b c d : ℤ) (h : a*d-b*c=1) :
    0<gramRight b d := by
  unfold gramRight
  by_contra! hn
  have hb : b=0 := by nlinarith [sq_nonneg d]
  have hd : d=0 := by nlinarith [sq_nonneg b]
  simp [hb,hd] at h

theorem gram_trace_min (a b c d : ℤ) (h : a*d-b*c=1) :
    2≤gramTrace a b c d := by
  rw [gram_trace_sum]
  have h₁ := gram_left_positive a b c d h
  have h₂ := gram_right_positive a b c d h
  omega

theorem trace_two_square (a b c d : ℤ) (h : a*d-b*c=1)
    (ht : gramTrace a b c d=2) :
    gramLeft a c=1 ∧ gramRight b d=1 ∧ gramOff a b c d=0 := by
  rw [gram_trace_sum] at ht
  have h₁ := gram_left_positive a b c d h
  have h₂ := gram_right_positive a b c d h
  have hl : gramLeft a c=1 := by omega
  have hr : gramRight b d=1 := by omega
  have hd := gram_determinant a b c d h
  rw [hl,hr] at hd
  exact ⟨hl,hr,by nlinarith⟩

theorem first_shell_four (A B C : ℤ) (ha : 0<A) (hc : 0<C)
    (hdet : A*C-B^2=1) (htr : A+C=3) :
    (A=1 ∧ C=2 ∧ (B=1 ∨ B= -1)) ∨
    (A=2 ∧ C=1 ∧ (B=1 ∨ B= -1)) := by
  have hc' : (A=1 ∧ C=2) ∨ (A=2 ∧ C=1) := by omega
  rcases hc' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    refine ⟨rfl,rfl,?_⟩
    have hz : (B-1)*(B+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h <;> omega
  · right
    refine ⟨rfl,rfl,?_⟩
    have hz : (B-1)*(B+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h <;> omega

theorem first_shell_shears (A B C : ℤ)
    (h : (A=1 ∧ C=2 ∧ (B=1 ∨ B= -1)) ∨
      (A=2 ∧ C=1 ∧ (B=1 ∨ B= -1))) :
    ∃ a b c d : ℤ, a*d-b*c=1 ∧ gramLeft a c=A ∧
      gramRight b d=C ∧ gramOff a b c d=B := by
  rcases h with ⟨rfl,rfl,rfl | rfl⟩ | ⟨rfl,rfl,rfl | rfl⟩
  · exact ⟨1,1,0,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,-1,0,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,0,1,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,0,-1,1,by decide,by decide,by decide,by decide⟩

theorem first_nonzero_trace (a b c d : ℤ) (h : a*d-b*c=1)
    (hneq : gramTrace a b c d≠2) : 3≤gramTrace a b c d := by
  have ht := gram_trace_min a b c d h
  omega

theorem first_shell_char_poly (A B C x : ℝ) (hdet : A*C-B^2=1)
    (htrace : A+C=3) : (x-A)*(x-C)-B^2=x^2-3*x+1 := by
  linear_combination hdet-x*htrace

theorem golden_eigenvalues (x : ℝ) (h : x^2-3*x+1=0) :
    x=(3+Real.sqrt 5)/2 ∨ x=(3-Real.sqrt 5)/2 := by
  have hs := Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
  have hz : (x-(3+Real.sqrt 5)/2)*(x-(3-Real.sqrt 5)/2)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · left; linarith
  · right; linarith

theorem golden_eigenvalue_product :
    ((3+Real.sqrt 5)/2)*((3-Real.sqrt 5)/2)=1 := by
  nlinarith [Real.sq_sqrt (by norm_num : 0≤(5:ℝ))]

theorem golden_perimeter_from_radius (r : ℝ) (hr : 0<r)
    (h : Real.cosh r=3/2) :
    2*Real.pi*Real.sinh r=Real.pi*Real.sqrt 5 := by
  have hs := Real.cosh_sq_sub_sinh_sq r
  rw [h] at hs
  have hp : 0<Real.sinh r := Real.sinh_pos_iff.mpr hr
  have h5 := Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
  have hz : (2*Real.sinh r-Real.sqrt 5)*(2*Real.sinh r+Real.sqrt 5)=0 := by nlinarith
  have he : 2*Real.sinh r=Real.sqrt 5 := by
    rcases mul_eq_zero.mp hz with hh | hh
    · linarith
    · linarith [Real.sqrt_nonneg 5]
  linear_combination Real.pi*he

def angularSq (m : ℝ) := (m-2)/(m+2)

theorem shell_angular_sq_nonnegative (m : ℝ) (hm : 2 ≤ m) :
    0 ≤ angularSq m := by
  unfold angularSq
  exact div_nonneg (by linarith) (by linarith)

theorem shell_angular_sq_lt_one (m : ℝ) (hm : 2 < m) :
    angularSq m < 1 := by
  unfold angularSq
  exact (div_lt_iff₀ (by linarith : 0 < m+2)).2 (by linarith)

theorem shell_angular_first :
    Real.sqrt (angularSq 3)=1/Real.sqrt 5 := by
  unfold angularSq
  norm_num <;> rw [Real.sqrt_div (by norm_num : 0≤(1:ℝ)),Real.sqrt_one]

theorem shell_angular_phase (m : ℝ) (hm : 2 < m) :
    2*Real.pi*angularSq m/(1-angularSq m)=Real.pi*(m-2)/2 := by
  have h := shell_angular_sq_lt_one m hm
  have hn : 1 - angularSq m ≠ 0 := by linarith
  apply (div_eq_iff hn).2
  unfold angularSq
  field_simp [show m+2 ≠ 0 by linarith] <;> ring

theorem square_trace_bound (A B C : ℝ) (ha : 0<A) (hc : 0<C)
    (h : A*C-B^2=1) : 2≤A+C := by
  have hsq : 4≤(A+C)^2 := by nlinarith [sq_nonneg (A-C),sq_nonneg B]
  by_contra! hn
  nlinarith [mul_pos (show 0<2-(A+C) by linarith) (show 0<2+(A+C) by linarith)]

theorem square_trace_equality (A B C : ℝ) (ha : 0<A) (hc : 0<C)
    (h : A*C-B^2=1) (ht : A+C=2) : A=1 ∧ C=1 ∧ B=0 := by
  have he : (A-C)^2+4*B^2=0 := by nlinarith [congrArg (fun x : ℝ => x^2) ht]
  have hAC : A=C := by nlinarith [sq_nonneg B]
  have hb : B=0 := by nlinarith [sq_nonneg (A-C)]
  exact ⟨by linarith,by linarith,hb⟩

theorem trace_metric_split (a b c d : ℝ) :
    2*(a^2+b^2+c^2+d^2)=
    2*(a^2+d^2+2*((b+c)/2)^2)+4*((c-b)/2)^2 := by ring

theorem trace_vertical_inertia (α x y : ℝ) (hy : y≠0) :
    4*(2*α-x/(2*y))^2=16*(α-x/(4*y))^2 := by
  field_simp [hy] <;> ring

theorem full_coframe_trace (α x y dy : ℝ) (hy : y≠0) :
    (dy/y)^2+(x/y)^2+4*(2*α-x/(2*y))^2=
    (x^2+dy^2)/y^2+16*(α-x/(4*y))^2 := by
  field_simp [hy] <;> ring

theorem spin_return_radius_discrete (m : ℕ) (x : ℝ)
    (h : Real.pi/2*(2*x-1)=(2*(m:ℝ)+1)*Real.pi) :
    x=(4*(m:ℝ)+3)/2 := by
  have hp : Real.pi≠0 := Real.pi_ne_zero
  have hh : ((2*x-1)/2)*Real.pi=(2*(m:ℝ)+1)*Real.pi := by linear_combination h
  have he := mul_right_cancel₀ hp hh
  linarith

end Manuscript15.IntegralSpinShell

#print axioms Manuscript15.IntegralSpinShell.gram_determinant
#print axioms Manuscript15.IntegralSpinShell.gram_trace_sum
#print axioms Manuscript15.IntegralSpinShell.gram_left_positive
#print axioms Manuscript15.IntegralSpinShell.gram_right_positive
#print axioms Manuscript15.IntegralSpinShell.gram_trace_min
#print axioms Manuscript15.IntegralSpinShell.trace_two_square
#print axioms Manuscript15.IntegralSpinShell.first_shell_four
#print axioms Manuscript15.IntegralSpinShell.first_shell_shears
#print axioms Manuscript15.IntegralSpinShell.first_nonzero_trace
#print axioms Manuscript15.IntegralSpinShell.first_shell_char_poly
#print axioms Manuscript15.IntegralSpinShell.golden_eigenvalues
#print axioms Manuscript15.IntegralSpinShell.golden_eigenvalue_product
#print axioms Manuscript15.IntegralSpinShell.golden_perimeter_from_radius
#print axioms Manuscript15.IntegralSpinShell.shell_angular_sq_nonnegative
#print axioms Manuscript15.IntegralSpinShell.shell_angular_sq_lt_one
#print axioms Manuscript15.IntegralSpinShell.shell_angular_first
#print axioms Manuscript15.IntegralSpinShell.shell_angular_phase
#print axioms Manuscript15.IntegralSpinShell.square_trace_bound
#print axioms Manuscript15.IntegralSpinShell.square_trace_equality
#print axioms Manuscript15.IntegralSpinShell.trace_metric_split
#print axioms Manuscript15.IntegralSpinShell.trace_vertical_inertia
#print axioms Manuscript15.IntegralSpinShell.full_coframe_trace
#print axioms Manuscript15.IntegralSpinShell.spin_return_radius_discrete
