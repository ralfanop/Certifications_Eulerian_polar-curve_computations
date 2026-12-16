import Mathlib
noncomputable section
namespace Manuscript17.Dec16ReciprocalDefects
/-! §6.4, prop:reciprocal-general: local defect accounting and the actual
example Q(t)=27t²(1-t)/4, P=Q². The classical semigroup formula,
intersection multiplicity, irreducibility criterion, and genus theorem
are inputs. This module does not assert their analytic hypotheses
for arbitrary algebraic curves. -/
def delta (e f : ℕ) : ℚ :=
  ((e:ℚ)*(f:ℚ)-(e:ℚ)-(f:ℚ)+(Nat.gcd e f:ℚ))/2

theorem delta_branch_accounting (e f d a b : ℚ)
    (he : e=d*a) (hf : f=d*b) :
    d*((a-1)*(b-1)/2)+d*(d-1)/2*(a*b) =
      (e*f-e-f+d)/2 := by
  rw [he,hf]; ring

theorem delta_reduced_indices (e f d a b : ℕ)
    (hd : Nat.gcd e f=d) (he : e=d*a) (hf : f=d*b) :
    (d:ℚ)*(((a:ℚ)-1)*((b:ℚ)-1)/2)+
      (d:ℚ)*((d:ℚ)-1)/2*((a:ℚ)*(b:ℚ)) = delta e f := by
  unfold delta
  rw [hd,he,hf]
  push_cast
  ring

theorem delta_symmetric (e f : ℕ) : delta e f=delta f e := by
  unfold delta
  rw [Nat.gcd_comm e f]
  ring

theorem delta_simple_boundary (m : ℕ) : delta 1 m=0 := by
  simp [delta]
theorem delta_ordinary_node : delta 2 2=1 := by norm_num [delta]
theorem delta_double_cubic_boundary : delta 2 3=1 := by norm_num [delta]
theorem delta_example_boundary_sum : 2*(delta 2 3+delta 1 3)=2 := by
  rw [delta_double_cubic_boundary,delta_simple_boundary]; norm_num

def Q (z : ℂ) := 27/4*z^2*(1-z)
def DQ (z : ℂ) := 27/4*z*(2-3*z)
def P (z : ℂ) := Q z^2
def Qh (z w : ℂ) := 27/4*z^2*(w-z)

theorem Q_derivative (z : ℂ) : HasDerivAt Q (DQ z) z := by
  unfold Q DQ
  convert (((hasDerivAt_id z).pow 2).const_mul (27/4:ℂ)).mul
    ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)) using 1
  · funext q
    simp [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,id_eq] <;> ring
  · simp [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,id_eq] <;> ring

theorem Q_zero_locus (z : ℂ) : Q z=0 ↔ z=0 ∨ z=1 := by
  unfold Q
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · left; exact (mul_eq_zero.mp (by simpa [pow_two] using h : z*z=0)).elim id id
    · right; linear_combination -h
  · rintro (rfl | rfl) <;> norm_num

theorem Q_critical_locus (z : ℂ) : DQ z=0 ↔ z=0 ∨ z=2/3 := by
  unfold DQ
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · exact Or.inl h
    · right; linear_combination -(1/3:ℂ)*h
  · rintro (rfl | rfl) <;> norm_num

theorem Q_critical_values : Q 0=0 ∧ Q (2/3)=1 := by norm_num [Q]
theorem Q_critical_nonzero (z : ℂ) (h : DQ z=0) (hn : Q z ≠ 0) :
    z=2/3 := by
  rcases (Q_critical_locus z).mp h with hz | hz
  · exact False.elim (hn (by rw [hz,Q_critical_values.1]))
  · exact hz

theorem Q_fibre_one (z : ℂ) : Q z-1= -(27/4)*(z-2/3)^2*(z+1/3) := by
  unfold Q; ring

theorem Q_reciprocal_components (z w : ℂ) :
    P z*P w-1=(Q z*Q w-1)*(Q z*Q w+1) := by
  unfold P; ring
theorem Q_component_locus (z w : ℂ) :
    P z*P w=1 ↔ Q z*Q w=1 ∨ Q z*Q w= -1 := by
  have he := Q_reciprocal_components z w
  constructor
  · intro h
    rw [h,sub_self] at he
    rcases mul_eq_zero.mp he.symm with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · rintro (h | h)
    · rw [h] at he; linear_combination he
    · rw [h] at he; linear_combination he

theorem Q_component_nonzero (z w ω : ℂ) (h : Q z*Q w=ω) (hω : ω ≠ 0) :
    Q z ≠ 0 ∧ Q w ≠ 0 := by
  constructor
  · intro hz; apply hω; rw [← h,hz,zero_mul]
  · intro hw; apply hω; rw [← h,hw,mul_zero]

theorem Q_singular_pair (z w ω : ℂ) (h : Q z*Q w=ω) (hω : ω ≠ 0)
    (hz : DQ z*Q w=0) (hw : Q z*DQ w=0) :
    z=2/3 ∧ w=2/3 ∧ ω=1 := by
  have hn := Q_component_nonzero z w ω h hω
  have hz' := Q_critical_nonzero z ((mul_eq_zero.mp hz).resolve_right hn.2) hn.1
  have hw' := Q_critical_nonzero w ((mul_eq_zero.mp hw).resolve_left hn.1) hn.2
  refine ⟨hz',hw',?_⟩
  rw [hz',hw',Q_critical_values.2,one_mul] at h
  exact h.symm

theorem Q_negative_smooth_affine (z w : ℂ) (h : Q z*Q w= -1) :
    ¬(DQ z*Q w=0 ∧ Q z*DQ w=0) := by
  rintro ⟨hz,hw⟩
  have h' := Q_singular_pair z w (-1) h (by norm_num) hz hw
  norm_num at h'

theorem Q_positive_unique_singular (z w : ℂ) :
    Q z*Q w=1 ∧ DQ z*Q w=0 ∧ Q z*DQ w=0 ↔ z=2/3 ∧ w=2/3 := by
  constructor
  · rintro ⟨h,hz,hw⟩
    have h' := Q_singular_pair z w 1 h (by norm_num) hz hw
    exact ⟨h'.1,h'.2.1⟩
  · rintro ⟨rfl,rfl⟩
    norm_num [Q,DQ]

theorem Q_local_at_one (v : ℂ) : Q (1+v)= -(27/4)*v*(1+v)^2 := by
  unfold Q; ring

theorem Q_local_critical (v : ℂ) : Q (2/3+v)=1-(27/4)*v^2*(1+v) := by
  unfold Q; ring

theorem Q_local_node_expansion (u v : ℂ) :
    Q (2/3+u)*Q (2/3+v)-1 =
      -(27/4)*(u^2+v^2)-(27/4)*(u^3+v^3)+
        (27/4)^2*u^2*v^2*(1+u)*(1+v) := by
  rw [Q_local_critical,Q_local_critical]
  ring

theorem Q_infinity_chart (w : ℂ) (hw : w ≠ 0) :
    w^3*Q (1/w)=Qh 1 w := by
  unfold Q Qh
  field_simp [hw]
  <;> ring

theorem Q_infinity_unit : Qh 1 0= -(27/4) ∧ Qh 1 0 ≠ 0 := by norm_num [Qh]

theorem example_component_genera (gPlus gMinus : ℚ)
    (hp : gPlus=(3-1)^2-2*(delta 2 3+delta 1 3)-delta 2 2)
    (hm : gMinus=(3-1)^2-2*(delta 2 3+delta 1 3)) :
    gPlus=1 ∧ gMinus=2 := by
  rw [delta_example_boundary_sum,delta_ordinary_node] at hp
  rw [delta_example_boundary_sum] at hm
  norm_num at hp hm
  exact ⟨hp,hm⟩
#print axioms delta_branch_accounting
#print axioms delta_reduced_indices
#print axioms delta_symmetric
#print axioms delta_simple_boundary
#print axioms delta_ordinary_node
#print axioms delta_double_cubic_boundary
#print axioms delta_example_boundary_sum
#print axioms Q_derivative
#print axioms Q_zero_locus
#print axioms Q_critical_locus
#print axioms Q_critical_values
#print axioms Q_critical_nonzero
#print axioms Q_fibre_one
#print axioms Q_reciprocal_components
#print axioms Q_component_locus
#print axioms Q_component_nonzero
#print axioms Q_singular_pair
#print axioms Q_negative_smooth_affine
#print axioms Q_positive_unique_singular
#print axioms Q_local_at_one
#print axioms Q_local_critical
#print axioms Q_local_node_expansion
#print axioms Q_infinity_chart
#print axioms Q_infinity_unit
#print axioms example_component_genera
end Manuscript17.Dec16ReciprocalDefects
