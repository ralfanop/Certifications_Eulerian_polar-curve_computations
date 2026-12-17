import Mathlib
noncomputable section
namespace Manuscript17.Dec16CassiniStabiliser
/-! Proposition prop:ext-stabiliser, actual polynomial constraints in
the null hyperplane. The topological unique-cut-point implication and
the induced Lorentz quotient map are inputs here. The coefficients
of the induced linear form and its remaining scale are determined
using explicit null vectors, not by a general theorem of Lie groups. -/
def null (y z r t : ℝ) : Prop := y^2+z^2+r^2=t^2
def sec (y z r t u : ℝ) : Prop := null y z r t ∧ r*u=2*t^2-r^2
def ell (a b c d y z r t : ℝ) := a*y+b*z+c*r+d*t

theorem null_witness_x : null 1 0 0 1 := by norm_num [null]
theorem null_witness_y : null 0 1 0 1 := by norm_num [null]
theorem null_witness_r : null 0 0 1 1 := by norm_num [null]
theorem null_witness_r_negative : null 0 0 (-1) 1 := by norm_num [null]
theorem null_witness_t_negative : null 0 0 1 (-1) := by norm_num [null]
theorem regular_null_witness : null 1 0 1 (Real.sqrt 2) := by
  unfold null
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem section_r_ne_zero (y z r t u : ℝ) (hs : sec y z r t u) (ht : t≠0) : r≠0 := by
  intro hr
  have h := hs.2
  rw [hr] at h
  nlinarith [sq_pos_of_ne_zero ht]
theorem section_recover (y z r t : ℝ) (hn : null y z r t) (hr : r≠0) :
    sec y z r t ((2*t^2-r^2)/r) := by
  refine ⟨hn,?_⟩
  field_simp [hr]
theorem section_u_unique (y z r t u : ℝ) (hs : sec y z r t u) (hr : r≠0) :
    u=(2*t^2-r^2)/r := by
  apply (eq_div_iff hr).2
  linarith [hs.2]
theorem null_omitted_directions (y z t : ℝ) (hn : null y z 0 t) (ht : t≠0) :
    ¬ ∃ u, sec y z 0 t u := by
  rintro ⟨u,hs⟩
  exact section_r_ne_zero y z 0 t u hs ht rfl

theorem null_r_zero_annihilator (a b c d : ℝ)
    (h : ∀ y z t, null y z 0 t → ell a b c d y z 0 t=0) :
    a=0 ∧ b=0 ∧ d=0 := by
  have h1 := h 1 0 1 (by norm_num [null])
  have h2 := h (-1) 0 1 (by norm_num [null])
  have h3 := h 0 1 1 (by norm_num [null])
  simp [ell] at h1 h2 h3
  constructor
  · linarith
  constructor <;> linarith

theorem null_regular_annihilator (a b c d : ℝ)
    (h : ∀ y z r t, null y z r t → r≠0 → ell a b c d y z r t=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have h1 := h 0 0 1 1 (by norm_num [null]) (by norm_num)
  have h2 := h 0 0 1 (-1) (by norm_num [null]) (by norm_num)
  have h3 := h 1 0 1 (Real.sqrt 2) regular_null_witness (by norm_num)
  have h4 := h 0 1 1 (Real.sqrt 2) (by unfold null; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num) (by norm_num)
  simp [ell] at h1 h2 h3 h4
  have hc : c=0 := by linarith
  have hd : d=0 := by linarith
  rw [hc,hd] at h3 h4
  simp at h3 h4
  exact ⟨h3,h4,hc,hd⟩

theorem restricted_action_x (a b c d C : ℝ)
    (h : ∀ y z, y^2+z^2=1 → (a*y+b*z+d)^2=C) :
    (a+d)^2=(-a+d)^2 := by
  have h1 := h 1 0 (by norm_num)
  have h2 := h (-1) 0 (by norm_num)
  simp at h1 h2
  linarith

theorem restricted_action_y (a b c d C : ℝ)
    (h : ∀ y z, y^2+z^2=1 → (a*y+b*z+d)^2=C) :
    (b+d)^2=(-b+d)^2 := by
  have h1 := h 0 1 (by norm_num)
  have h2 := h 0 (-1) (by norm_num)
  simp at h1 h2
  linarith

theorem restricted_action_cross (a b c d C : ℝ)
    (h : ∀ y z, y^2+z^2=1 → (a*y+b*z+d)^2=C) :
    a*d=0 ∧ b*d=0 := by
  have hx := restricted_action_x a b c d C h
  have hy := restricted_action_y a b c d C h
  constructor <;> nlinarith

theorem restricted_action_constant (a b c d C : ℝ) (hd : d≠0)
    (h : ∀ y z, y^2+z^2=1 → (a*y+b*z+d)^2=C) :
    a=0 ∧ b=0 ∧ d^2=C := by
  have hh := restricted_action_cross a b c d C h
  have ha := (mul_eq_zero.mp hh.1).resolve_right hd
  have hb := (mul_eq_zero.mp hh.2).resolve_right hd
  have h1 := h 1 0 (by norm_num)
  simpa [ha,hb] using And.intro ha (And.intro hb h1)

theorem time_row_nonzero (a b c d : ℝ) (h : a^2+b^2+c^2-d^2= -1) : d≠0 := by
  intro hd
  rw [hd] at h
  nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
theorem time_row_unit (a b c d : ℝ) (ha : a=0) (hb : b=0) (hc : c=0)
    (h : a^2+b^2+c^2-d^2= -1) : d^2=1 := by
  rw [ha,hb,hc] at h
  nlinarith
theorem unit_sign (d : ℝ) (h : d^2=1) : d=1 ∨ d= -1 := by
  have hh : (d-1)*(d+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hh with hh | hh
  · left; linarith
  · right; linarith

theorem section_scale_recovery (ε c δ : ℝ) (he : ε^2=1) (hd : δ^2=1)
    (h : ε*c*2=2*δ^2) : c=ε := by
  have hh : ε*c=1 := by linarith
  have hn : ε≠0 := by intro hz; simp [hz] at he
  apply mul_left_cancel₀ hn
  nlinarith

theorem section_action_linear_zero (ε a b c d y z r t : ℝ) (he : ε^2=1)
    (hr : r≠0)
    (h : ε*ε*(2*t^2-r^2)+ε*r*ell a b c d y z r t=2*t^2-r^2) :
    ell a b c d y z r t=0 := by
  have hn : ε≠0 := by intro hz; simp [hz] at he
  have hh : ε*r*ell a b c d y z r t=0 := by
    rw [← pow_two,he,one_mul] at h
    linarith
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hn hr)

theorem section_action_annihilator (ε a b c d : ℝ) (he : ε^2=1)
    (h : ∀ y z r t, null y z r t → r≠0 →
      ε*ε*(2*t^2-r^2)+ε*r*ell a b c d y z r t=2*t^2-r^2) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  apply null_regular_annihilator a b c d
  intro y z r t hn hr
  exact section_action_linear_zero ε a b c d y z r t he hr (h y z r t hn hr)

theorem orthogonal_plane_square (a b c d y z : ℝ)
    (ha : a^2+c^2=1) (hb : b^2+d^2=1) (hc : a*b+c*d=0) :
    (a*y+b*z)^2+(c*y+d*z)^2=y^2+z^2 := by
  linear_combination y^2*ha+z^2*hb+2*y*z*hc

theorem stabiliser_preserves_null (a b c d ε δ y z r t : ℝ)
    (ha : a^2+c^2=1) (hb : b^2+d^2=1) (hc : a*b+c*d=0)
    (he : ε^2=1) (hd : δ^2=1) (hn : null y z r t) :
    null (a*y+b*z) (c*y+d*z) (ε*r) (δ*t) := by
  unfold null at *
  rw [mul_pow,mul_pow,he,hd,one_mul,one_mul,orthogonal_plane_square a b c d y z ha hb hc]
  exact hn

theorem stabiliser_preserves_section (a b c d ε δ y z r t u : ℝ)
    (ha : a^2+c^2=1) (hb : b^2+d^2=1) (hc : a*b+c*d=0)
    (he : ε^2=1) (hd : δ^2=1) (hs : sec y z r t u) :
    sec (a*y+b*z) (c*y+d*z) (ε*r) (δ*t) (ε*u) := by
  refine ⟨stabiliser_preserves_null a b c d ε δ y z r t ha hb hc he hd hs.1,?_⟩
  rw [show ε*r*(ε*u)=ε^2*(r*u) by ring,he,one_mul,mul_pow,mul_pow,he,hd,one_mul,one_mul]
  exact hs.2
#print axioms null_witness_x
#print axioms null_witness_y
#print axioms null_witness_r
#print axioms null_witness_r_negative
#print axioms null_witness_t_negative
#print axioms regular_null_witness
#print axioms section_r_ne_zero
#print axioms section_recover
#print axioms section_u_unique
#print axioms null_omitted_directions
#print axioms null_r_zero_annihilator
#print axioms null_regular_annihilator
#print axioms restricted_action_x
#print axioms restricted_action_y
#print axioms restricted_action_cross
#print axioms restricted_action_constant
#print axioms time_row_nonzero
#print axioms time_row_unit
#print axioms unit_sign
#print axioms section_scale_recovery
#print axioms section_action_linear_zero
#print axioms section_action_annihilator
#print axioms orthogonal_plane_square
#print axioms stabiliser_preserves_null
#print axioms stabiliser_preserves_section
end Manuscript17.Dec16CassiniStabiliser
