import Mathlib

/-! M17, m17-markoff-intersections, m17-fricke-cover, m17-fricke-j.
Classical Fricke, Riemann--Hurwitz and Legendre invariant theorems are
not reproved; this is the particular trace-section algebra and its real loci. -/
noncomputable section
namespace Manuscript17.Dec16Fricke

def dR (X : ℝ) := X^2-4
def dQ (X τ : ℝ) := (τ^2-4)*X^2-4*τ^2
def Rpoly (X lam : ℝ) := lam^2-X*lam+1
def Qpoly (X τ Z : ℝ) := Z^2-τ*X*Z+X^2+τ^2
def crit (τ : ℝ) := 2*τ/Real.sqrt (τ^2-4)
def ell (τ : ℝ) := 4/τ^2
def jLeg (l : ℝ) := 256*(l^2-l+1)^3/(l^2*(1-l)^2)

theorem lagrange_spin_difference (μ : ℝ) (h : μ ≠ 0) :
    (9-4/μ^2)-(3*μ+2) = -(μ-1)*(μ-2)*(3*μ+2)/μ^2 := by
  field_simp
  <;> ring

theorem lagrange_spin_coincidence (μ : ℝ) (h : 0 < μ) :
    9-4/μ^2 = 3*μ+2 ↔ μ = 1 ∨ μ = 2 := by
  have hμ : μ ≠ 0 := h.ne'
  have hf := lagrange_spin_difference μ hμ
  constructor
  · intro he
    rw [he, sub_self] at hf
    have hz : -(μ-1)*(μ-2)*(3*μ+2) = 0 := by
      have := (div_eq_zero_iff.mp hf.symm)
      rcases this with hz | hz
      · exact hz
      · exact False.elim ((pow_ne_zero 2 hμ) hz)
    have hp : 3*μ+2 ≠ 0 := by positivity
    rcases mul_eq_zero.mp hz with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · left; linarith
      · right; linarith
    · exact False.elim (hp hz)
  · rintro (rfl | rfl) <;> norm_num

theorem R_square_coordinate (X lam : ℝ) :
    (2*lam-X)^2-dR X = 4*Rpoly X lam := by
  unfold dR Rpoly
  ring

theorem Q_square_coordinate (X τ Z : ℝ) :
    (2*Z-τ*X)^2-dQ X τ = 4*Qpoly X τ Z := by
  unfold dQ Qpoly
  ring

theorem R_branch_locus (X : ℝ) : dR X = 0 ↔ X = 2 ∨ X = -2 := by
  unfold dR
  constructor
  · intro h
    have he : (X-2)*(X+2)=0 := by nlinarith
    rcases mul_eq_zero.mp he with he | he
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem critical_denominator_pos (τ : ℝ) (h : 2 < τ) :
    0 < τ^2-4 := by nlinarith

theorem critical_square (τ : ℝ) (h : 2 < τ) :
    crit τ^2 = 4*τ^2/(τ^2-4) := by
  have hp := critical_denominator_pos τ h
  unfold crit
  rw [div_pow, Real.sq_sqrt hp.le]
  ring

theorem critical_gt_two (τ : ℝ) (h : 2 < τ) : 2 < crit τ := by
  have hp := critical_denominator_pos τ h
  have hc : 0 < crit τ := by unfold crit; positivity
  have hs := critical_square τ h
  have hb : 4 < 4*τ^2/(τ^2-4) := (lt_div_iff₀ hp).2 (by ring_nf; linarith)
  rw [← hs] at hb
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ crit τ+2 by positivity)]

theorem Q_branch_positive (τ : ℝ) (h : 2 < τ) : dQ (crit τ) τ = 0 := by
  unfold dQ
  rw [critical_square τ h]
  field_simp [(critical_denominator_pos τ h).ne']
  <;> ring

theorem Q_branch_negative (τ : ℝ) (h : 2 < τ) : dQ (-crit τ) τ = 0 := by
  simpa only [dQ, neg_sq] using Q_branch_positive τ h

theorem Q_at_R_branches (τ : ℝ) : dQ 2 τ = -16 ∧ dQ (-2) τ = -16 := by
  constructor <;> unfold dQ <;> ring

theorem R_at_Q_branch (τ : ℝ) (h : 2 < τ) : 0 < dR (crit τ) := by
  unfold dR
  have hc := critical_gt_two τ h
  nlinarith

theorem Q_branch_locus (X τ : ℝ) (h : 2 < τ) :
    dQ X τ = 0 ↔ X = crit τ ∨ X = -crit τ := by
  have hp := critical_denominator_pos τ h
  have hc := Q_branch_positive τ h
  unfold dQ at hc ⊢
  constructor
  · intro hz
    have he : (τ^2-4)*(X^2-crit τ^2)=0 := by nlinarith
    have hsq := (mul_eq_zero.mp he).resolve_left hp.ne'
    have hf : (X-crit τ)*(X+crit τ)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with hf | hf
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · exact hc
    · rw [neg_sq]; exact hc

theorem critical_three (c : ℝ) (hc : c = crit 3) : c/3 = 2/Real.sqrt 5 := by
  rw [hc]
  unfold crit
  norm_num
  ring

theorem joint_quartic_pullback (τ l : ℝ) (hl : l ≠ 0) :
    l^2*dQ (l+1/l) τ =
      (τ^2-4)*l^4-2*(τ^2+4)*l^2+τ^2-4 := by
  unfold dQ
  field_simp
  <;> ring

theorem branch_radius_sq (τ : ℝ) (h : 2 < τ) :
    (Real.sqrt ((τ+2)/(τ-2)))^2 = (τ+2)/(τ-2) := by
  exact Real.sq_sqrt (by positivity)

theorem quartic_factorisation (τ l : ℝ) (h : 2 < τ) :
    (τ^2-4)*l^4-2*(τ^2+4)*l^2+τ^2-4 =
      (τ^2-4)*(l^2-(τ+2)/(τ-2))*(l^2-(τ-2)/(τ+2)) := by
  have ha : τ-2 ≠ 0 := by linarith
  have hb : τ+2 ≠ 0 := by linarith
  field_simp
  <;> ring

theorem cross_ratio (τ : ℝ) (h : 2 < τ) :
    (((τ+2)/(τ-2)-1)/((τ+2)/(τ-2)+1))^2 = ell τ := by
  have ha : τ-2 ≠ 0 := by linarith
  have hb : τ ≠ 0 := by positivity
  have hc : (τ+2)/(τ-2)+1 ≠ 0 := by positivity
  have hr : ((τ+2)/(τ-2)-1)/((τ+2)/(τ-2)+1) = 2/τ := by
    apply (div_eq_iff hc).2
    field_simp [ha, hb]
    <;> ring
  rw [hr]
  unfold ell
  rw [div_pow]
  norm_num

theorem ell_in_interval (τ : ℝ) (h : 2 < τ) : 0 < ell τ ∧ ell τ < 1 := by
  unfold ell
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < τ^2)).2
    nlinarith

theorem legendre_symmetry (l : ℝ) : jLeg (1-l) = jLeg l := by
  unfold jLeg
  congr 1 <;> ring

theorem j_three : jLeg (ell 3) = 3631696/2025 := by
  norm_num [jLeg, ell]

theorem j_1728_numerator (l : ℝ) :
    256*(l^2-l+1)^3-1728*l^2*(1-l)^2 =
      64*(l-2)^2*(l+1)^2*(2*l-1)^2 := by ring

theorem j_1728_unique (l : ℝ) (hl : 0 < l) (hu : l < 1) :
    jLeg l = 1728 ↔ l = 1/2 := by
  constructor
  · intro hj
    have hd : 0 < l^2*(1-l)^2 := by positivity
    have he := (div_eq_iff hd.ne').mp hj
    have hz := j_1728_numerator l
    rw [show 256*(l^2-l+1)^3-1728*l^2*(1-l)^2 = 0 by nlinarith only [he]] at hz
    have ha : 64*(l-2)^2*(l+1)^2 ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith))) (pow_ne_zero 2 (by linarith))
    have hb := (mul_eq_zero.mp hz.symm).resolve_left ha
    nlinarith
  · rintro rfl
    norm_num [jLeg]

theorem j_8000_numerator (l : ℝ) :
    256*(l^2-l+1)^3-8000*l^2*(1-l)^2 =
      64*(l^2-6*l+1)*(l^2+4*l-4)*(4*l^2-4*l-1) := by ring

theorem j_8000_quadratic_locus (l : ℝ) (hl : 0 < l) (hu : l < 1) :
    jLeg l = 8000 ↔ l^2-6*l+1 = 0 ∨ l^2+4*l-4 = 0 := by
  have hd : 0 < l^2*(1-l)^2 := by positivity
  have hbad : 4*l^2-4*l-1 ≠ 0 := by
    have hh := mul_pos hl (sub_pos.mpr hu)
    nlinarith
  unfold jLeg
  rw [div_eq_iff hd.ne']
  constructor
  · intro he
    have hz := j_8000_numerator l
    have hz' : 64*(l^2-6*l+1)*(l^2+4*l-4)*(4*l^2-4*l-1) = 0 := by
      rw [← hz]
      linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hbad) with hh | hh
    · left; exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    · exact Or.inr hh
  · rintro (ha | hb)
    · have hz := j_8000_numerator l
      rw [ha, mul_zero, zero_mul, zero_mul] at hz
      nlinarith only [hz]
    · have hz := j_8000_numerator l
      rw [hb, mul_zero, zero_mul] at hz
      nlinarith only [hz]
#print axioms lagrange_spin_difference
#print axioms lagrange_spin_coincidence
#print axioms R_square_coordinate
#print axioms Q_square_coordinate
#print axioms R_branch_locus
#print axioms critical_denominator_pos
#print axioms critical_square
#print axioms critical_gt_two
#print axioms Q_branch_positive
#print axioms Q_branch_negative
#print axioms Q_at_R_branches
#print axioms R_at_Q_branch
#print axioms Q_branch_locus
#print axioms critical_three
#print axioms joint_quartic_pullback
#print axioms branch_radius_sq
#print axioms quartic_factorisation
#print axioms cross_ratio
#print axioms ell_in_interval
#print axioms legendre_symmetry
#print axioms j_three
#print axioms j_1728_numerator
#print axioms j_1728_unique
#print axioms j_8000_numerator
#print axioms j_8000_quadratic_locus
end Manuscript17.Dec16Fricke
