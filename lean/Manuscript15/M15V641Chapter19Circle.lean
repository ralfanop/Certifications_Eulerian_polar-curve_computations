import Mathlib

namespace M15V641.Chapter19
noncomputable section

def quotientAt (rho : ℂ) : ℂ := (8-rho)/(4-rho)

def adjacentRational (b z Z : ℂ) : ℂ :=
  1/((1-z)*(b+2-z)*(b+3-z)*Z)

theorem reciprocal_zeta_regular (z Z : ℂ)
    (h0 : 1-z ≠ 0) (h1 : 2-z ≠ 0) (h2 : 3-z ≠ 0) (hZ : Z ≠ 0) :
    1/Z = (1-z)*(2-z)*(3-z)*adjacentRational 0 z Z := by
  unfold adjacentRational
  simp only [zero_add]
  field_simp

theorem adjacent_ratio_regular (b z Z : ℂ)
    (h0 : 1-z ≠ 0) (h1 : b+2-z ≠ 0) (h2 : b+3-z ≠ 0)
    (h3 : b+4-z ≠ 0) (hZ : Z ≠ 0) :
    adjacentRational b z Z / adjacentRational (b+1) z Z = (b+4-z)/(b+2-z) := by
  unfold adjacentRational
  have e1 : b+1+2-z = b+3-z := by ring
  have e2 : b+1+3-z = b+4-z := by ring
  rw [e1,e2]
  field_simp
  ring

theorem quotient_shift (rho : ℂ) (h : 4-rho ≠ 0) :
    quotientAt rho - 1 = 4/(4-rho) := by
  unfold quotientAt
  field_simp
  ring

theorem quotient_inverse (rho : ℂ) (h : 4-rho ≠ 0) :
    rho = 4-4/(quotientAt rho-1) := by
  rw [quotient_shift rho h]
  field_simp

theorem circle_defect (rho : ℂ) (h : 4-rho ≠ 0) :
    Complex.normSq (7*quotientAt rho-11)-16 =
      56*(rho.re-1/2)/Complex.normSq (2-rho/2) := by
  let N := Complex.normSq (4-rho)
  have hn : N ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr h)
  have e : 7*quotientAt rho-11 = (12+4*rho)/(4-rho) := by
    unfold quotientAt
    field_simp
    ring
  have e2 : 2-rho/2 = (4-rho)/2 := by ring
  rw [e, e2, Complex.normSq_div, Complex.normSq_div]
  change Complex.normSq (12+4*rho)/N-16 =
    56*(rho.re-1/2)/(N/Complex.normSq 2)
  have ht : Complex.normSq (2:ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [ht]
  have n1 : Complex.normSq (12+4*rho) =
      (12+4*rho.re)^2+(4*rho.im)^2 := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      pow_two]
  have n2 : N = (4-rho.re)^2+rho.im^2 := by
    dsimp [N]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two]
  rw [n1]
  field_simp
  nlinarith

theorem circle_iff (rho : ℂ) (h : 4-rho ≠ 0) :
    rho.re = 1/2 ↔ ‖quotientAt rho - (11:ℂ)/7‖ = 4/7 := by
  have h1 := circle_defect rho h
  rw [Complex.normSq_eq_norm_sq] at h1
  have e : 7*quotientAt rho-11 = 7*(quotientAt rho-(11:ℂ)/7) := by ring
  rw [e, norm_mul] at h1
  have hn : ‖(7:ℂ)‖ = 7 := by norm_num
  rw [hn] at h1
  have hd : Complex.normSq (2-rho/2) ≠ 0 := by
    apply ne_of_gt
    apply Complex.normSq_pos.mpr
    intro hz
    apply h
    linear_combination 2*hz
  constructor
  · intro hr
    rw [hr, sub_self, mul_zero, zero_div] at h1
    nlinarith [norm_nonneg (quotientAt rho-(11:ℂ)/7)]
  · intro hr
    rw [hr] at h1
    norm_num at h1
    have h2 : 56*(rho.re-1/2) = 0 := by
      have hzero := (div_eq_zero_iff).1 h1.symm
      rcases hzero with hq|hq
      · exact hq
      · exact False.elim (hd hq)
    linarith

/-- Circular equivalence for the concrete Mathlib zeta function and the rational
quotient. The analytic identification of this quotient with the Laurent moments
is a separate proof obligation (Theorem 19.12). -/
theorem rh_iff_rational_circle :
    RiemannHypothesis ↔
      ∀ (rho : ℂ), riemannZeta rho = 0 →
        (¬ ∃ n : ℕ, rho = -2*(n+1)) → rho ≠ 1 →
          ‖quotientAt rho - (11:ℂ)/7‖ = 4/7 := by
  have h4 (rho : ℂ) (hz : riemannZeta rho = 0) : 4-rho ≠ 0 := by
    intro h
    have hh : rho = 4 := by linear_combination -h
    have hn : riemannZeta (4:ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by norm_num)
    exact hn (hh ▸ hz)
  unfold RiemannHypothesis
  constructor
  · intro hr rho hz hn hne
    exact (circle_iff rho (h4 rho hz)).mp (hr rho hz hn hne)
  · intro hr rho hz hn hne
    exact (circle_iff rho (h4 rho hz)).mpr (hr rho hz hn hne)

end
end M15V641.Chapter19

/- Kernel axiom report. -/
#print axioms M15V641.Chapter19.quotientAt
#print axioms M15V641.Chapter19.adjacentRational
#print axioms M15V641.Chapter19.reciprocal_zeta_regular
#print axioms M15V641.Chapter19.adjacent_ratio_regular
#print axioms M15V641.Chapter19.quotient_shift
#print axioms M15V641.Chapter19.quotient_inverse
#print axioms M15V641.Chapter19.circle_defect
#print axioms M15V641.Chapter19.circle_iff
#print axioms M15V641.Chapter19.rh_iff_rational_circle
