import M15V641Chapter19AnalyticBatch2

/-! Chapter 19: Jacobi quartic and ordinary modular inversion of lambda,
using the actual absolutely summable lattice theta constants. -/
open Complex
namespace M15V641.Chapter19.ThetaQuartic
noncomputable section
open M15V641.Chapter19.Modular
set_option maxHeartbeats 250000


/-- Shift the first coordinate of the odd parity coset. -/
def halfParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  (Equiv.sumCongr (Equiv.refl (ℤ × ℤ))
    (Equiv.prodCongr (Equiv.addRight (-1:ℤ)) (Equiv.refl ℤ))).trans parityEquiv

def halfProduct (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  thetaTerm (1/2) (τ/2) p.1 * thetaTerm (1/2) (τ/2) p.2

def evenProduct (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  thetaTerm (1/2) τ p.1 * thetaTerm 0 τ p.2

def oddProduct (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  thetaTerm 0 τ p.1 * thetaTerm (1/2) τ p.2

theorem half_even (τ : ℂ) (p : ℤ × ℤ) :
    halfProduct τ (halfParityEquiv (Sum.inl p)) = evenProduct τ p := by
  rcases p with ⟨a,b⟩
  change thetaTerm (1/2) (τ/2) (a+b) * thetaTerm (1/2) (τ/2) (a-b) = _
  simp only [thetaTerm,evenProduct,Int.cast_add,Int.cast_sub,← Complex.exp_add]
  congr 1
  ring

theorem half_odd (τ : ℂ) (p : ℤ × ℤ) :
    halfProduct τ (halfParityEquiv (Sum.inr p)) = oddProduct τ p := by
  rcases p with ⟨a,b⟩
  change thetaTerm (1/2) (τ/2) (a+(-1)+b+1) *
    thetaTerm (1/2) (τ/2) (a+(-1)-b) = _
  simp only [thetaTerm,oddProduct,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,← Complex.exp_add]
  congr 1
  ring

theorem even_sum (τ : ℂ) (hτ : 0 < τ.im) :
    (∑' p, evenProduct τ p) = theta (1/2) τ * theta 0 τ := by
  unfold theta evenProduct
  exact (tsum_mul_tsum_of_summable_norm (f := thetaTerm (1/2) τ) (g := thetaTerm 0 τ)
    (summable_norm_iff.2 (theta_summable (1/2) τ hτ))
    (summable_norm_iff.2 (theta_summable 0 τ hτ))).symm

theorem odd_sum (τ : ℂ) (hτ : 0 < τ.im) :
    (∑' p, oddProduct τ p) = theta 0 τ * theta (1/2) τ := by
  unfold theta oddProduct
  exact (tsum_mul_tsum_of_summable_norm (f := thetaTerm 0 τ) (g := thetaTerm (1/2) τ)
    (summable_norm_iff.2 (theta_summable 0 τ hτ))
    (summable_norm_iff.2 (theta_summable (1/2) τ hτ))).symm

theorem theta2_half_duplication (τ : ℂ) (hτ : 0 < τ.im) :
    theta (1/2) (τ/2)^2 = 2 * jacobiTheta τ * theta (1/2) τ := by
  have hhalf : 0 < (τ/2).im := by rw [div_im]; norm_num; linarith
  have hE : Summable (evenProduct τ) :=
    summable_mul_of_summable_norm (summable_norm_iff.2 (theta_summable (1/2) τ hτ))
      (summable_norm_iff.2 (theta_summable 0 τ hτ))
  have hO : Summable (oddProduct τ) :=
    summable_mul_of_summable_norm (summable_norm_iff.2 (theta_summable 0 τ hτ))
      (summable_norm_iff.2 (theta_summable (1/2) τ hτ))
  have hE' : Summable ((halfProduct τ ∘ halfParityEquiv) ∘ Sum.inl) :=
    hE.congr (fun p => (half_even τ p).symm)
  have hO' : Summable ((halfProduct τ ∘ halfParityEquiv) ∘ Sum.inr) :=
    hO.congr (fun p => (half_odd τ p).symm)
  calc
    _ = ∑' p, halfProduct τ p := theta_square (1/2) (τ/2) hhalf
    _ = ∑' p, halfProduct τ (halfParityEquiv p) := (halfParityEquiv.tsum_eq (halfProduct τ)).symm
    _ = (∑' p, evenProduct τ p) + (∑' p, oddProduct τ p) :=
      (Summable.tsum_sum hE' hO').trans (congrArg₂ (· + ·)
        (tsum_congr (half_even τ)) (tsum_congr (half_odd τ)))
    _ = theta (1/2) τ * theta 0 τ + theta 0 τ * theta (1/2) τ :=
      congrArg₂ (· + ·) (even_sum τ hτ) (odd_sum τ hτ)
    _ = _ := by rw [theta_zero]; ring

theorem jacobi_quartic (τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta τ^4 = theta (1/2) τ^4 + theta4 τ^4 := by
  have h2 : 0 < (2*τ).im := by simp [mul_im]; linarith
  have a := theta3_duplication (2*τ) h2
  have b := theta4_duplication (2*τ) h2
  have c := theta2_half_duplication (2*τ) h2
  have he : (2*τ)/2 = τ := by ring
  rw [he] at a b c
  rw [show jacobiTheta τ^4 = (jacobiTheta τ^2)^2 by ring,
      show theta (1/2) τ^4 = (theta (1/2) τ^2)^2 by ring,
      show theta4 τ^4 = (theta4 τ^2)^2 by ring,a,b,c]
  ring

theorem lambda_inversion (τ : ℂ) (hτ : 0 < τ.im) (h3 : jacobiTheta τ ≠ 0) :
    lambda (-1/τ) = 1 - lambda τ := by
  have hn : τ ≠ 0 := by intro h; simp [h] at hτ
  have hfac : (-I*τ)^(1/2:ℂ) ≠ 0 := by
    exact fun h => (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hn) (((cpow_eq_zero_iff _ _).1 h).1)
  unfold lambda
  rw [theta2_inversion τ hn, theta3_inversion τ hτ, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 4 hfac)]
  have h := jacobi_quartic τ hτ
  field_simp [h3]
  linear_combination -h


theorem fricke_theta_quotient (τ : ℂ) (hτ : 0 < τ.im) (h3 : jacobiTheta (τ/2) ≠ 0) :
    lambda (-2/τ) = 1-lambda (τ/2) ∧
    lambda (-2/τ) = theta4 (τ/2)^4/jacobiTheta (τ/2)^4 := by
  have hhalf : 0 < (τ/2).im := by rw [div_im]; norm_num; linarith
  have hn : τ ≠ 0 := by intro h; simp [h] at hτ
  have he : -2/τ = -1/(τ/2) := by field_simp
  refine ⟨by rw [he]; exact lambda_inversion (τ/2) hhalf h3, ?_⟩
  rw [he,lambda_inversion (τ/2) hhalf h3,lambda]
  have h := jacobi_quartic (τ/2) hhalf
  field_simp [h3]
  linear_combination h

theorem j_inversion (τ : ℂ) (hτ : 0 < τ.im) (h3 : jacobiTheta τ ≠ 0) :
    modularJ (-1/τ) = modularJ τ := by
  unfold modularJ
  rw [lambda_inversion τ hτ h3]
  ring

end
end M15V641.Chapter19.ThetaQuartic

#print axioms M15V641.Chapter19.ThetaQuartic.halfParityEquiv
#print axioms M15V641.Chapter19.ThetaQuartic.halfProduct
#print axioms M15V641.Chapter19.ThetaQuartic.evenProduct
#print axioms M15V641.Chapter19.ThetaQuartic.oddProduct
#print axioms M15V641.Chapter19.ThetaQuartic.half_even
#print axioms M15V641.Chapter19.ThetaQuartic.half_odd
#print axioms M15V641.Chapter19.ThetaQuartic.even_sum
#print axioms M15V641.Chapter19.ThetaQuartic.odd_sum
#print axioms M15V641.Chapter19.ThetaQuartic.theta2_half_duplication
#print axioms M15V641.Chapter19.ThetaQuartic.jacobi_quartic
#print axioms M15V641.Chapter19.ThetaQuartic.lambda_inversion
#print axioms M15V641.Chapter19.ThetaQuartic.fricke_theta_quotient
#print axioms M15V641.Chapter19.ThetaQuartic.j_inversion
