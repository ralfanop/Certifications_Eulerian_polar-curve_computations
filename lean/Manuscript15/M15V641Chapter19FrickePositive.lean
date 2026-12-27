import M15V641Chapter19AnalyticBatch2
open Complex
namespace M15V641.Chapter19.FrickePositive
noncomputable section
open M15V641.Chapter19.Modular
set_option maxHeartbeats 500000

/-- The complete theta identity on the imaginary ray, with the two
nonzero denominators supplied by actual series positivity. -/
theorem fricke_imaginary (y : ℝ) (hy : 0 < y) :
    lambda (-2/(I*(y:ℂ))) =
      ((1-theta (1/2) (I*(y:ℂ))^2/jacobiTheta (I*(y:ℂ))^2)/
      (1+theta (1/2) (I*(y:ℂ))^2/jacobiTheta (I*(y:ℂ))^2))^2 := by
  have hτ : 0 < (I*(y:ℂ)).im := by simpa [mul_im] using hy
  obtain ⟨r, hr, he⟩ := theta_imaginary_positive 0 y hy
  have h3 : jacobiTheta (I*(y:ℂ)) ≠ 0 := by
    rw [← theta_zero, ← ofReal_zero, he]
    exact ofReal_ne_zero.2 hr.ne'
  obtain ⟨r',hr',he'⟩ := theta_imaginary_positive 0 (y/2) (by linarith)
  have hh : jacobiTheta (I*(y:ℂ)/2) ≠ 0 := by
    rw [show I*(y:ℂ)/2 = I*((y/2:ℝ):ℂ) by push_cast; ring,
      ← theta_zero, ← ofReal_zero, he']
    exact ofReal_ne_zero.2 hr'.ne'
  exact fricke_lambda _ hτ h3 hh

theorem theta_ratio_eq_u (y u : ℝ) (hy : 0 < y) (hu : 0 < u)
    (hlambda : lambda (I*(y:ℂ)) = (u:ℂ)^2) :
    theta (1/2) (I*(y:ℂ))^2 / jacobiTheta (I*(y:ℂ))^2 = (u:ℂ) := by
  obtain ⟨r,hr,h3⟩ := theta_imaginary_positive 0 y hy
  obtain ⟨t,ht,h2⟩ := theta_imaginary_positive (1/2) y hy
  have h3' : jacobiTheta (I*(y:ℂ)) = (r:ℂ) := by rw [← theta_zero,← ofReal_zero,h3]
  have h2' : theta (1/2) (I*(y:ℂ)) = (t:ℂ) := by simpa using h2
  rw [lambda,h3',h2'] at hlambda
  have h : (t^2/r^2)^2 = u^2 := by
    have h' : (t:ℂ)^4/(r:ℂ)^4 = (u:ℂ)^2 := hlambda
    have hh : t^4/r^4 = u^2 := by exact_mod_cast h'
    rw [div_pow, ← pow_mul, ← pow_mul]
    exact hh
  have hpos : 0 < t^2/r^2 := by positivity
  have hq : t^2/r^2 = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact h
    · linarith
  rw [h3',h2']
  exact_mod_cast hq

/-- Given the manuscript's positive-axis parametrization λ(iy)=u²,
the exact dual radius follows for the actual theta constants. No
existence or uniqueness of the elliptic inverse is assumed proved. -/
theorem fricke_at_radius (y u : ℝ) (hy : 0 < y) (hu : 0 < u)
    (hlambda : lambda (I*(y:ℂ)) = (u:ℂ)^2) :
    lambda (-2/(I*(y:ℂ))) = (((1-u)/(1+u):ℝ):ℂ)^2 := by
  rw [fricke_imaginary y hy,theta_ratio_eq_u y u hy hu hlambda]
  push_cast
  rfl

theorem fricke_fixed_unique (y : ℝ) (hy : 0 < y)
    (h : -2/(I*(y:ℂ)) = I*(y:ℂ)) : y = Real.sqrt 2 := by
  have hn : I*(y:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hy.ne')
  have he := (div_eq_iff hn).1 h
  rw [← sq,mul_pow,Complex.I_sq] at he
  have hy2 : y^2=2 := by
    have he' := congrArg Complex.re he
    simp only [neg_re,neg_one_mul,← ofReal_pow,ofReal_re] at he'
    norm_num at he'
    linarith
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hy2.trans hs.symm) with h | h
  · exact h
  · linarith [Real.sqrt_nonneg 2]

end
end M15V641.Chapter19.FrickePositive

#print axioms M15V641.Chapter19.FrickePositive.fricke_imaginary
#print axioms M15V641.Chapter19.FrickePositive.theta_ratio_eq_u
#print axioms M15V641.Chapter19.FrickePositive.fricke_at_radius
#print axioms M15V641.Chapter19.FrickePositive.fricke_fixed_unique
