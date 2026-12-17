import Mathlib
/-! M15, eqs. ew-kretschmann-poly, ew-kretschmann-ratio-bound,
ew-kretschmann-discriminant-derivative and ew-jg-tidal-limitprofile.
Finite scalar obligations, not the full product log-concavity or global asymptotic proof. -/
noncomputable section
namespace Manuscript15.KretschmannThreshold
def H (v : ℝ) : ℝ := 1+v/2
def Q (v : ℝ) : ℝ := 1+7*v/2+49*v^2/72
def K (h p q : ℝ) : ℝ := 8*q^2/(h^2*(1+p^2)^4)+4/(h^4*(1+p^2)^2)
def P (v : ℝ) : ℝ := 1944*v^6+23328*v^5+118127*v^4+315620*v^3+445076*v^2+282528*v+39168
def E (p q r : ℝ) : ℝ := (1+p^2)*r/(p*q^2)
def X (h p q : ℝ) : ℝ := (1+p^2)/(h*q)
def disc (e x : ℝ) : ℝ := e-4-x-x^2-x^3
def G (x : ℝ) : ℝ := x+2*x^2+3*x^3
def radial (p : ℝ) : ℝ := p/(1+p^2)^2

theorem throat_value : K 1 0 1=12 := by
  norm_num [K]

theorem upper_polynomial : ∀ v : ℝ, 3*H v^4*(1+v)^4-2*H v^2*Q v^2-(1+v)^2=v^2/10368*P v := by
  intro v
  unfold H Q P
  ring

theorem upper_polynomial_positive : ∀ v : ℝ, 0≤v → 0<P v := by
  intro v hv
  unfold P
  positivity

theorem upper_difference_positive : ∀ v : ℝ, 0<v → 0<3*H v^4*(1+v)^4-2*H v^2*Q v^2-(1+v)^2 := by
  intro v hv
  rw [upper_polynomial]
  exact mul_pos (by positivity) (upper_polynomial_positive v hv.le)

theorem H_positive : ∀ v : ℝ, 0≤v → 0<H v := by
  intro v hv
  unfold H
  positivity

theorem Q_positive : ∀ v : ℝ, 0≤v → 0<Q v := by
  intro v hv
  unfold Q
  positivity

theorem square_slope_bound : ∀ y f g : ℝ, 0≤y → 1≤f → 0≤g → y*f≤y*(f+y*g)^2 := by
  intro y f g hy hf hg
  have h : f≤f+y*g := by nlinarith [mul_nonneg hy hg]
  have hh : f≤(f+y*g)^2 := by
    nlinarith [mul_nonneg (show 0≤f+y*g-1 by linarith) (show 0≤f+y*g by linarith)]
  exact mul_le_mul_of_nonneg_left hh hy

theorem second_derivative_bound : ∀ y f g j : ℝ, 0≤y → 1≤f → f-1≤7*y*f/12 → g≤7*f/12 → j≤49*f/144 → f+5*y*g+2*y^2*j≤Q (y*f) := by
  intro y f g j hy hf h0 h1 h2
  unfold Q
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0≤5*y by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0≤2*y^2 by positivity)
  have h5 := mul_nonneg (show 0≤f-1 by linarith) (show 0≤y^2*f by positivity)
  nlinarith

theorem ratio_polynomial : ∀ b : ℝ, 9*(1+b)^2-8*b*(b+3)=(b-3)^2 := by
  intro b
  ring

theorem ratio_bound : ∀ b : ℝ, 0≤b → b*(b+3)/(1+b)^2≤9/8 := by
  intro b hb
  apply (div_le_iff₀ (show 0<(1+b)^2 by positivity)).2
  nlinarith [ratio_polynomial b,sq_nonneg (b-3)]

theorem E_from_ratio : ∀ p q r : ℝ, p≠0 → q≠0 → E p q r=(1+1/p^2)*(p*r/q^2) := by
  intro p q r hp hq
  unfold E
  field_simp [hp,hq] <;> ring

theorem E_upper : ∀ p q r : ℝ, 0<p → q≠0 → p*r/q^2≤9/8 → E p q r≤9*(1+1/p^2)/8 := by
  intro p q r hp hq hr
  rw [E_from_ratio p q r (ne_of_gt hp) hq]
  have hh := mul_le_mul_of_nonneg_left hr (show 0≤1+1/p^2 by positivity)
  linarith

theorem zero_E : ∀ e x : ℝ, disc e x=0 → e=4+x+x^2+x^3 := by
  intro e x h
  unfold disc at h
  linarith

theorem zero_E_gt_four : ∀ e x : ℝ, 0<x → disc e x=0 → 4<e := by
  intro e x hx hd
  rw [zero_E e x hd]
  nlinarith [show 0<x^2 by positivity,show 0<x^3 by positivity]

theorem critical_slope_bound : ∀ p e x : ℝ, 0<p → 0<x → disc e x=0 → e≤9*(1+1/p^2)/8 → p^2<9/23 := by
  intro p e x hp hx hd he
  have h := zero_E_gt_four e x hx hd
  have hh : (4:ℝ)<9*(1+1/p^2)/8 := lt_of_lt_of_le h he
  have hhh : (23:ℝ)<9/p^2 := by linarith
  have h4 := (lt_div_iff₀ (show 0<p^2 by positivity)).1 hhh
  linarith

theorem disc_negative_large_slope : ∀ p e x : ℝ, 0<p → 0<x → 9/23≤p^2 → e≤9*(1+1/p^2)/8 → disc e x<0 := by
  intro p e x hp hx hs he
  have hh : 9/p^2≤23 := (div_le_iff₀ (show 0<p^2 by positivity)).2 (by linarith)
  unfold disc
  nlinarith [show 0<x^2 by positivity,show 0<x^3 by positivity]

theorem X_lt_one : ∀ h p q b : ℝ, 1≤h → 1≤q → 0≤p^2 → p^2<b → X h p (q*(1+b))<1 := by
  intro h p q b hh hq hp hb
  unfold X
  have hb' : 0<1+b := by linarith
  have hprod : 1≤h*q := by nlinarith [mul_nonneg (show 0≤h-1 by linarith) (show 0≤q-1 by linarith)]
  have hden : 0<h*(q*(1+b)) := by positivity
  apply (div_lt_iff₀ hden).2
  nlinarith [mul_nonneg (show 0≤h*q-1 by linarith) hb'.le]

theorem zero_E_minus_G : ∀ e x : ℝ, disc e x=0 → e-G x=4-x^2-2*x^3 := by
  intro e x hd
  rw [zero_E e x hd]
  unfold G
  ring

theorem G_positive : ∀ x : ℝ, 0<x → 0<G x := by
  intro x hx
  unfold G
  positivity

theorem zero_E_minus_G_gt_one : ∀ e x : ℝ, 0<x → x<1 → disc e x=0 → 1<e-G x := by
  intro e x hx h1 hd
  rw [zero_E_minus_G e x hd]
  have hs : x^2<1 := by nlinarith [mul_pos (show 0<1-x by linarith) (show 0<1+x by linarith)]
  have hc : x^3<1 := by nlinarith [mul_pos (show 0<1-x^2 by linarith) hx, mul_pos (show 0<1-x by linarith) (show 0<x^2 by positivity)]
  linarith

theorem zero_crossing_negative : ∀ e x b c L R : ℝ, 0<x → x<1 → disc e x=0 → 0<b → c<b/2 → 0<L → R≤0 → (e-G x)*(1-e/2)*L-e*b/2+G x*c+e*R<0 := by
  intro e x b c L R hx h1 hd hb hc hL hR
  have he := zero_E_gt_four e x hx hd
  have heg := zero_E_minus_G_gt_one e x hx h1 hd
  have hg := G_positive x hx
  have hfirst := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (show 0<e-G x by linarith) (show 1-e/2<0 by linarith)) hL
  have hsecond := mul_pos hg (show 0<b/2-c by linarith)
  have hthird := mul_pos (show 0<e-G x by linarith) hb
  have hlast := mul_nonpos_of_nonneg_of_nonpos (show 0≤e by linarith) hR
  nlinarith

theorem radius_bound_at_critical : ∀ h u p : ℝ, 0<u → u≤p → p^2<9/23 → h-1≤u*p/2 → h<55/46 := by
  intro h u p hu hup hs hh
  have hp : 0≤p := by linarith
  have hprod := mul_le_mul_of_nonneg_right hup hp
  nlinarith

theorem length_squared_bound : ∀ l u p : ℝ, 0≤l → 0≤u → u≤p → p^2<9/23 → l≤u*Real.sqrt (1+p^2) → l^2<288/529 := by
  intro l u p hl hu hup hp h
  have hr := Real.sqrt_nonneg (1+p^2)
  have hs := Real.sq_sqrt (show 0≤1+p^2 by positivity)
  have hsq : l^2≤(u*Real.sqrt (1+p^2))^2 := by nlinarith [mul_nonneg (show 0≤u*Real.sqrt (1+p^2)-l by linarith) (show 0≤u*Real.sqrt (1+p^2)+l by positivity)]
  rw [mul_pow,hs] at hsq
  have hup2 : u^2≤p^2 := by nlinarith [mul_nonneg (show 0≤p-u by linarith) (show 0≤p+u by linarith)]
  have h1 := mul_le_mul_of_nonneg_right hup2 (show 0≤1+p^2 by positivity)
  have h2 := mul_pos (show 0<9/23-p^2 by linarith) (show 0<1+p^2+9/23 by positivity)
  nlinarith

theorem limiting_profile_derivative : ∀ p : ℝ, HasDerivAt radial ((1-3*p^2)/(1+p^2)^3) p := by
  intro p
  unfold radial
  have hd := (((hasDerivAt_id p).pow 2).const_add 1).pow 2
  have hh := (hasDerivAt_id p).div hd (by positivity)
  convert hh using 1 <;> field_simp [show (1+p^2:ℝ)≠0 by positivity] <;> ring

theorem limiting_profile_stationary : ∀ p : ℝ, 0≤p → 1-3*p^2=0 → p=1/Real.sqrt 3 := by
  intro p hp h
  have hr : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
  have hh : (p*Real.sqrt 3)^2=1 := by rw [mul_pow,hs]; nlinarith
  have hz : (p*Real.sqrt 3-1)*(p*Real.sqrt 3+1)=0 := by nlinarith
  have he : p*Real.sqrt 3=1 := by
    rcases mul_eq_zero.mp hz with hz | hz <;> nlinarith [mul_nonneg hp hr.le]
  exact (eq_div_iff (ne_of_gt hr)).2 he

theorem limiting_profile_square_value : ∀ p : ℝ, p^2=1/3 → (radial p / Real.sqrt 6)^2=9/512 := by
  intro p hp
  unfold radial
  rw [div_pow,div_pow,hp,Real.sq_sqrt (by norm_num : 0≤(6:ℝ))]
  norm_num

theorem limiting_radial_slope : ∀ p : ℝ, 0≤p → p^2=1/3 → p/Real.sqrt (1+p^2)=1/2 := by
  intro p hp hs
  have hr : 0<Real.sqrt (1+p^2) := Real.sqrt_pos.2 (by positivity)
  have hh := Real.sq_sqrt (show 0≤1+p^2 by positivity)
  have hz : (2*p-Real.sqrt (1+p^2))*(2*p+Real.sqrt (1+p^2))=0 := by nlinarith
  apply (div_eq_iff (ne_of_gt hr)).2
  rcases mul_eq_zero.mp hz with hz | hz <;> linarith

theorem throat_jet_seven : (17*(7:ℚ)^2-345*7+1048)/6 = -89 := by
  norm_num

theorem throat_fourth_derivative_seven : 24*((17*(7:ℚ)^2-345*7+1048)/6) = -2136 := by
  norm_num

theorem small_T_numeric_bound : (4:ℚ)/3*(92/93+5/6*(92/93)^2)>54/25 ∧ 184/465>9/23 := by
  norm_num

end Manuscript15.KretschmannThreshold
#print axioms Manuscript15.KretschmannThreshold.throat_value
#print axioms Manuscript15.KretschmannThreshold.upper_polynomial
#print axioms Manuscript15.KretschmannThreshold.upper_polynomial_positive
#print axioms Manuscript15.KretschmannThreshold.upper_difference_positive
#print axioms Manuscript15.KretschmannThreshold.H_positive
#print axioms Manuscript15.KretschmannThreshold.Q_positive
#print axioms Manuscript15.KretschmannThreshold.square_slope_bound
#print axioms Manuscript15.KretschmannThreshold.second_derivative_bound
#print axioms Manuscript15.KretschmannThreshold.ratio_polynomial
#print axioms Manuscript15.KretschmannThreshold.ratio_bound
#print axioms Manuscript15.KretschmannThreshold.E_from_ratio
#print axioms Manuscript15.KretschmannThreshold.E_upper
#print axioms Manuscript15.KretschmannThreshold.zero_E
#print axioms Manuscript15.KretschmannThreshold.zero_E_gt_four
#print axioms Manuscript15.KretschmannThreshold.critical_slope_bound
#print axioms Manuscript15.KretschmannThreshold.disc_negative_large_slope
#print axioms Manuscript15.KretschmannThreshold.X_lt_one
#print axioms Manuscript15.KretschmannThreshold.zero_E_minus_G
#print axioms Manuscript15.KretschmannThreshold.G_positive
#print axioms Manuscript15.KretschmannThreshold.zero_E_minus_G_gt_one
#print axioms Manuscript15.KretschmannThreshold.zero_crossing_negative
#print axioms Manuscript15.KretschmannThreshold.radius_bound_at_critical
#print axioms Manuscript15.KretschmannThreshold.length_squared_bound
#print axioms Manuscript15.KretschmannThreshold.limiting_profile_derivative
#print axioms Manuscript15.KretschmannThreshold.limiting_profile_stationary
#print axioms Manuscript15.KretschmannThreshold.limiting_profile_square_value
#print axioms Manuscript15.KretschmannThreshold.limiting_radial_slope
#print axioms Manuscript15.KretschmannThreshold.throat_jet_seven
#print axioms Manuscript15.KretschmannThreshold.throat_fourth_derivative_seven
#print axioms Manuscript15.KretschmannThreshold.small_T_numeric_bound
