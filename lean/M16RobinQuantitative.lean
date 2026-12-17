import Manuscript16.RobinDirichletPole20261125

/-! M16 §14.2: squared normalized overlap, quantitative stability of the exponential family,
rank-one resolvent norm and pole normalization. Existing operator identities are reused. -/
noncomputable section
open InnerProductSpace
open Manuscript16.RobinDirichletRankOne Manuscript16.RobinDirichletPole
namespace M16RobinQuantitative

def overlap (a b : ℝ) : ℝ := 4*a*b/(a+b)^2

theorem overlap_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < overlap a b := by
  unfold overlap
  positivity

theorem overlap_symm (a b : ℝ) : overlap a b = overlap b a := by
  unfold overlap
  rw [mul_comm a b,add_comm a b]

theorem overlap_self (a : ℝ) (ha : 0 < a) : overlap a a = 1 := by
  unfold overlap
  field_simp [ha.ne'] <;> ring

theorem overlap_deficit (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 - overlap a b = (a-b)^2/(a+b)^2 := by
  unfold overlap
  field_simp [show a+b ≠ 0 by positivity] <;> ring

theorem overlap_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : overlap a b ≤ 1 := by
  have h := overlap_deficit a b ha hb
  have hp : 0 ≤ (a-b)^2/(a+b)^2 := by positivity
  linarith

theorem overlap_eq_one_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : overlap a b = 1 ↔ a=b := by
  constructor
  · intro h
    have he := overlap_deficit a b ha hb
    rw [h,sub_self] at he
    have hp : (a+b)^2 ≠ 0 := by positivity
    have hzero : (a-b)^2 = 0 := by
      have hh := (div_eq_iff hp).mp he.symm
      simpa using hh
    have hz : a-b = 0 := by
      by_contra hn
      exact (pow_ne_zero 2 hn) hzero
    linarith
  · rintro rfl
    exact overlap_self a ha

theorem overlap_strict (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) : overlap a b < 1 := by
  exact lt_of_le_of_ne (overlap_le_one a b ha hb) (fun h => hne ((overlap_eq_one_iff a b ha hb).mp h))

theorem overlap_scale (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : overlap (c*a) (c*b) = overlap a b := by
  unfold overlap
  field_simp [hc.ne',show a+b ≠ 0 by positivity,show c*a+c*b ≠ 0 by positivity] <;> ring

theorem overlap_relative (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : overlap a b = overlap 1 (b/a) := by
  unfold overlap
  field_simp [ha.ne',show a+b ≠ 0 by positivity,show 1+b/a ≠ 0 by positivity] <;> ring

theorem overlap_inner_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ‖inner ℂ (eigVec a) (eigVec b)‖^2 = overlap a b := by
  unfold eigVec overlap
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_vvec ha hb]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (inv_pos.mpr (show 0 < a+b by positivity)),Real.sq_sqrt (by positivity : 0 ≤ 2*a),Real.sq_sqrt (by positivity : 0 ≤ 2*b)]
  field_simp [show a+b ≠ 0 by positivity] <;> ring

theorem overlap_projection_norm_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ‖eigProj a (eigVec b)‖^2 = overlap a b := by
  rw [eigProj,rankOne_apply,norm_smul,norm_eigVec ha,mul_one,overlap_inner_sq a b ha hb]

theorem overlap_projection_contraction (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ‖eigProj a (eigVec b)‖ ≤ 1 := by
  have h := overlap_projection_norm_sq a b ha hb
  have hp := overlap_le_one a b ha hb
  nlinarith [norm_nonneg (eigProj a (eigVec b))]

theorem overlap_distance_relation (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ‖vvec a-vvec b‖^2 = (1-overlap a b)*(a+b)/(2*a*b) := by
  rw [norm_vvec_sub_sq ha hb,overlap_deficit a b ha hb]
  field_simp [ha.ne',hb.ne',show a+b ≠ 0 by positivity] <;> ring

theorem vvec_distance_scale (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ‖vvec (c*a)-vvec (c*b)‖^2 = ‖vvec a-vvec b‖^2/c := by
  rw [norm_vvec_sub_sq (mul_pos hc ha) (mul_pos hc hb),norm_vvec_sub_sq ha hb]
  field_simp [ha.ne',hb.ne',hc.ne',show a+b ≠ 0 by positivity,show c*a+c*b ≠ 0 by positivity] <;> ring

theorem vvec_distance_local_bound (a b d : ℝ) (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) : ‖vvec a-vvec b‖^2 ≤ (a-b)^2/(4*d^3) := by
  have ha0 : 0 < a := lt_of_lt_of_le hd ha
  have hb0 : 0 < b := lt_of_lt_of_le hd hb
  rw [norm_vvec_sub_sq ha0 hb0]
  have hp : d*d ≤ a*b := mul_le_mul ha hb hd.le ha0.le
  have hs : 2*d ≤ a+b := by linarith
  have hden : 4*d^3 ≤ 2*a*b*(a+b) := by
    have h := mul_le_mul hp hs (by positivity : 0 ≤ 2*d) (by positivity : 0 ≤ a*b)
    nlinarith only [h]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  exact mul_le_mul_of_nonneg_left hden (sq_nonneg _)

theorem norm_diff_product (a b : ℝ) (ha : 0 < a) (hba : b < a) : ‖robinDiffT a b‖*(2*a*(a-b)) = 1 := by
  rw [norm_robinDiffT ha hba]
  exact inv_mul_cancel₀ (by positivity : 2*a*(a-b) ≠ 0)

theorem norm_diff_scale (a b c : ℝ) (ha : 0 < a) (hba : b < a) (hc : 0 < c) : ‖robinDiffT (c*a) (c*b)‖ = ‖robinDiffT a b‖/c^2 := by
  rw [norm_robinDiffT (mul_pos hc ha) (mul_lt_mul_of_pos_left hba hc),norm_robinDiffT ha hba]
  field_simp [ha.ne',hc.ne',sub_ne_zero.mpr hba.ne',show c*a-c*b ≠ 0 by nlinarith [mul_pos hc (sub_pos.mpr hba)]] <;> ring

theorem norm_diff_decrease (a b c : ℝ) (ha : 0 < a) (hba : b < a) (hac : a < c) : ‖robinDiffT c b‖ < ‖robinDiffT a b‖ := by
  have hc : 0 < c := lt_trans ha hac
  have hbc : b < c := lt_trans hba hac
  rw [norm_robinDiffT hc hbc,norm_robinDiffT ha hba,← one_div,← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  have h := mul_pos (sub_pos.mpr hac) (show 0 < a+c-b by linarith)
  nlinarith only [h]

theorem norm_diff_increase_boundary (a b c : ℝ) (ha : 0 < a) (hbc : b < c) (hca : c < a) : ‖robinDiffT a b‖ < ‖robinDiffT a c‖ := by
  rw [norm_robinDiffT ha (lt_trans hbc hca),norm_robinDiffT ha hca,← one_div,← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [mul_pos ha (sub_pos.mpr hbc)]

theorem pole_scaled_norm (a b : ℝ) (ha : 0 < a) (hba : b < a) : (a-b)*‖robinDiffT a b‖ = 1/(2*a) := by
  rw [norm_robinDiffT ha hba]
  field_simp [ha.ne',sub_ne_zero.mpr hba.ne'] <;> ring

theorem pole_spectral_norm (a b : ℝ) (ha : 0 < a) (hba : b < a) : (a^2-b^2)*‖robinDiffT a b‖ = (a+b)/(2*a) := by
  rw [norm_robinDiffT ha hba]
  field_simp [ha.ne',sub_ne_zero.mpr hba.ne'] <;> ring

theorem pole_spectral_norm_below_one (a b : ℝ) (ha : 0 < a) (hba : b < a) : (a^2-b^2)*‖robinDiffT a b‖ < 1 := by
  rw [pole_spectral_norm a b ha hba]
  apply (div_lt_iff₀ (by positivity : 0 < 2*a)).2
  linarith

theorem pole_spectral_norm_above_half (a b : ℝ) (hb : 0 < b) (hba : b < a) : (1:ℝ)/2 < (a^2-b^2)*‖robinDiffT a b‖ := by
  have ha := lt_trans hb hba
  rw [pole_spectral_norm a b ha hba]
  apply (lt_div_iff₀ (by positivity : 0 < 2*a)).2
  linarith

theorem pole_spectral_norm_deficit (a b : ℝ) (ha : 0 < a) (hba : b < a) : 1-(a^2-b^2)*‖robinDiffT a b‖ = (a-b)/(2*a) := by
  rw [pole_spectral_norm a b ha hba]
  field_simp [ha.ne'] <;> ring

theorem rho_minus_one (a b : ℝ) (hba : b < a) : rho a b - 1 = 2*b/(a-b) := by
  unfold rho
  field_simp [sub_ne_zero.mpr hba.ne'] <;> ring

theorem rho_plus_one (a b : ℝ) (hba : b < a) : rho a b + 1 = 2*a/(a-b) := by
  unfold rho
  field_simp [sub_ne_zero.mpr hba.ne'] <;> ring

theorem rho_ratio (a b : ℝ) (ha : 0 < a) (hba : b < a) : (rho a b-1)/(rho a b+1) = b/a := by
  rw [rho_minus_one a b hba,rho_plus_one a b hba]
  field_simp [ha.ne',sub_ne_zero.mpr hba.ne'] <;> ring

theorem rho_strict_above_one (a b : ℝ) (hb : 0 < b) (hba : b < a) : 1 < rho a b := by
  have h := rho_minus_one a b hba
  have hp : 0 < 2*b/(a-b) := by positivity
  linarith

theorem rho_norm_connection (a b : ℝ) (ha : 0 < a) (hba : b < a) : rho a b+1 = 4*a^2*‖robinDiffT a b‖ := by
  rw [rho_plus_one a b hba,norm_robinDiffT ha hba]
  field_simp [ha.ne',sub_ne_zero.mpr hba.ne'] <;> ring

theorem rho_scale (a b c : ℝ) (hba : b < a) (hc : 0 < c) : rho (c*a) (c*b) = rho a b := by
  unfold rho
  field_simp [hc.ne',sub_ne_zero.mpr hba.ne',show c*a-c*b ≠ 0 by nlinarith [mul_pos hc (sub_pos.mpr hba)]] <;> ring

#print axioms overlap_positive
#print axioms overlap_symm
#print axioms overlap_self
#print axioms overlap_deficit
#print axioms overlap_le_one
#print axioms overlap_eq_one_iff
#print axioms overlap_strict
#print axioms overlap_scale
#print axioms overlap_relative
#print axioms overlap_inner_sq
#print axioms overlap_projection_norm_sq
#print axioms overlap_projection_contraction
#print axioms overlap_distance_relation
#print axioms vvec_distance_scale
#print axioms vvec_distance_local_bound
#print axioms norm_diff_product
#print axioms norm_diff_scale
#print axioms norm_diff_decrease
#print axioms norm_diff_increase_boundary
#print axioms pole_scaled_norm
#print axioms pole_spectral_norm
#print axioms pole_spectral_norm_below_one
#print axioms pole_spectral_norm_above_half
#print axioms pole_spectral_norm_deficit
#print axioms rho_minus_one
#print axioms rho_plus_one
#print axioms rho_ratio
#print axioms rho_strict_above_one
#print axioms rho_norm_connection
#print axioms rho_scale
end M16RobinQuantitative
