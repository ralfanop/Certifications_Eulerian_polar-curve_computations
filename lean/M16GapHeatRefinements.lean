import M16KreinGraphGap

/-! Manuscript 16 §9.5 and §§13–14: quantitative refinements of the already established spectral models. -/
noncomputable section
open M16Krein M16KreinGraphGap Manuscript16.V166L2SpectralInverse Manuscript16.DiracMaxwellCoefficientModel20261124
namespace M16GapHeatRefinements

theorem gap_swap (a d c : ℝ) : gapRadius a d c = gapRadius d a c := by
  unfold gapRadius
  rw [show (a-d)^2 = (d-a)^2 by ring,add_comm a d]

theorem gap_even (a d c : ℝ) : gapRadius a d (-c) = gapRadius a d c := by
  unfold gapRadius
  rw [show (-c)^2 = c^2 by ring]

theorem gap_zero_coupling (a d : ℝ) : gapRadius a d 0 = min a d := by
  unfold gapRadius
  rw [show (a-d)^2+8*(0:ℝ)^2 = (a-d)^2 by ring,Real.sqrt_sq_eq_abs]
  rcases le_total a d with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem gap_threshold_iff (a d c : ℝ) (ha : 0<a) (hd : 0<d) : 0<gapRadius a d c ↔ 2*c^2<a*d := by
  refine ⟨?_,gap_radius_positive a d c ha hd⟩
  intro h
  have hr := gap_root a d c
  have hp := mul_pos h (show 0 < a+d-gapRadius a d c by linarith [gap_radius_le_a a d c])
  nlinarith only [hr,hp]

theorem gap_margin_identity (a d c : ℝ) : gapRadius a d c * (a+d-gapRadius a d c) = a*d-2*c^2 := by
  nlinarith only [gap_root a d c]

theorem gap_radius_lower_margin (a d c : ℝ) (ha : 0<a) (hd : 0<d) (hc : 2*c^2<a*d) : (a*d-2*c^2)/(a+d) ≤ gapRadius a d c := by
  have h := gap_radius_positive a d c ha hd hc
  apply (div_le_iff₀ (show 0<a+d by linarith)).2
  nlinarith only [gap_margin_identity a d c,sq_nonneg (gapRadius a d c)]

theorem gap_coupling_antitone (a d c k : ℝ) (h : c^2 ≤ k^2) : gapRadius a d k ≤ gapRadius a d c := by
  unfold gapRadius
  have hs := Real.sqrt_le_sqrt (show (a-d)^2+8*c^2 ≤ (a-d)^2+8*k^2 by linarith)
  linarith

theorem gap_positive_shift_iff (a d c t : ℝ) (ha : t<a) (hd : t<d) : t<gapRadius a d c ↔ 2*c^2<(a-t)*(d-t) := by
  refine ⟨gap_polynomial_positive a d c t,?_⟩
  intro h
  have hr := gap_root a d c
  have hsum : 0 < a+d-t-gapRadius a d c := by linarith [gap_radius_le_a a d c]
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hn) hsum.le
  nlinarith only [hr,h,hp]

theorem gap_shift_covariance (a d c t : ℝ) : gapRadius (a-t) (d-t) c = gapRadius a d c-t := by
  unfold gapRadius
  rw [show a-t-(d-t)=a-d by ring]
  ring

theorem gap_first_margin (a d c t : ℝ) (h : t<gapRadius a d c) : 0<a-t := by
  linarith [gap_radius_le_a a d c]

theorem gap_second_margin (a d c t : ℝ) (h : t<gapRadius a d c) : 0<d-t := by
  linarith [gap_radius_le_d a d c]

theorem gap_product_ratio (a d c t : ℝ) (h : t<gapRadius a d c) : (2*c^2)/((a-t)*(d-t)) < 1 := by
  apply (div_lt_iff₀ (mul_pos (gap_first_margin a d c t h) (gap_second_margin a d c t h))).2
  simpa using gap_polynomial_positive a d c t h

theorem gap_lower_rationalized (a d c : ℝ) (ha : 0<a) (hd : 0<d) : gapRadius a d c = 2*(a*d-2*c^2)/(a+d+Real.sqrt ((a-d)^2+8*c^2)) := by
  have hp : 0 < a+d+Real.sqrt ((a-d)^2+8*c^2) := by linarith [Real.sqrt_nonneg ((a-d)^2+8*c^2)]
  apply (eq_div_iff hp.ne').2
  have hs := Real.sq_sqrt (show 0 ≤ (a-d)^2+8*c^2 by positivity)
  unfold gapRadius
  nlinarith only [hs]

theorem gap_critical (a d c : ℝ) (ha : 0<a) (hd : 0<d) (h : 2*c^2=a*d) : gapRadius a d c=0 := by
  rw [gap_lower_rationalized a d c ha hd,← h,sub_self,mul_zero,zero_div]

theorem hodge_heat_strong_bound (t : ℝ) (ht : 0≤t) (j : HodgeIndex) : ‖heatSymbol t j‖ ≤ Real.exp (-4*t) := by
  rw [heatSymbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ht (sub_nonneg.mpr (hodgeEigen_lower j))]

theorem hodge_heat_positive (t : ℝ) (j : HodgeIndex) : 0 < ‖heatSymbol t j‖ := by
  rw [heatSymbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_pos _

theorem hodge_heat_norm_exact (t : ℝ) (ht : 0≤t) : ‖heat t ht‖ = Real.exp (-4*t) := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro x
    change ‖diagonal (heatSymbol t) 1 (by norm_num) (heatSymbol_bound t ht) x‖ ≤ _
    have h := diagonalVector_norm (heatSymbol t) (Real.exp (-4*t)) (Real.exp_pos _).le (hodge_heat_strong_bound t ht) x
    exact h
  · let j : HodgeIndex := ⟨0,⟨0,by decide⟩⟩
    have h := diagonal_norm_ge_entry (heatSymbol t) 1 (by norm_num) (heatSymbol_bound t ht) j
    change ‖heatSymbol t j‖ ≤ ‖heat t ht‖ at h
    rw [heatSymbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at h
    convert h using 2 <;> simp [j,hodgeEigen] <;> ring

theorem hodge_heat_level_tail (t : ℝ) (ht : 0≤t) (N : ℕ) (j : HodgeIndex) (hj : N≤j.1) : ‖heatSymbol t j‖ ≤ Real.exp (-t*((N:ℝ)+2)^2) := by
  rw [heatSymbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hn : (N:ℝ) ≤ (j.1:ℝ) := by exact_mod_cast hj
  have hh : ((N:ℝ)+2)^2 ≤ hodgeEigen j := by
    unfold hodgeEigen
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤(j.1:ℝ)+(N:ℝ)+4 by positivity)]
  simpa only [neg_mul] using (neg_le_neg (mul_le_mul_of_nonneg_left hh ht))

theorem hodge_heat_time_antitone (t u : ℝ) (h : t≤u) (j : HodgeIndex) : ‖heatSymbol u j‖ ≤ ‖heatSymbol t j‖ := by
  simp only [heatSymbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ hodgeEigen j := le_trans (by norm_num) (hodgeEigen_lower j)
  simpa only [neg_mul] using (neg_le_neg (mul_le_mul_of_nonneg_right h hp))

theorem hodge_heat_no_zero (t : ℝ) (j : HodgeIndex) : heatSymbol t j ≠ 0 := by
  exact fun h => (ne_of_gt (hodge_heat_positive t j)) (by rw [h,norm_zero])

theorem hodge_heat_injective (t : ℝ) (ht : 0≤t) : Function.Injective (heat t ht) := by
  intro x y h
  apply lp.ext
  funext j
  have hj := congrArg (fun v : L2 HodgeIndex => v j) h
  change heatSymbol t j*x j = heatSymbol t j*y j at hj
  exact mul_left_cancel₀ (hodge_heat_no_zero t j) hj

theorem hodge_heat_coefficient_ratio (t u : ℝ) (j : HodgeIndex) : heatSymbol (t+u) j = heatSymbol t j * heatSymbol u j := by
  unfold heatSymbol
  rw [← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

theorem hodge_heat_ground_mode (t : ℝ) (j : HodgeIndex) (hj : j.1=0) : heatSymbol t j = (Real.exp (-4*t):ℂ) := by
  have he : hodgeEigen j = 4 := by norm_num [hodgeEigen,hj]
  rw [heatSymbol,he,show -t * (4:ℝ) = -4*t by ring]

theorem dirac_sign_abs (j : DiracIndex) : |diracEigen j| = (j.1:ℝ)+3/2 := by
  unfold diracEigen
  split <;> simp only [abs_neg,abs_of_nonneg (by positivity : 0≤(j.1:ℝ)+3/2)]

theorem dirac_weight_exact_abs (j : DiracIndex) : |diracWeight j| = ((j.1:ℝ)+3/2)⁻¹ := by
  rw [diracWeight_eq_inv,abs_inv,dirac_sign_abs]

theorem dirac_weight_level_antitone (i j : DiracIndex) (h : i.1≤j.1) : |diracWeight j| ≤ |diracWeight i| := by
  rw [dirac_weight_exact_abs,dirac_weight_exact_abs]
  have h' : (i.1:ℝ) ≤ (j.1:ℝ) := by exact_mod_cast h
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem dirac_weight_times_level (j : DiracIndex) : |diracWeight j| * ((j.1:ℝ)+3/2)=1 := by
  rw [dirac_weight_exact_abs,inv_mul_cancel₀ (by positivity)]

theorem resonance_weight_energy (n : ℕ) : (4:ℝ)*((n:ℝ)+1)*((n:ℝ)+3) = (2*(n:ℝ)+1)^2+6*(2*(n:ℝ)+1)+5 := by
  ring

theorem resonance_weight_increment (n : ℕ) : (4:ℝ)*((n:ℝ)+2)*((n:ℝ)+4)-4*((n:ℝ)+1)*((n:ℝ)+3)=8*(n:ℝ)+20 := by
  ring

theorem resonance_weight_second_difference (n : ℕ) : (4:ℝ)*((n:ℝ)+3)*((n:ℝ)+5)-2*(4*((n:ℝ)+2)*((n:ℝ)+4))+4*((n:ℝ)+1)*((n:ℝ)+3)=8 := by
  ring

#print axioms gap_swap
#print axioms gap_even
#print axioms gap_zero_coupling
#print axioms gap_threshold_iff
#print axioms gap_margin_identity
#print axioms gap_radius_lower_margin
#print axioms gap_coupling_antitone
#print axioms gap_positive_shift_iff
#print axioms gap_shift_covariance
#print axioms gap_first_margin
#print axioms gap_second_margin
#print axioms gap_product_ratio
#print axioms gap_lower_rationalized
#print axioms gap_critical
#print axioms hodge_heat_strong_bound
#print axioms hodge_heat_positive
#print axioms hodge_heat_norm_exact
#print axioms hodge_heat_level_tail
#print axioms hodge_heat_time_antitone
#print axioms hodge_heat_no_zero
#print axioms hodge_heat_injective
#print axioms hodge_heat_coefficient_ratio
#print axioms hodge_heat_ground_mode
#print axioms dirac_sign_abs
#print axioms dirac_weight_exact_abs
#print axioms dirac_weight_level_antitone
#print axioms dirac_weight_times_level
#print axioms resonance_weight_energy
#print axioms resonance_weight_increment
#print axioms resonance_weight_second_difference
end M16GapHeatRefinements
