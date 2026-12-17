import Mathlib
/-! M15 20261215 DEDEKIND_COMPLETE, prop:m15-res-density,
thm:m15-res-arithmetic, prop:m15-res-nonunique,
thm:m15-res-weighted-inverse and cor:m15-res-indefinite-rate.
Scalar estimates, rank-one finite-coordinate identities and application
of a supplied norm gap. Full spectral theorem, infinite window limit,
integral remainder and construction of the residual operator are separate. -/
noncomputable section
namespace Manuscript15.ResidualWeightedInverse

def weight (ε j k : ℝ) (p : ℕ) : ℝ := 1/(1+ε*|k-j|)^p

theorem weight_den_positive (ε j k : ℝ) (hε : 0≤ε) :
    0<1+ε*|k-j| := by positivity

theorem weight_positive (ε j k : ℝ) (p : ℕ) (hε : 0≤ε) :
    0<weight ε j k p := by
  unfold weight
  exact div_pos (by norm_num) (pow_pos (weight_den_positive ε j k hε) _)

theorem weight_centre (ε j : ℝ) (p : ℕ) :
    weight ε j j p=1 := by simp [weight]

theorem weight_reflection (ε j L : ℝ) (p : ℕ) :
    weight ε j (j-L) p=weight ε j (j+L) p := by
  unfold weight
  rw [show j-L-j= -L by ring,show j+L-j=L by ring,abs_neg]

theorem distance_difference (j k l : ℝ) :
    |k-j|≤|l-j|+|k-l| := by
  calc
    |k-j|=|(l-j)+(k-l)| := by congr 1; ring
    _≤_ := abs_add_le _ _

theorem ratio_upper (ε j k l : ℝ) (hε : 0≤ε) :
    (1+ε*|k-j|)/(1+ε*|l-j|)≤1+ε*|k-l| := by
  apply (div_le_iff₀ (weight_den_positive ε j l hε)).2
  have hd := mul_le_mul_of_nonneg_left (distance_difference j k l) hε
  have hp := mul_nonneg (mul_nonneg hε (abs_nonneg (k-l)))
    (mul_nonneg hε (abs_nonneg (l-j)))
  nlinarith

theorem ratio_lower (ε j k l : ℝ) (hε : 0≤ε) :
    1/(1+ε*|k-l|)≤(1+ε*|k-j|)/(1+ε*|l-j|) := by
  apply (div_le_div_iff₀ (by positivity : 0<1+ε*|k-l|)
    (weight_den_positive ε j l hε)).2
  have h := ratio_upper ε j l k hε
  have h' := (div_le_iff₀ (weight_den_positive ε j k hε)).1 h
  rw [show |l-k|=|k-l| by rw [← abs_neg]; congr 1; ring] at h'
  simpa [mul_comm] using h'

theorem linear_ratio_defect (ε j k l : ℝ) (hε : 0≤ε) :
    |(1+ε*|k-j|)/(1+ε*|l-j|)-1|≤ε*|k-l| := by
  apply abs_le.mpr
  have hu := ratio_upper ε j k l hε
  have hl := ratio_lower ε j k l hε
  have hq : 1-ε*|k-l|≤1/(1+ε*|k-l|) := by
    apply (le_div_iff₀ (by positivity : 0<1+ε*|k-l|)).2
    nlinarith [sq_nonneg (ε*|k-l|)]
  exact ⟨by linarith,by linarith⟩

theorem weight_ratio_exact (ε j k l : ℝ) (p : ℕ) (hε : 0≤ε) :
    weight ε j k p / weight ε j l p =
      ((1+ε*|l-j|)/(1+ε*|k-j|))^p := by
  unfold weight
  rw [div_pow]
  have hk := ne_of_gt (pow_pos (weight_den_positive ε j k hε) p)
  have hl := ne_of_gt (pow_pos (weight_den_positive ε j l hε) p)
  field_simp [hk,hl]

theorem positive_diagonal_unchanged (w D : ℝ) (hw : w≠0) :
    w*D/w=D := by field_simp [hw]

theorem conjugation_entry_difference (w v K : ℝ) (hv : v≠0) :
    w*K/v-K=(w/v-1)*K := by
  field_simp [hv] <;> ring

theorem weighted_inverse_bound (γ δ invNorm : ℝ) (hγ : 0<γ)
    (hδ : 0≤δ) (hδ' : δ≤γ/2) (hInv : invNorm≤1/(γ-δ)) :
    invNorm≤2/γ := by
  have hd : 0<γ-δ := by linarith
  apply le_trans hInv
  apply (div_le_div_iff₀ hd hγ).2
  linarith

theorem weighted_gap_error (γ central weightedD weightedR : ℝ) (hγ : 0<γ)
    (hcentral : |central|≤weightedD) (hD : weightedD≤2/γ*weightedR) :
    |central|≤2/γ*weightedR :=
  le_trans hcentral hD

theorem decay_exponents (N : ℕ) (hN : 1≤N) :
    (N+1)+1<3*N+2 ∧ N≤(3*N+2)-2 ∧ N<N+1 := by omega

theorem orthogonal_adjacent (a b : ℝ) :
    a*(-b)+b*a=0 := by ring

theorem orthogonal_adjacent_nonzero (a b : ℝ) (h : a≠0 ∨ b≠0) :
    0<a^2+b^2 := by
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (by positivity)

theorem rank_one_endpoint_vanish (t a b x y : ℝ) (h : a*x+b*y=0) :
    t*(a*x+b*y)*a=0 ∧ t*(a*x+b*y)*b=0 := by simp [h]

theorem rank_one_factor_coordinate (a b c d u v x y : ℝ)
    (hu : u^2+v^2≠0) :
    ((a*x+b*y)^2+(c*x+d*y)^2)-
      (u*(a*x+b*y)+v*(c*x+d*y))^2/(u^2+v^2)=
      (v*(a*x+b*y)-u*(c*x+d*y))^2/(u^2+v^2) := by
  field_simp [hu] <;> ring

theorem rank_one_factor_positive (a b c d u v x y : ℝ)
    (hu : 0<u^2+v^2) :
    0≤((a*x+b*y)^2+(c*x+d*y)^2)-
      (u*(a*x+b*y)+v*(c*x+d*y))^2/(u^2+v^2) := by
  rw [rank_one_factor_coordinate a b c d u v x y (ne_of_gt hu)]
  positivity

theorem rank_one_kernel (u v : ℝ) (hu : u^2+v^2≠0) :
    u-u*(u*u+v*v)/(u^2+v^2)=0 ∧
    v-v*(u*u+v*v)/(u^2+v^2)=0 := by
  constructor <;> field_simp [hu] <;> ring

theorem pole_difference (δ t E : ℝ) (hδ : δ≠0) (ht : t≠0) (hE : E≠1)
    (h : δ=1/t-1/(E-1)) :
    1/δ-t=t/(δ*(E-1)) := by
  have he := h
  field_simp [ht,sub_ne_zero.mpr hE] at he
  field_simp [hδ,sub_ne_zero.mpr hE]
  nlinarith

theorem pole_subtraction (y : ℝ) (hy : y≠0)
    (h₁ : 1/2-y≠0) (h₂ : 1/2+y≠0) (h₃ : 1-4*y^2≠0) :
    (1/(1/2-y)-1/(1/2+y))/y=8/(1-4*y^2) := by
  have h₄ : 1-2*y ≠ 0 := by intro h; apply h₁; linarith
  have h₅ : 1+2*y ≠ 0 := by intro h; apply h₂; linarith
  have h₆ : 1-y^2*4 ≠ 0 := by intro h; apply h₃; linarith
  field_simp [hy,h₁,h₂,h₃,h₄,h₅,h₆] <;> ring

theorem regular_endpoint_value :
    2/((1/2:ℝ)*(1+2*(1/2)))=2 := by norm_num

theorem refined_square_root_residual (z p : ℝ) (hz : z≠0) :
    (z-p/2+3*p^2/(8*z))^2-(z^2-p*z+p^2)=
      -3*p^3/(8*z)+9*p^4/(64*z^2) := by
  field_simp [hz] <;> ring

end Manuscript15.ResidualWeightedInverse

#print axioms Manuscript15.ResidualWeightedInverse.weight_den_positive
#print axioms Manuscript15.ResidualWeightedInverse.weight_positive
#print axioms Manuscript15.ResidualWeightedInverse.weight_centre
#print axioms Manuscript15.ResidualWeightedInverse.weight_reflection
#print axioms Manuscript15.ResidualWeightedInverse.distance_difference
#print axioms Manuscript15.ResidualWeightedInverse.ratio_upper
#print axioms Manuscript15.ResidualWeightedInverse.ratio_lower
#print axioms Manuscript15.ResidualWeightedInverse.linear_ratio_defect
#print axioms Manuscript15.ResidualWeightedInverse.weight_ratio_exact
#print axioms Manuscript15.ResidualWeightedInverse.positive_diagonal_unchanged
#print axioms Manuscript15.ResidualWeightedInverse.conjugation_entry_difference
#print axioms Manuscript15.ResidualWeightedInverse.weighted_inverse_bound
#print axioms Manuscript15.ResidualWeightedInverse.weighted_gap_error
#print axioms Manuscript15.ResidualWeightedInverse.decay_exponents
#print axioms Manuscript15.ResidualWeightedInverse.orthogonal_adjacent
#print axioms Manuscript15.ResidualWeightedInverse.orthogonal_adjacent_nonzero
#print axioms Manuscript15.ResidualWeightedInverse.rank_one_endpoint_vanish
#print axioms Manuscript15.ResidualWeightedInverse.rank_one_factor_coordinate
#print axioms Manuscript15.ResidualWeightedInverse.rank_one_factor_positive
#print axioms Manuscript15.ResidualWeightedInverse.rank_one_kernel
#print axioms Manuscript15.ResidualWeightedInverse.pole_difference
#print axioms Manuscript15.ResidualWeightedInverse.pole_subtraction
#print axioms Manuscript15.ResidualWeightedInverse.regular_endpoint_value
#print axioms Manuscript15.ResidualWeightedInverse.refined_square_root_residual
