import Mathlib
noncomputable section
namespace Manuscript17.Dec16MomentPositivity
open Finset MeasureTheory
/-! Proposition prop:shifted-moments and the Cauchy transfer in
cor:winding-zeta-jet. The classical geometric-series summation,
central binomial moment integral and Voronin theorem are not reproved.
The resolvent lower bound and finite-measure transfer are specific
to the shifted moment certificate. -/

def D (z : ℂ) := Complex.normSq (1-z)
def K (z : ℂ) := (1-z)⁻¹
def lower (r : ℝ) := 1/(1+r)

theorem denominator_identity (z : ℂ) :
    D z=1-2*z.re+Complex.normSq z := by
  simp [D,Complex.normSq_apply]
  ring

theorem denominator_positive (z : ℂ) (h : ‖z‖ < 1) : 0 < D z := by
  have hn : 1-z ≠ 0 := by
    intro he
    have hz : z=1 := by linear_combination -he
    simp [hz] at h
  exact Complex.normSq_pos.mpr hn

theorem resolvent_real (z : ℂ) (h : ‖z‖ < 1) :
    (K z).re=(1-z.re)/D z := by
  simp [K,D,Complex.inv_re]

theorem resolvent_half_identity (z : ℂ) (h : ‖z‖ < 1) :
    2*(K z).re-1=(1-Complex.normSq z)/D z := by
  rw [resolvent_real z h]
  have hp := denominator_positive z h
  field_simp [hp.ne']
  rw [denominator_identity]
  ring

theorem normsq_lt_one (z : ℂ) (h : ‖z‖ < 1) : Complex.normSq z < 1 := by
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]

theorem strict_resolvent_half (z : ℂ) (h : ‖z‖ < 1) : 1/2 < (K z).re := by
  have hp : 0 < (1-Complex.normSq z)/D z :=
    div_pos (sub_pos.mpr (normsq_lt_one z h)) (denominator_positive z h)
  rw [← resolvent_half_identity z h] at hp
  linarith

theorem uniform_resolvent_lower (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hz : ‖z‖ ≤ r) : lower r ≤ (K z).re := by
  have h := lt_of_le_of_lt hz hr1
  have hp := denominator_positive z h
  have hs : Complex.normSq z ≤ r^2 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z,mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hr (norm_nonneg z))]
  have hre := (Complex.abs_re_le_norm z).trans hz
  have hre' : -r ≤ z.re := (abs_le.mp hre).1
  rw [resolvent_real z h]
  unfold lower
  have h1 : 0 < 1+r := by linarith
  apply (div_le_div_iff₀ h1 hp).2
  rw [denominator_identity]
  have hm := mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ r+z.re by linarith)
  nlinarith

theorem lower_gt_half (r : ℝ) (hr : 0 ≤ r) (h : r < 1) :
    1/2 < lower r := by
  unfold lower
  apply (lt_div_iff₀ (by linarith : 0 < 1+r)).2
  linarith

theorem support_disc (q : ℂ) (R t : ℝ) (hR : 0 < R)
    (hq : ‖q‖ < 1/R) (ht : 0 ≤ t) (htR : t ≤ R) : ‖q*(t:ℂ)‖ < 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have hh := (lt_div_iff₀ hR).mp hq
  exact (mul_le_mul_of_nonneg_left htR (norm_nonneg q)).trans_lt hh

theorem support_uniform (q : ℂ) (R t : ℝ) (ht : 0 ≤ t) (htR : t ≤ R) :
    ‖q*(t:ℂ)‖ ≤ ‖q‖*R := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left htR (norm_nonneg q)

theorem support_lower (q : ℂ) (R t : ℝ) (hR : 0 < R)
    (hq : ‖q‖ < 1/R) (ht : 0 ≤ t) (htR : t ≤ R) :
    lower (‖q‖*R) ≤ (K (q*(t:ℂ))).re :=
  uniform_resolvent_lower _ _ (mul_nonneg (norm_nonneg q) hR.le)
    ((lt_div_iff₀ hR).mp hq) (support_uniform q R t ht htR)

theorem weighted_support_lower (q : ℂ) (R t : ℝ) (m : ℕ)
    (hR : 0 < R) (hq : ‖q‖ < 1/R) (ht : 0 ≤ t) (htR : t ≤ R) :
    lower (‖q‖*R)*t^m ≤ t^m*(K (q*(t:ℂ))).re := by
  rw [mul_comm (lower _)]
  exact mul_le_mul_of_nonneg_left (support_lower q R t hR hq ht htR) (pow_nonneg ht _)

theorem measure_lower {μ : Measure ℝ} (q : ℂ) (R : ℝ) (m : ℕ)
    (hR : 0 < R) (hq : ‖q‖ < 1/R)
    (hs : ∀ᵐ t ∂μ, 0 ≤ t ∧ t ≤ R)
    (hm : Integrable (fun t : ℝ => t^m) μ)
    (hk : Integrable (fun t : ℝ => t^m*(K (q*(t:ℂ))).re) μ) :
    lower (‖q‖*R)*(∫ t, t^m ∂μ) ≤ ∫ t, t^m*(K (q*(t:ℂ))).re ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hm.const_mul _) hk
  filter_upwards [hs] with t ht
  exact weighted_support_lower q R t m hR hq ht.1 ht.2

theorem measure_strict_half {μ : Measure ℝ} (q : ℂ) (R : ℝ) (m : ℕ)
    (hR : 0 < R) (hq : ‖q‖ < 1/R)
    (hs : ∀ᵐ t ∂μ, 0 ≤ t ∧ t ≤ R)
    (hm : Integrable (fun t : ℝ => t^m) μ)
    (hk : Integrable (fun t : ℝ => t^m*(K (q*(t:ℂ))).re) μ)
    (hb : 0 < ∫ t, t^m ∂μ) :
    (∫ t, t^m ∂μ)/2 < ∫ t, t^m*(K (q*(t:ℂ))).re ∂μ := by
  have hl := measure_lower q R m hR hq hs hm hk
  have hp := mul_lt_mul_of_pos_right
    (lower_gt_half (‖q‖*R) (mul_nonneg (norm_nonneg q) hR.le) ((lt_div_iff₀ hR).mp hq)) hb
  linarith

theorem series_nonzero (Z : ℂ) (b : ℝ) (hb : 0 < b) (hZ : b/2 < Z.re) : Z ≠ 0 := by
  intro h
  simp [h] at hZ
  linarith

theorem cyclohedral_real_bound (Z : ℂ) (h : (6:ℝ)/2 < Z.re) : 3 < Z.re := by linarith

theorem cyclohedral_norm_bound (Z : ℂ) (h : 3 < Z.re) : 3 < ‖Z‖ := by
  exact h.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm Z))

theorem geometric_remainder (z : ℂ) (N : ℕ) (h : z ≠ 1)
    (hs : (1-z)*(∑ k ∈ range N,z^k)=1-z^N) :
    K z-(∑ k ∈ range N,z^k)=z^N/(1-z) := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold K
  field_simp [hn]
  linear_combination hs

theorem denominator_norm_lower (z : ℂ) (r : ℝ) (h : ‖z‖ ≤ r) :
    1-r ≤ ‖1-z‖ := by
  have ht := norm_add_le (1-z) z
  rw [sub_add_cancel, norm_one] at ht
  linarith

theorem geometric_remainder_bound (z : ℂ) (N : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) (hz : ‖z‖ ≤ r) :
    ‖z^N/(1-z)‖ ≤ r^N/(1-r) := by
  rw [norm_div,norm_pow]
  have hp : 0 < 1-r := by linarith
  have hd := denominator_norm_lower z r hz
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (hp.trans_le hd).le).trans
    (div_le_div_of_nonneg_left (pow_nonneg hr _) hp hd)

theorem uniform_weighted_tail (z : ℂ) (N m : ℕ) (r R t : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) (hz : ‖z‖ ≤ r)
    (ht : 0 ≤ t) (htR : t ≤ R) :
    ‖(t^m:ℝ) * (z^N/(1-z))‖ ≤ R^m*(r^N/(1-r)) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht _)]
  exact mul_le_mul (pow_le_pow_left₀ ht htR _) (geometric_remainder_bound z N r hr hr' hz)
    (norm_nonneg _) (pow_nonneg (ht.trans htR) _)

theorem translated_strip (q : ℂ) (r : ℝ) (hr : r < 1/4) (hq : ‖q‖ ≤ r)
    (τ : ℝ) : 1/2 < ((3/4:ℂ)+q+Complex.I*(τ:ℂ)).re ∧
      ((3/4:ℂ)+q+Complex.I*(τ:ℂ)).re < 1 := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm q).trans hq))
  simp
  constructor <;> linarith [h.1,h.2]

theorem pole_outside_disc (r τ : ℝ) (hr : r < 1/4) :
    r < ‖(1/4:ℂ)-Complex.I*(τ:ℂ)‖ := by
  have h := Complex.abs_re_le_norm ((1/4:ℂ)-Complex.I*(τ:ℂ))
  have he : |((1/4:ℂ)-Complex.I*(τ:ℂ)).re|=1/4 := by simp; norm_num
  rw [he] at h
  exact hr.trans_le h

theorem cauchy_jet_transfer (r δ ε : ℝ) (m : ℕ)
    (hr : 0 < r) (he : 0 < ε)
    (hε : ε < δ*r^m/(Nat.factorial m:ℝ))
    (E : ℝ) (hE : E ≤ (Nat.factorial m:ℝ)/r^m*ε) : E < δ := by
  have hf : 0 < (Nat.factorial m:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hp : 0 < r^m := pow_pos hr _
  have hh := (lt_div_iff₀ hf).mp hε
  apply hE.trans_lt
  apply (div_lt_iff₀ hp).2
  calc
    (Nat.factorial m:ℝ)/r^m*ε*r^m = ε*(Nat.factorial m:ℝ) := by field_simp [hp.ne']; ring
    _ < δ*r^m := hh

theorem simultaneous_jet_transfer (r δ ε : ℝ) (M : ℕ) (E : ℕ → ℝ)
    (hr : 0 < r) (he : 0 < ε)
    (hε : ∀ m ≤ M, ε < δ*r^m/(Nat.factorial m:ℝ))
    (hE : ∀ m ≤ M, E m ≤ (Nat.factorial m:ℝ)/r^m*ε) :
    ∀ m ≤ M, E m < δ := by
  intro m hm
  exact cauchy_jet_transfer r δ ε m hr he (hε m hm) (E m) (hE m hm)
#print axioms denominator_identity
#print axioms denominator_positive
#print axioms resolvent_real
#print axioms resolvent_half_identity
#print axioms normsq_lt_one
#print axioms strict_resolvent_half
#print axioms uniform_resolvent_lower
#print axioms lower_gt_half
#print axioms support_disc
#print axioms support_uniform
#print axioms support_lower
#print axioms weighted_support_lower
#print axioms measure_lower
#print axioms measure_strict_half
#print axioms series_nonzero
#print axioms cyclohedral_real_bound
#print axioms cyclohedral_norm_bound
#print axioms geometric_remainder
#print axioms denominator_norm_lower
#print axioms geometric_remainder_bound
#print axioms uniform_weighted_tail
#print axioms translated_strip
#print axioms pole_outside_disc
#print axioms cauchy_jet_transfer
#print axioms simultaneous_jet_transfer
end Manuscript17.Dec16MomentPositivity
