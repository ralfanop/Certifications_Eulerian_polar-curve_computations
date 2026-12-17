import SpecialImaginaryPoint.EulerianQuaternionBetaIdentification
import SpecialImaginaryPoint.EulerianStieltjesJensenBounds

/-! The actual weighted Beta(1/2,3/2) integrals in M14, including
all orders, normalized moments, finite signed remainder and Jensen
estimates. Imports the already certified angular estimates and the
actual quaternion marginal. -/
noncomputable section
namespace Manuscript14.WeightedBetaBridge
open M14.EulerianSpin MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

def betaWeight (u : ℝ) (n : ℕ) (x : ℝ) : ℝ := x^n/(1+u*x)
def betaResolvent (u : ℝ) (n : ℕ) : ℝ :=
  ∫ x, betaWeight u n x ∂catalanBetaMeasure

theorem weighted_half (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    weightedResolvent u n =
      ∫ t in Ioo (0:ℝ) (Real.pi/2),
        (4/Real.pi)*Real.cos t^2*betaWeight u n (Real.sin t^2) := by
  let f := weightedIntegrand u n
  have hc : Continuous f := weightedIntegrand_cont u hu n
  have hsymmetric : ∀ t : ℝ, f (Real.pi-t)=f t := by
    intro t
    simp [f,weightedIntegrand,stieltjesDen,Real.sin_pi_sub,Real.cos_pi_sub]
  have h := intervalIntegral.integral_comp_sub_left f (a:=0) (b:=Real.pi/2) Real.pi
  have hh : (∫ t in (0:ℝ)..(Real.pi/2), f t) =
      ∫ t in (Real.pi/2)..Real.pi, f t := by
    simp_rw [hsymmetric] at h
    convert h using 1 <;> ring
  have hleft : IntervalIntegrable f volume 0 (Real.pi/2) := hc.intervalIntegrable _ _
  have hright : IntervalIntegrable f volume (Real.pi/2) Real.pi := hc.intervalIntegrable _ _
  have ha := intervalIntegral.integral_add_adjacent_intervals hleft hright
  rw [← hh] at ha
  unfold weightedResolvent
  change (2/Real.pi)*(∫ t in (0:ℝ)..Real.pi, f t) = _
  rw [← ha,← two_mul,← mul_assoc,intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi/2),
      ← integral_const_mul,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp [f,weightedIntegrand,stieltjesDen,betaWeight]
  rw [pow_mul]
  ring

theorem beta_resolvent_eq (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    betaResolvent u n=weightedResolvent u n := by
  unfold betaResolvent
  rw [catalanBeta_measureIntegral,catalanBeta_setIntegral,weighted_half u hu n]

theorem beta_resolvent_density (u : ℝ) (n : ℕ) :
    betaResolvent u n=∫ x in Ioo (0:ℝ) 1,catalanBetaDensity x*betaWeight u n x :=
  catalanBeta_measureIntegral _

theorem beta_resolvent_nonneg (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ betaResolvent u n := by
  rw [beta_resolvent_eq u hu]
  exact weightedResolvent_nonneg u hu n

theorem beta_resolvent_recurrence (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    betaResolvent u n+u*betaResolvent u (n+1)=catMoment n := by
  simp_rw [beta_resolvent_eq u hu]
  exact weightedResolvent_recurrence u hu n

theorem beta_resolvent_zero (n : ℕ) : betaResolvent 0 n=catMoment n := by
  simpa using beta_resolvent_recurrence 0 (by norm_num) n

theorem beta_resolvent_lower (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    catMoment n/(1+u*momentMean n) ≤ betaResolvent u n := by
  rw [beta_resolvent_eq u hu]
  exact weighted_linear_lower u hu n

theorem beta_resolvent_upper (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    betaResolvent u n ≤ catMoment n*(1-u*momentMean n/(1+u)) := by
  rw [beta_resolvent_eq u hu]
  exact weighted_linear_upper u hu n

theorem beta_resolvent_le_moment (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    betaResolvent u n ≤ catMoment n := by
  have h := beta_resolvent_recurrence u hu n
  linarith [mul_nonneg hu (beta_resolvent_nonneg u hu (n+1))]

theorem beta_resolvent_haar (u : ℝ) : betaResolvent u 0=haarTransform u := by
  rw [beta_resolvent_density,haarTransform_beta]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  simp [betaWeight]

theorem beta_resolvent_closed (u : ℝ) (hu : 0 ≤ u) :
    betaResolvent u 0=2/(1+Real.sqrt (1+u)) := by
  rw [beta_resolvent_haar,haarTransform_closed u hu]

theorem catMoment_strict_pos (n : ℕ) : 0 < catMoment n := by
  induction n with
  | zero => rw [catMoment_zero]; norm_num
  | succ n ih =>
    have h := catMoment_recurrence n
    have hp : 0 < ((n:ℝ)+1/2)*catMoment n := mul_pos (by positivity) ih
    rw [← h] at hp
    exact pos_of_mul_pos_right hp (show 0 ≤ (n:ℝ)+2 by positivity)

theorem catMoment_strict_decrease (n : ℕ) : catMoment (n+1)<catMoment n := by
  rw [momentMean_ratio]
  have hm : momentMean n < 1 := by
    unfold momentMean
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  simpa using mul_lt_mul_of_pos_right hm (catMoment_strict_pos n)

theorem catMoment_le_one (n : ℕ) : catMoment n≤1 := by
  induction n with
  | zero => rw [catMoment_zero]
  | succ n ih => exact (catMoment_strict_decrease n).le.trans ih

theorem beta_resolvent_pos (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    0 < betaResolvent u n :=
  (div_pos (catMoment_strict_pos n) (by
    have h := momentMean_nonneg n
    positivity)).trans_le (beta_resolvent_lower u hu n)

theorem beta_resolvent_strict_upper (u : ℝ) (hu : 0 < u) (n : ℕ) :
    betaResolvent u n < catMoment n := by
  have h := beta_resolvent_recurrence u hu.le n
  linarith [mul_pos hu (beta_resolvent_pos u hu.le (n+1))]

def normalizedBeta (u : ℝ) (n : ℕ) : ℝ := betaResolvent u n/catMoment n

theorem normalizedBeta_zero (n : ℕ) : normalizedBeta 0 n=1 := by
  rw [normalizedBeta,beta_resolvent_zero,div_self (catMoment_strict_pos n).ne']

theorem normalizedBeta_pos (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    0 < normalizedBeta u n := div_pos (beta_resolvent_pos u hu n) (catMoment_strict_pos n)

theorem normalizedBeta_lt_one (u : ℝ) (hu : 0 < u) (n : ℕ) :
    normalizedBeta u n<1 := by
  unfold normalizedBeta
  exact (div_lt_one (catMoment_strict_pos n)).2 (beta_resolvent_strict_upper u hu n)

theorem normalizedBeta_recurrence (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    normalizedBeta u n+u*momentMean n*normalizedBeta u (n+1)=1 := by
  unfold normalizedBeta
  have h := beta_resolvent_recurrence u hu n
  have hm := momentMean_ratio n
  have hp := (catMoment_strict_pos n).ne'
  have hp' := (catMoment_strict_pos (n+1)).ne'
  field_simp [hp,hp']
  linear_combination catMoment (n+1)*h - u*betaResolvent u (n+1)*hm

theorem normalizedBeta_lower (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    1/(1+u*momentMean n) ≤ normalizedBeta u n := by
  unfold normalizedBeta
  apply (le_div_iff₀ (catMoment_strict_pos n)).2
  simpa [div_eq_mul_inv,mul_comm] using beta_resolvent_lower u hu n

theorem normalizedBeta_upper (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    normalizedBeta u n ≤ 1-u*momentMean n/(1+u) := by
  unfold normalizedBeta
  apply (div_le_iff₀ (catMoment_strict_pos n)).2
  simpa [mul_comm] using beta_resolvent_upper u hu n

def shiftedTaylor (u : ℝ) (n N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N+1),(-u)^k*catMoment (n+k)

theorem shiftedTaylor_zero (u : ℝ) (n : ℕ) : shiftedTaylor u n 0=catMoment n := by
  simp [shiftedTaylor]

theorem shiftedTaylor_succ (u : ℝ) (n N : ℕ) :
    shiftedTaylor u n (N+1)=shiftedTaylor u n N+(-u)^(N+1)*catMoment (n+(N+1)) := by
  unfold shiftedTaylor
  rw [Finset.sum_range_succ]

theorem beta_shifted_split (u : ℝ) (hu : 0 ≤ u) (n N : ℕ) :
    betaResolvent u n=shiftedTaylor u n N+(-u)^(N+1)*betaResolvent u (n+(N+1)) := by
  induction N with
  | zero =>
    rw [shiftedTaylor_zero]
    simp only [zero_add,pow_one]
    linarith [beta_resolvent_recurrence u hu n]
  | succ N ih =>
    have h := beta_resolvent_recurrence u hu (n+(N+1))
    have he : betaResolvent u (n+(N+1))=
        catMoment (n+(N+1))-u*betaResolvent u (n+(N+1)+1) := by linarith
    rw [ih,he,shiftedTaylor_succ,pow_succ (-u) (N+1)]
    rw [show n+(N+1)+1=n+(N+1+1) by omega]
    ring

theorem beta_shifted_signed_error (u : ℝ) (hu : 0 ≤ u) (n N : ℕ) :
    betaResolvent u n-shiftedTaylor u n N=(-u)^(N+1)*betaResolvent u (n+(N+1)) := by
  rw [beta_shifted_split u hu n N,add_sub_cancel_left]

theorem beta_shifted_abs_error (u : ℝ) (hu : 0 ≤ u) (n N : ℕ) :
    |betaResolvent u n-shiftedTaylor u n N|=u^(N+1)*betaResolvent u (n+(N+1)) := by
  rw [beta_shifted_signed_error u hu n N,abs_mul,abs_pow,abs_neg,abs_of_nonneg hu,
    abs_of_nonneg (beta_resolvent_nonneg u hu _)]

theorem beta_shifted_error_bound (u : ℝ) (hu : 0 ≤ u) (n N : ℕ) :
    |betaResolvent u n-shiftedTaylor u n N|≤u^(N+1)*catMoment (n+(N+1)) := by
  rw [beta_shifted_abs_error u hu n N]
  exact mul_le_mul_of_nonneg_left (beta_resolvent_le_moment u hu _) (pow_nonneg hu _)

theorem beta_shifted_error_lower (u : ℝ) (hu : 0 ≤ u) (n N : ℕ) :
    u^(N+1)*(catMoment (n+(N+1))/(1+u*momentMean (n+(N+1))))≤
      |betaResolvent u n-shiftedTaylor u n N| := by
  rw [beta_shifted_abs_error u hu n N]
  exact mul_le_mul_of_nonneg_left (beta_resolvent_lower u hu _) (pow_nonneg hu _)

theorem beta_shifted_error_upper (u : ℝ) (hu : 0 ≤ u) (n N : ℕ) :
    |betaResolvent u n-shiftedTaylor u n N|≤
      u^(N+1)*(catMoment (n+(N+1))*(1-u*momentMean (n+(N+1))/(1+u))) := by
  rw [beta_shifted_abs_error u hu n N]
  exact mul_le_mul_of_nonneg_left (beta_resolvent_upper u hu _) (pow_nonneg hu _)

theorem beta_even_trunc_upper (u : ℝ) (hu : 0 < u) (n k : ℕ) :
    betaResolvent u n<shiftedTaylor u n (2*k) := by
  have he := beta_shifted_signed_error u hu.le n (2*k)
  have hp : 0 < u^(2*k)*betaResolvent u (n+(2*k+1)) :=
    mul_pos (pow_pos hu _) (beta_resolvent_pos u hu.le _)
  rw [pow_succ, pow_mul, neg_sq, ← pow_mul] at he
  nlinarith [mul_pos hu hp]

theorem beta_odd_trunc_lower (u : ℝ) (hu : 0 < u) (n k : ℕ) :
    shiftedTaylor u n (2*k+1)<betaResolvent u n := by
  have he := beta_shifted_signed_error u hu.le n (2*k+1)
  rw [show 2*k+1+1=2*(k+1) by omega,pow_mul,neg_sq,← pow_mul] at he
  linarith [mul_pos (pow_pos hu (2*(k+1))) (beta_resolvent_pos u hu.le (n+2*(k+1)))]

theorem beta_shifted_converges (u : ℝ) (hu : 0 ≤ u) (hu1 : u<1) (n : ℕ) :
    Tendsto (shiftedTaylor u n) atTop (𝓝 (betaResolvent u n)) := by
  have ht : Tendsto (fun N : ℕ=>u^(N+1)) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖u‖<1 by simpa [Real.norm_eq_abs,abs_of_nonneg hu] using hu1)
    simpa only [pow_succ,zero_mul] using hh.mul_const u
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _=>dist_nonneg) _ ht
  intro N
  rw [Real.dist_eq,abs_sub_comm]
  exact (beta_shifted_error_bound u hu n N).trans
    (by simpa using mul_le_mul_of_nonneg_left (catMoment_le_one (n+(N+1))) (pow_nonneg hu _))

end Manuscript14.WeightedBetaBridge

#print axioms Manuscript14.WeightedBetaBridge.betaWeight
#print axioms Manuscript14.WeightedBetaBridge.betaResolvent
#print axioms Manuscript14.WeightedBetaBridge.weighted_half
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_eq
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_density
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_nonneg
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_recurrence
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_zero
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_lower
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_upper
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_le_moment
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_haar
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_closed
#print axioms Manuscript14.WeightedBetaBridge.catMoment_strict_pos
#print axioms Manuscript14.WeightedBetaBridge.catMoment_strict_decrease
#print axioms Manuscript14.WeightedBetaBridge.catMoment_le_one
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_pos
#print axioms Manuscript14.WeightedBetaBridge.beta_resolvent_strict_upper
#print axioms Manuscript14.WeightedBetaBridge.normalizedBeta
#print axioms Manuscript14.WeightedBetaBridge.normalizedBeta_zero
#print axioms Manuscript14.WeightedBetaBridge.normalizedBeta_pos
#print axioms Manuscript14.WeightedBetaBridge.normalizedBeta_lt_one
#print axioms Manuscript14.WeightedBetaBridge.normalizedBeta_recurrence
#print axioms Manuscript14.WeightedBetaBridge.normalizedBeta_lower
#print axioms Manuscript14.WeightedBetaBridge.normalizedBeta_upper
#print axioms Manuscript14.WeightedBetaBridge.shiftedTaylor
#print axioms Manuscript14.WeightedBetaBridge.shiftedTaylor_zero
#print axioms Manuscript14.WeightedBetaBridge.shiftedTaylor_succ
#print axioms Manuscript14.WeightedBetaBridge.beta_shifted_split
#print axioms Manuscript14.WeightedBetaBridge.beta_shifted_signed_error
#print axioms Manuscript14.WeightedBetaBridge.beta_shifted_abs_error
#print axioms Manuscript14.WeightedBetaBridge.beta_shifted_error_bound
#print axioms Manuscript14.WeightedBetaBridge.beta_shifted_error_lower
#print axioms Manuscript14.WeightedBetaBridge.beta_shifted_error_upper
#print axioms Manuscript14.WeightedBetaBridge.beta_even_trunc_upper
#print axioms Manuscript14.WeightedBetaBridge.beta_odd_trunc_lower
#print axioms Manuscript14.WeightedBetaBridge.beta_shifted_converges
