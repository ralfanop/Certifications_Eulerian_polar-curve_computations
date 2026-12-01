import SpecialImaginaryPoint.EulerianPascalComplexPeriod

/-! M14.130 (256): actual normalized complex elliptic integral on
the unit disk. The square root is the principal complex power 1/2.
The integration/series interchange is justified by a geometric majorant
in the compact-interval continuous-map norm. -/
open scoped BigOperators
open Polynomial MeasureTheory TopologicalSpace
noncomputable section
namespace Manuscript14PascalComplexPeriod
set_option maxHeartbeats 2000000

def halfCoeff (n : ℕ) : ℂ := (Nat.centralBinom n:ℂ)/4^n

theorem halfCoeff_norm (n : ℕ) : ‖halfCoeff n‖≤1 := by
  unfold halfCoeff
  rw [norm_div,norm_pow,Complex.norm_natCast,show ‖(4:ℂ)‖=4 by norm_num]
  exact (div_le_one (by positivity)).2 (by exact_mod_cast Nat.centralBinom_le_four_pow n)

theorem halfCoeff_sq (n : ℕ) : halfCoeff n^2=coeff n := by
  rw [coeff_complex_formula]
  unfold halfCoeff
  rw [div_pow,← pow_mul,mul_comm n 2,pow_mul]
  norm_num

theorem halfPochhammer_smeval (n : ℕ) :
    (ascPochhammer ℕ n).smeval (1/2:ℂ) =
      (Nat.centralBinom n:ℂ)*(n.factorial:ℂ)/4^n := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    rw [ascPochhammer_succ_right,smeval_mul,smeval_add,smeval_X,← C_eq_natCast,
      smeval_C,pow_one,pow_zero,nsmul_eq_mul,mul_one,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have h : ((n:ℂ)+1)*(Nat.centralBinom (n+1):ℂ) =
      2*(2*(n:ℂ)+1)*(Nat.centralBinom n:ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    calc
      _ = (2*(2*(n:ℂ)+1)*(Nat.centralBinom n:ℂ))*(n.factorial:ℂ)/(4^n*4) := by push_cast; ring
      _ = _ := by rw [← h]; ring

theorem halfChoose (n : ℕ) :
    Ring.choose ((1/2:ℂ)+(n:ℂ)-1) n=halfCoeff n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2:ℂ) n
  rw [Ring.multichoose_eq,nsmul_eq_mul,halfPochhammer_smeval] at h
  have hf : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ hf
  rw [h]
  unfold halfCoeff
  ring

theorem binomial_half_sum (w : ℂ) (hw : ‖w‖<1) :
    (∑' n : ℕ, halfCoeff n*w^n)=1/(1-w)^((1/2:ℂ)) := by
  have hb : w ∈ Metric.eball (0:ℂ) 1 := by
    rw [Metric.mem_eball,edist_eq_enorm_sub,sub_zero]
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1) |>.2 hw
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1/2:ℂ)).hasSum hb
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,halfChoose,smul_eq_mul,zero_add] at h
  exact h.tsum_eq

theorem half_sine_moment (n : ℕ) :
    (2/Real.pi)*(∫ x in (0:ℝ)..Real.pi/2, Real.sin x^(2*n)) =
      (Nat.centralBinom n:ℝ)/4^n := by
  have hc : Continuous (fun x:ℝ => Real.sin x^(2*n)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) 0 (Real.pi/2)) (hc.intervalIntegrable (μ:=volume) (Real.pi/2) Real.pi)
  have href := intervalIntegral.integral_comp_sub_left
    (f:=fun x:ℝ=>Real.sin x^(2*n)) (a:=0) (b:=Real.pi/2) Real.pi
  have hsym : (∫ x in Real.pi/2..Real.pi, Real.sin x^(2*n)) =
      ∫ x in (0:ℝ)..Real.pi/2, Real.sin x^(2*n) := by
    simpa [Real.sin_pi_sub,show Real.pi-Real.pi/2=Real.pi/2 by ring] using href.symm
  rw [hsym] at hsplit
  have hm := Manuscript14Section89.arcsine_moment n
  rw [← hsplit,← Nat.centralBinom_eq_two_mul_choose] at hm
  linear_combination hm

def ellipticTerm (z : ℂ) (n : ℕ) : C(ℝ,ℂ) where
  toFun x := halfCoeff n*z^n*(Real.sin x:ℂ)^(2*n)
  continuous_toFun := by fun_prop

theorem ellipticTerm_norm (z : ℂ) (n : ℕ) (x : ℝ) :
    ‖ellipticTerm z n x‖ ≤ ‖z‖^n := by
  change ‖halfCoeff n*z^n*(Real.sin x:ℂ)^(2*n)‖≤_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hs : |Real.sin x|≤1 := abs_le.mpr ⟨Real.neg_one_le_sin x,Real.sin_le_one x⟩
  have hp : |Real.sin x|^(2*n)≤1 := pow_le_one₀ (abs_nonneg _) hs
  calc
    _ ≤ 1*‖z‖^n*1 := mul_le_mul (mul_le_mul_of_nonneg_right (halfCoeff_norm n) (by positivity)) hp (by positivity) (by positivity)
    _ = _ := by ring

theorem ellipticTerm_summable (z : ℂ) (hz : ‖z‖<1) :
    Summable (fun n:ℕ => ‖(ellipticTerm z n).restrict
      (⟨Set.uIcc (0:ℝ) (Real.pi/2),isCompact_uIcc⟩ : Compacts ℝ)‖) := by
  apply Summable.of_nonneg_of_le (fun n=>norm_nonneg _) _ (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro n
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  exact ellipticTerm_norm z n x

theorem ellipticTerm_integral (z : ℂ) (n : ℕ) :
    (2/(Real.pi:ℂ))*(∫ x in (0:ℝ)..Real.pi/2, ellipticTerm z n x) =
      coeff n*z^n := by
  change (2/(Real.pi:ℂ))*(∫ x in (0:ℝ)..Real.pi/2,
      halfCoeff n*z^n*(Real.sin x:ℂ)^(2*n)) = _
  rw [intervalIntegral.integral_const_mul]
  simp_rw [← Complex.ofReal_pow,intervalIntegral.integral_ofReal]
  have h : (2/(Real.pi:ℂ))*(↑(∫ x in (0:ℝ)..Real.pi/2,Real.sin x^(2*n)):ℂ) = halfCoeff n := by
    unfold halfCoeff
    have h := congrArg Complex.ofReal (half_sine_moment n)
    push_cast at h
    exact h
  rw [← halfCoeff_sq]
  calc
    _ = (halfCoeff n*z^n)*((2/(Real.pi:ℂ))*(↑(∫ x in (0:ℝ)..Real.pi/2,Real.sin x^(2*n)):ℂ)) := by ring
    _ = _ := by rw [h]; ring

theorem ellipticTerm_pointwise (z : ℂ) (hz : ‖z‖<1) (x : ℝ) :
    (∑' n : ℕ, ellipticTerm z n x) =
      1/(1-z*(Real.sin x:ℂ)^2)^((1/2:ℂ)) := by
  have hs : ‖(Real.sin x:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨Real.neg_one_le_sin x,Real.sin_le_one x⟩
  have hw : ‖z*(Real.sin x:ℂ)^2‖<1 := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖z‖*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hs) (norm_nonneg z)
      _ < 1 := by simpa using hz
  rw [← binomial_half_sum _ hw]
  apply tsum_congr
  intro n
  change halfCoeff n*z^n*(Real.sin x:ℂ)^(2*n) = _
  rw [mul_pow,pow_mul]
  ring

theorem elliptic_period_unit_disk (z : ℂ) (hz : ‖z‖<1) :
    period z = (2/(Real.pi:ℂ))*(∫ x in (0:ℝ)..Real.pi/2,
      1/(1-z*(Real.sin x:ℂ)^2)^((1/2:ℂ))) := by
  unfold period
  calc
    _ = ∑' n:ℕ, (2/(Real.pi:ℂ))*(∫ x in (0:ℝ)..Real.pi/2, ellipticTerm z n x) :=
      tsum_congr (fun n => (ellipticTerm_integral z n).symm)
    _ = (2/(Real.pi:ℂ))*(∑' n:ℕ, ∫ x in (0:ℝ)..Real.pi/2, ellipticTerm z n x) := by rw [tsum_mul_left]
    _ = (2/(Real.pi:ℂ))*(∫ x in (0:ℝ)..Real.pi/2, ∑' n:ℕ, ellipticTerm z n x) := by
      rw [intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (ellipticTerm_summable z hz)]
    _ = _ := by congr 1; apply intervalIntegral.integral_congr; intro x hx; exact ellipticTerm_pointwise z hz x

theorem eq256_elliptic_green (q : ℂ) (hq : ‖q‖<1/4) :
    green q = (2/(Real.pi:ℂ))*(∫ x in (0:ℝ)..Real.pi/2,
      1/(1-16*q^2*(Real.sin x:ℂ)^2)^((1/2:ℂ))) := by
  have hz : ‖(16:ℂ)*q^2‖<1 := by
    rw [norm_mul,norm_pow,show ‖(16:ℂ)‖=16 by norm_num]
    nlinarith [norm_nonneg q]
  rw [← green_substitution]
  exact elliptic_period_unit_disk _ hz

#print axioms Manuscript14PascalComplexPeriod.halfCoeff_norm
#print axioms Manuscript14PascalComplexPeriod.halfCoeff_sq
#print axioms Manuscript14PascalComplexPeriod.halfPochhammer_smeval
#print axioms Manuscript14PascalComplexPeriod.halfChoose
#print axioms Manuscript14PascalComplexPeriod.binomial_half_sum
#print axioms Manuscript14PascalComplexPeriod.half_sine_moment
#print axioms Manuscript14PascalComplexPeriod.ellipticTerm_norm
#print axioms Manuscript14PascalComplexPeriod.ellipticTerm_summable
#print axioms Manuscript14PascalComplexPeriod.ellipticTerm_integral
#print axioms Manuscript14PascalComplexPeriod.ellipticTerm_pointwise
#print axioms Manuscript14PascalComplexPeriod.elliptic_period_unit_disk
#print axioms Manuscript14PascalComplexPeriod.eq256_elliptic_green
end Manuscript14PascalComplexPeriod
