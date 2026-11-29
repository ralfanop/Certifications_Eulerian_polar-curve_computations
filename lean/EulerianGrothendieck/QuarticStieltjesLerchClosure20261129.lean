import EulerianGrothendieck.QuarticStieltjesLerchReflection20261129
import EulerianGrothendieck.QuarticStieltjesConnon20261129

namespace M12.QuarticStieltjesLerchClosure
noncomputable section
open Set Filter HurwitzZeta
open M12.QuarticStieltjesHurwitz M12.QuarticStieltjesOrdinary
open M12.QuarticStieltjesLerchReflection
open scoped Topology

def lerchDomain : Set ℂ := {s | -1 < s.re}

def lerchLimit (s : ℂ) : ℂ :=
  lerchApprox 0 s + ∑' n : ℕ, (lerchApprox (n+1) s - lerchApprox n s)

theorem lerch_telescope (N : ℕ) (s : ℂ) :
    lerchApprox 0 s + ∑ n ∈ Finset.range N,
      (lerchApprox (n+1) s - lerchApprox n s) = lerchApprox N s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    abel

theorem lerch_local_limit :
    TendstoLocallyUniformlyOn lerchApprox lerchLimit atTop lerchDomain := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  let a : ℝ := (z.re-1)/2
  let C : ℝ := ‖z*(z+1)‖+1
  let V : Set ℂ := {w | a < w.re ∧ ‖w*(w+1)‖ < C}
  have ha : -1 < a := by
    change -1 < z.re at hz
    dsimp [a]
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (by fun_prop : Continuous (fun w : ℂ => ‖w*(w+1)‖)) continuous_const)
  have hzV : z ∈ V := by
    change a < z.re ∧ ‖z*(z+1)‖ < C
    change -1 < z.re at hz
    dsimp [a,C]
    constructor <;> linarith
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hzV), ?_⟩
  have hu : Summable (fun n : ℕ => (5/8:ℝ)*C*(n:ℝ)^(-a-2)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -a-2 < -1)).mul_left _
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ w ∈ V,
      ‖lerchApprox (n+1) w-lerchApprox n w‖ ≤ (5/8:ℝ)*C*(n:ℝ)^(-a-2) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn w hw
    change a < w.re ∧ ‖w*(w+1)‖ < C at hw
    have h := lerch_increment_bound n hn w (ha.trans hw.1)
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))
    refine h.trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hw.2.le (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hw.1]))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
  have hsum := tendstoUniformlyOn_tsum_nat_eventually
    (f := fun n w => lerchApprox (n+1) w - lerchApprox n w) hu hbound
  rw [Metric.tendstoUniformlyOn_iff] at hsum ⊢
  intro ε hε
  filter_upwards [hsum ε hε] with n hn w hw
  have hh := hn w hw
  unfold lerchLimit
  rw [← lerch_telescope n w]
  simpa [dist_eq_norm, add_sub_add_left_eq_sub] using hh

/-- On the domain of absolute convergence, the Euler-regularized sums
converge to the genuine Hurwitz difference. The correction vanishes
independently of any assertion about the Hurwitz derivative at zero. -/
theorem lerch_right_limit (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun n => lerchApprox n s) atTop (𝓝 (hurwitzDifference s)) := by
  let f : ℕ → ℂ := fun k => 1 / ((k:ℂ) + ((1/4:ℝ):ℂ)) ^ s -
    1 / ((k:ℂ) + ((3/4:ℝ):ℂ)) ^ s
  have hsum : HasSum f (hurwitzDifference s) := difference_series hs
  have hh : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1), f k)
      atTop (𝓝 (hurwitzDifference s)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ => Complex.exp (-s*(Real.log (n:ℝ):ℂ))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht' : Tendsto (fun n : ℕ => (n:ℝ)^(-s.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp
        tendsto_natCast_atTop_atTop
    apply ht'.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
    change (n:ℝ)^(-s.re) = ‖Complex.exp (-s*(Real.log (n:ℝ):ℂ))‖
    rw [exp_log_eq_cpow s _ hpos, Complex.norm_cpow_eq_rpow_re_of_pos hpos] <;> simp
  have htotal := hh.add (ht.const_mul (1/2:ℂ))
  rw [mul_zero, add_zero] at htotal
  apply htotal.congr'
  filter_upwards [] with n
  change (∑ k ∈ Finset.range (n+1), f k) +
    (1/2:ℂ)*Complex.exp (-s*(Real.log (n:ℝ):ℂ)) = lerchApprox n s
  unfold lerchApprox
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  unfold f
  rw [exp_log_eq_cpow s ((k:ℝ)+1/4) (by positivity),
    exp_log_eq_cpow s ((k:ℝ)+3/4) (by positivity)]
  rw [Complex.cpow_neg, Complex.cpow_neg]
  push_cast <;> simp only [one_div]


theorem lerch_limit_eq : EqOn lerchLimit hurwitzDifference lerchDomain := by
  have hU : IsOpen lerchDomain := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ lerchDomain := by
    intro x hx y hy a b ha hb hab
    change -1 < x.re at hx
    change -1 < y.re at hy
    change -1 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ha' : a = 0
    · have hb' : b = 1 := by linarith
      simpa [ha',hb'] using hy
    · nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm ha')) (show 0 < x.re+1 by linarith),
        mul_nonneg hb (show 0 ≤ y.re+1 by linarith)]
  have hf : AnalyticOnNhd ℂ lerchLimit lerchDomain :=
    (lerch_local_limit.differentiableOn (Eventually.of_forall
      (fun n => (lerchApprox_entire n).differentiableOn)) hU).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ hurwitzDifference lerchDomain :=
    difference_entire.differentiableOn.analyticOnNhd hU
  have he : lerchLimit =ᶠ[𝓝 (2:ℂ)] hurwitzDifference := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with z hz
    exact tendsto_nhds_unique (lerch_local_limit.tendsto_at
      (show z ∈ lerchDomain by change -1 < z.re; linarith)) (lerch_right_limit z hz)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconv.isPreconnected
    (show (2:ℂ) ∈ lerchDomain by norm_num [lerchDomain]) he

theorem lerch_locally_uniform :
    TendstoLocallyUniformlyOn lerchApprox hurwitzDifference atTop
      {s : ℂ | -1 < s.re} :=
  lerch_local_limit.congr_right lerch_limit_eq

theorem actual_lerch_zero : hurwitzDifference 0 = 1/2 := by
  have h := lerch_locally_uniform.tendsto_at
    (show (0:ℂ) ∈ {s : ℂ | -1 < s.re} by norm_num)
  simp only [lerchApprox_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem actual_lerch_derivative :
    HasDerivAt hurwitzDifference
      ((Real.log (Real.Gamma (1/4))-Real.log (Real.Gamma (3/4)):ℝ):ℂ) 0 :=
  lerch_from_locally_uniform lerch_locally_uniform

theorem actual_connon :
    stieltjesFirst quarter - stieltjesFirst threeQuarter =
      - (Real.pi:ℂ) * ((Real.eulerMascheroniConstant:ℂ) +
       4*(Real.log 2:ℂ) + 3*(Real.log Real.pi:ℂ) - 4*(Real.log (Real.Gamma (1/4)):ℂ)) := by
  have h := differentiated_completed _ actual_lerch_zero actual_lerch_derivative
  have hd := ordinary_difference_derivative.deriv
  rw [hd] at h
  have hl := congrArg (fun x : ℝ => (x:ℂ)) M12.QuarticStieltjesConnon.lerch_log_reduction
  push_cast at hl
  have h2C : Complex.log (2:ℂ) = (Real.log 2:ℂ) := by
    rw [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h4C : Complex.log (4:ℂ) = (Real.log 4:ℂ) := by
    rw [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  rw [← Complex.ofReal_log Real.pi_pos.le, h2C, h4C] at h
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at h
  push_cast at h
  linear_combination -h + 2*(Real.pi:ℂ)*hl

#print axioms lerch_telescope
#print axioms lerch_local_limit
#print axioms lerch_right_limit
#print axioms lerch_limit_eq
#print axioms lerch_locally_uniform
#print axioms actual_lerch_zero
#print axioms actual_lerch_derivative
#print axioms actual_connon
end
end M12.QuarticStieltjesLerchClosure
