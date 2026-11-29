import Mathlib
import EulerianGrothendieck.QuarticStieltjesOrdinary20261129

namespace M12.QuarticStieltjesLerchReflection
noncomputable section
open Set Filter HurwitzZeta
open M12.QuarticStieltjesHurwitz M12.QuarticStieltjesOrdinary
open scoped Topology

def betaD (s : ℂ) : ℂ := Complex.exp (-s * Complex.log 4) * hurwitzDifference s

theorem betaD_entire : Differentiable ℂ betaD :=
  ((differentiable_id.neg.mul_const _).cexp).mul difference_entire

theorem scale_four (n : ℕ) (a : ℝ) (ha : 0 < a) (s : ℂ) :
    ((4*n+4*a:ℝ):ℂ)^s = (4:ℂ)^s * ((n:ℂ)+(a:ℂ))^s := by
  rw [show (4*n+4*a:ℝ) = 4*((n:ℝ)+a) by ring, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  push_cast
  norm_num

theorem exp_scale (s : ℂ) :
    Complex.exp (-s * Complex.log 4) = 1/(4:ℂ)^s := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (4:ℂ) ≠ 0),
    show -s * Complex.log 4 = -(Complex.log 4 * s) by ring, Complex.exp_neg, one_div]

theorem quarter_sine_even (n : ℕ) :
    Real.sin (2 * Real.pi * (1/4) * (2*n:ℕ)) = 0 := by
  push_cast
  rw [show 2 * Real.pi * (1/4) * (2*(n:ℝ)) = (n:ℝ)*Real.pi by ring]
  exact Real.sin_nat_mul_pi n

theorem quarter_sine_one (n : ℕ) :
    Real.sin (2 * Real.pi * (1/4) * (4*n+1:ℕ)) = 1 := by
  push_cast
  rw [show 2 * Real.pi * (1/4) * (4*(n:ℝ)+1) =
    Real.pi/2 + (n:ℝ)*(2*Real.pi) by ring]
  rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

theorem quarter_sine_three (n : ℕ) :
    Real.sin (2 * Real.pi * (1/4) * (4*n+3:ℕ)) = -1 := by
  push_cast
  rw [show 2 * Real.pi * (1/4) * (4*(n:ℝ)+3) =
    (Real.pi/2 + Real.pi) + (n:ℝ)*(2*Real.pi) by ring]
  rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]

theorem sine_beta_right {s : ℂ} (hs : 1 < s.re) :
    sinZeta quarter s = betaD s := by
  let f : ℕ → ℂ := fun n =>
    (Real.sin (2*Real.pi*(1/4)*(n:ℝ)):ℂ)/(n:ℂ)^s
  let c : ℂ := 1/(4:ℂ)^s
  have h1 := (hasSum_hurwitzZeta_of_one_lt_re (a := (1/4:ℝ)) (by norm_num) hs).mul_left c
  have h3 := (hasSum_hurwitzZeta_of_one_lt_re (a := (3/4:ℝ)) (by norm_num) hs).mul_left (-c)
  have he : HasSum (fun n => f (2*n)) 0 := by
    have hz : (fun n : ℕ => f (2*n)) = fun _ => (0:ℂ) := by
      funext n
      unfold f
      rw [quarter_sine_even]
      simp
    rw [hz]
    exact hasSum_zero
  have h01 : HasSum (fun n => f (2*(2*n)+1)) (c*hurwitzZeta quarter s) := by
    convert h1 using 1
    · funext n
      rw [show 2*(2*n)+1 = 4*n+1 by omega]
      unfold f
      rw [quarter_sine_one]
      push_cast
      rw [show (4*(n:ℂ)+1) = ((4*n+4*(1/4:ℝ):ℝ):ℂ) by push_cast; ring,
        scale_four n (1/4) (by norm_num)]
      unfold c
      simp only [add_comm (↑n : ℂ) ((↑(1/4:ℝ)):ℂ), add_comm (↑n : ℂ) ((↑(3/4:ℝ)):ℂ)]
      push_cast
      ring
    · rfl
  have h03 : HasSum (fun n => f (2*(2*n+1)+1)) (-c*hurwitzZeta threeQuarter s) := by
    convert h3 using 1
    · funext n
      rw [show 2*(2*n+1)+1 = 4*n+3 by omega]
      unfold f
      rw [quarter_sine_three]
      push_cast
      rw [show (4*(n:ℂ)+3) = ((4*n+4*(3/4:ℝ):ℝ):ℂ) by push_cast; ring,
        scale_four n (3/4) (by norm_num)]
      unfold c
      simp only [add_comm (↑n : ℂ) ((↑(1/4:ℝ)):ℂ), add_comm (↑n : ℂ) ((↑(3/4:ℝ)):ℂ)]
      push_cast
      ring
    · rfl
  have ho : HasSum (fun n => f (2*n+1)) (c*hurwitzZeta quarter s +
      -c*hurwitzZeta threeQuarter s) := HasSum.even_add_odd h01 h03
  have h := HasSum.even_add_odd he ho
  have hsine : HasSum f (sinZeta quarter s) := hasSum_nat_sinZeta (1/4:ℝ) hs
  rw [hsine.unique h, betaD, exp_scale, hurwitzDifference]
  unfold c
  ring

theorem sine_beta (s : ℂ) : sinZeta quarter s = betaD s := by
  have hd : Differentiable ℂ (sinZeta quarter) := differentiableAt_sinZeta quarter
  have hf : AnalyticOnNhd ℂ (sinZeta quarter) univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ betaD univ := betaD_entire.differentiableOn.analyticOnNhd isOpen_univ
  have h : sinZeta quarter =ᶠ[𝓝 (2:ℂ)] betaD := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact sine_beta_right hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ _) h (mem_univ s)

/-- Euler's Gamma ratio convergence is independent of Hurwitz derivatives. -/
theorem gamma_ratio_limit :
    Tendsto (fun n : ℕ => Real.GammaSeq (1/4) n / Real.GammaSeq (3/4) n)
      atTop (𝓝 (Real.Gamma (1/4) / Real.Gamma (3/4))) :=
  (Real.GammaSeq_tendsto_Gamma _).div (Real.GammaSeq_tendsto_Gamma _)
    (Real.Gamma_pos_of_pos (by norm_num)).ne'

theorem gamma_ratio_log_limit :
    Tendsto (fun n : ℕ => Real.log (Real.GammaSeq (1/4) n / Real.GammaSeq (3/4) n))
      atTop (𝓝 (Real.log (Real.Gamma (1/4)) - Real.log (Real.Gamma (3/4)))) := by
  have hp : 0 < Real.Gamma (1/4) := Real.Gamma_pos_of_pos (by norm_num)
  have hq : 0 < Real.Gamma (3/4) := Real.Gamma_pos_of_pos (by norm_num)
  rw [← Real.log_div hp.ne' hq.ne']
  exact (Real.continuousAt_log (div_ne_zero hp.ne' hq.ne')).tendsto.comp gamma_ratio_limit

theorem gammaR_two : Complex.Gammaℝ 2 = 1/(Real.pi:ℂ) := by
  rw [Complex.Gammaℝ_def]
  norm_num [Complex.Gamma_one, Complex.cpow_neg_one]

theorem gammaR_derivative_two :
    HasDerivAt Complex.Gammaℝ
      (-((Real.eulerMascheroniConstant:ℂ)+Complex.log (Real.pi:ℂ))/(2*(Real.pi:ℂ))) 2 := by
  have hi := hasDerivAt_id (2:ℂ)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow := (hi.neg.div_const (2:ℂ)).const_cpow (c := (Real.pi:ℂ)) (Or.inl hp)
  have hi' : HasDerivAt (fun z : ℂ => z/2) (1/2) 2 := hi.div_const 2
  have hG0 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant:ℂ)) ((fun z : ℂ => z/2) 2) := by
    norm_num only [div_self (by norm_num : (2:ℂ) ≠ 0)]
    exact Complex.hasDerivAt_Gamma_one
  have hG := hG0.comp (h := fun z : ℂ => z/2) 2 hi'
  have h := hpow.mul hG
  convert h using 1
  · funext z
    exact Complex.Gammaℝ_def z
  · norm_num [Function.comp_def, id, Complex.Gamma_one, Complex.cpow_neg_one]
    field_simp [hp] <;> ring

theorem completed_product_identity (s : ℂ)
    (h1 : 0 < (s+1).re) (h2 : 0 < (2-s).re) :
    (2-s).Gammaℝ * hurwitzDifference (1-s) =
      2*(s+1).Gammaℝ*betaD s := by
  rw [difference_odd, ← sine_beta, hurwitzZetaOdd, sinZeta, completed_quarter_reflection]
  rw [show (1-s+1:ℂ) = 2-s by ring]
  field_simp [Complex.Gammaℝ_ne_zero_of_re_pos h1,
    Complex.Gammaℝ_ne_zero_of_re_pos h2]

/-- Differentiation at the nonsingular point of the completed functional
equation. Only the Lerch value and derivative of the actual D at zero
remain as inputs in this declaration. -/
theorem differentiated_completed (d : ℂ)
    (h0 : hurwitzDifference 0 = 1/2)
    (hD : HasDerivAt hurwitzDifference d 0) :
    deriv hurwitzDifference 1 =
      (Real.pi:ℂ)*((Real.eulerMascheroniConstant:ℂ) + Complex.log (Real.pi:ℂ)
        + Complex.log 2 + Complex.log 4 - 2*d) := by
  have hBeta : HasDerivAt betaD (d - Complex.log 4 / 2) 0 := by
    have h := ((hasDerivAt_id (0:ℂ)).neg.mul_const (Complex.log 4)).cexp.mul hD
    convert h using 1
    · rfl
    · simp [h0, id]
      ring
  have hB0 : betaD 0 = 1/2 := by simp [betaD,h0]
  have hI := hasDerivAt_id (0:ℂ)
  have h2 : HasDerivAt (fun z : ℂ => 2-z) (-1) 0 := hI.const_sub (2:ℂ)
  have h1m : HasDerivAt (fun z : ℂ => 1-z) (-1) 0 := hI.const_sub (1:ℂ)
  have h1p : HasDerivAt (fun z : ℂ => z+1) 1 0 := hI.add_const (1:ℂ)
  have hG2 : HasDerivAt Complex.Gammaℝ (-((Real.eulerMascheroniConstant:ℂ)+Complex.log (Real.pi:ℂ))/(2*(Real.pi:ℂ))) ((fun z : ℂ => 2-z) 0) := by
    simpa only [sub_zero] using gammaR_derivative_two
  have hleftG := hG2.comp 0 h2
  have hG1 := Complex.hasDerivAt_Gammaℝ_one
  have hrightG := hG1.comp_of_eq 0 h1p (by simp)
  have hD1 : HasDerivAt hurwitzDifference (deriv hurwitzDifference 1) ((fun z : ℂ => 1-z) 0) := by
    simpa only [sub_zero] using (difference_entire 1).hasDerivAt
  have hleft := hleftG.mul (hD1.comp 0 h1m)
  have hright := (hrightG.mul hBeta).const_mul 2
  have he : (fun s : ℂ => (2-s).Gammaℝ * hurwitzDifference (1-s)) =ᶠ[𝓝 0]
      (fun s : ℂ => 2*(s+1).Gammaℝ*betaD s) := by
    have hA : {s : ℂ | 0 < (s+1).re} ∈ 𝓝 (0:ℂ) :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.add continuous_const))).mem_nhds (by norm_num)
    have hB : {s : ℂ | 0 < (2-s).re} ∈ 𝓝 (0:ℂ) :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.sub continuous_id))).mem_nhds (by norm_num)
    filter_upwards [hA,hB] with s hs ht
    exact completed_product_identity s hs ht
  have hval := completed_product_identity 0 (by norm_num) (by norm_num)
  rw [show (2:ℂ)-0=2 by ring, show (1:ℂ)-0=1 by ring,
      zero_add, gammaR_two, Complex.Gammaℝ_one, hB0] at hval
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : hurwitzDifference 1 = (Real.pi:ℂ) := by
    field_simp [hp] at hval
    linear_combination hval
  have hh := hleft.unique (hright.congr_of_eventuallyEq (by filter_upwards [he] with z hz; change (2 - z).Gammaℝ * hurwitzDifference (1 - z) = 2 * ((z + 1).Gammaℝ * betaD z); rw [hz]; ring))
  simp [Function.comp_def, id, gammaR_two, h1, hB0, Complex.Gammaℝ_one] at hh
  have hlog : Complex.log (4*(Real.pi:ℂ)) = Complex.log 4 + Complex.log (Real.pi:ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_log (by positivity),
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero,
      Complex.ofReal_add, Complex.ofReal_log (by norm_num), Complex.ofReal_log Real.pi_pos.le,
      Complex.ofReal_ofNat]
  have hlog4 : Complex.log (4:ℂ) = 2*Complex.log 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 4),
      show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
  rw [hlog] at hh
  linear_combination (norm := skip) -(Real.pi:ℂ)*hh + (Real.pi:ℂ)/2*hlog4
  field_simp [hp] <;> ring

/-- Euler-regularized finite sums, with N=n+1 to include precisely the
factors of GammaSeq n. The use of n instead of n+1 in the tail is legitimate
for n>0 and yields the exact Euler-product derivative. -/
def lerchApprox (n : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range (n+1),
    (Complex.exp (-s * (Real.log ((k:ℝ)+1/4):ℂ)) -
     Complex.exp (-s * (Real.log ((k:ℝ)+3/4):ℂ)))) +
    (1/2:ℂ)*Complex.exp (-s*(Real.log (n:ℝ):ℂ))

theorem lerchApprox_zero (n : ℕ) : lerchApprox n 0 = 1/2 := by
  simp [lerchApprox]

theorem lerchApprox_entire (n : ℕ) : Differentiable ℂ (lerchApprox n) := by
  unfold lerchApprox
  fun_prop

theorem lerchApprox_derivative (n : ℕ) :
    HasDerivAt (lerchApprox n)
      (∑ k ∈ Finset.range (n+1),
         ((Real.log ((k:ℝ)+3/4):ℂ) - (Real.log ((k:ℝ)+1/4):ℂ)) -
        (Real.log (n:ℝ):ℂ)/2) 0 := by
  have hExp (x : ℝ) :
      HasDerivAt (fun s : ℂ => Complex.exp (-s*(Real.log x:ℂ)))
        (-(Real.log x:ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).neg.mul_const (Real.log x:ℂ)).cexp
  have hSum : HasDerivAt (fun s : ℂ =>
      ∑ k ∈ Finset.range (n+1),
        (Complex.exp (-s*(Real.log ((k:ℝ)+1/4):ℂ)) -
         Complex.exp (-s*(Real.log ((k:ℝ)+3/4):ℂ))))
      (∑ k ∈ Finset.range (n+1),
         ((Real.log ((k:ℝ)+3/4):ℂ) - (Real.log ((k:ℝ)+1/4):ℂ))) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    convert (hExp ((k:ℝ)+1/4)).sub (hExp ((k:ℝ)+3/4)) using 1
    ring
  convert hSum.add ((hExp (n:ℝ)).const_mul (1/2:ℂ)) using 1
  · rfl
  · ring

theorem euler_product_log (n : ℕ) (hn : 0 < n) :
    Real.log (Real.GammaSeq (1/4) n / Real.GammaSeq (3/4) n) =
      (∑ k ∈ Finset.range (n+1),
        (Real.log ((k:ℝ)+3/4) - Real.log ((k:ℝ)+1/4))) -
      Real.log (n:ℝ)/2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  have h1 : (∏ k ∈ Finset.range (n+1), ((k:ℝ)+1/4)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => by positivity)
  have h3 : (∏ k ∈ Finset.range (n+1), ((k:ℝ)+3/4)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => by positivity)
  unfold Real.GammaSeq
  simp only [add_comm (1/4:ℝ), add_comm (3/4:ℝ)]
  rw [Real.log_div (div_ne_zero (mul_ne_zero (by positivity) hf) h1)
      (div_ne_zero (mul_ne_zero (by positivity) hf) h3),
    Real.log_div (mul_ne_zero (by positivity) hf) h1,
    Real.log_div (mul_ne_zero (by positivity) hf) h3,
    Real.log_mul (by positivity) hf, Real.log_mul (by positivity) hf,
    Real.log_rpow hn', Real.log_rpow hn',
    Real.log_prod (fun k _ => by positivity), Real.log_prod (fun k _ => by positivity),
    Finset.sum_sub_distrib]
  ring

theorem lerchApprox_derivatives_limit :
    Tendsto (fun n => deriv (lerchApprox n) 0) atTop
      (𝓝 ((Real.log (Real.Gamma (1/4)) - Real.log (Real.Gamma (3/4)):ℝ):ℂ)) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp gamma_ratio_log_limit
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change ((Real.log (Real.GammaSeq (1/4) n / Real.GammaSeq (3/4) n):ℝ):ℂ) = deriv (lerchApprox n) 0
  rw [(lerchApprox_derivative n).deriv, euler_product_log n hn]
  push_cast
  ring

/-- The remaining analytic obligation is explicit: locally uniform convergence
of the actual Euler-regularized sums to the Hurwitz difference. -/
theorem lerch_from_locally_uniform
    (h : TendstoLocallyUniformlyOn lerchApprox hurwitzDifference atTop
      {s : ℂ | -1 < s.re}) :
    HasDerivAt hurwitzDifference
      ((Real.log (Real.Gamma (1/4)) - Real.log (Real.Gamma (3/4)):ℝ):ℂ) 0 := by
  have hU : IsOpen {s : ℂ | -1 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hd := h.deriv (Eventually.of_forall (fun n => (lerchApprox_entire n).differentiableOn)) hU
  have hv := hd.tendsto_at (show (0:ℂ) ∈ {s : ℂ | -1 < s.re} by norm_num)
  have he := tendsto_nhds_unique hv lerchApprox_derivatives_limit
  exact he ▸ (difference_entire 0).hasDerivAt

/-! The second-order cancellation below uses the same type of pointwise
remainder domination as the certified central-slopes argument (preprint,
p. 23, Lemma 3.15 (90)), but is independently proved for complex powers.
No import of the differently pinned M11 library is required. -/

/-- A second-order remainder estimate for a translated pair of intervals.
The first-order terms cancel exactly. -/
theorem paired_increment_bound (f g h : ℝ → ℂ) (a C : ℝ)
    (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc a (a+2), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a (a+2), HasDerivAt g (h x) x)
    (hb : ∀ x ∈ Icc a (a+2), ‖h x‖ ≤ C) :
    ‖f (a+5/4) - f (a+7/4) + (1/2:ℝ) • (f (a+1) - f a)‖ ≤
      5/8*C := by
  let F : ℝ → ℂ := fun t =>
    f (a+5/4+t/2) - f (a+5/4) - (1/2:ℝ) • (f (a+t) - f a)
  let G : ℝ → ℂ := fun t => (1/2:ℝ) • (g (a+5/4+t/2) - g (a+t))
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      a+t ∈ Icc a (a+2) ∧ a+5/4+t/2 ∈ Icc a (a+2) := by
    rcases ht with ⟨hl,hu⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hF : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt F (G t) (Icc 0 1) t := by
    intro t ht
    have hA : HasDerivAt (fun u : ℝ => a+5/4+u/2) (1/2) t := by
      simpa using ((hasDerivAt_id t).div_const 2).const_add (a+5/4)
    have hB : HasDerivAt (fun u : ℝ => a+u) 1 t :=
      (hasDerivAt_id t).const_add a
    have ha := (hf _ (hmem t ht).2).scomp t hA
    have hb' := (hf _ (hmem t ht).1).scomp t hB
    have hd := (ha.sub_const (f (a+5/4))).sub
      ((hb'.sub_const (f a)).const_smul (1/2:ℝ))
    have he : HasDerivAt F (G t) t := by
      convert hd using 1
      · funext u
        simp only [F, Function.comp_def, Pi.sub_apply, Pi.smul_apply]
      · simp [G, smul_sub]
    exact he.hasDerivWithinAt
  have hG : ∀ t ∈ Icc (0:ℝ) 1, ‖G t‖ ≤ 5/8*C := by
    intro t ht
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg x hx).hasDerivWithinAt) hb (convex_Icc a (a+2))
      (hmem t ht).1 (hmem t ht).2
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    rw [show a+5/4+t/2-(a+t) = 5/4-t/2 by ring,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hm
    change ‖(1/2:ℝ) • (g (a+5/4+t/2)-g (a+t))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith [mul_nonneg hC ht0]
  have h01 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hF hG (convex_Icc (0:ℝ) 1) (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  have h0 : F 0 = 0 := by simp [F]
  rw [h0, sub_zero, show (1:ℝ)-0 = 1 by ring, norm_one, mul_one] at h01
  have he : f (a+5/4)-f (a+7/4)+(1/2:ℝ) • (f (a+1)-f a) = -F 1 := by
    unfold F
    rw [show a+5/4+(1:ℝ)/2 = a+7/4 by ring]
    abel
  rw [he, norm_neg]
  exact h01

theorem complex_power_derivative (c : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^c) (c*(x:ℂ)^(c-1)) x := by
  by_cases hc : c = 0
  · subst c
    simpa using (hasDerivAt_const x (1:ℂ))
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hc

theorem complex_power_second (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (-s)*(t:ℂ)^(-s-1))
      (s*(s+1)*(x:ℂ)^(-s-2)) x := by
  have hd := (complex_power_derivative (-s-1) x hx).const_mul (-s)
  rw [show -s-1-1 = -s-2 by ring] at hd
  convert hd using 1 <;> ring

theorem complex_power_second_bound (s : ℂ) (a x : ℝ)
    (ha : 0 < a) (hx : a ≤ x) (hs : -1 < s.re) :
    ‖s*(s+1)*(x:ℂ)^(-s-2)‖ ≤ ‖s*(s+1)‖ * a ^ (-s.re-2) := by
  have hx0 : 0 < x := ha.trans_le hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have he : (-s-2 : ℂ).re = -s.re-2 := by simp
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ha hx (by linarith)) (norm_nonneg _)

theorem exp_log_eq_cpow (s : ℂ) (x : ℝ) (hx : 0 < x) :
    Complex.exp (-s*(Real.log x:ℂ)) = (x:ℂ)^(-s) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hx.le]
  congr 1
  ring

/-- Actual uniformizable estimate of the increment; no convergence or
Hurwitz identity is assumed in its statement. -/
theorem lerch_increment_bound (n : ℕ) (hn : 0 < n) (s : ℂ)
    (hs : -1 < s.re) :
    ‖lerchApprox (n+1) s - lerchApprox n s‖ ≤
      (5/8:ℝ)*‖s*(s+1)‖*(n:ℝ)^(-s.re-2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let f : ℝ → ℂ := fun x => (x:ℂ)^(-s)
  let g : ℝ → ℂ := fun x => (-s)*(x:ℂ)^(-s-1)
  let h : ℝ → ℂ := fun x => s*(s+1)*(x:ℂ)^(-s-2)
  let C := ‖s*(s+1)‖*(n:ℝ)^(-s.re-2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hB := paired_increment_bound f g h (n:ℝ) C hC
    (fun x hx => complex_power_derivative (-s) x (hn'.trans_le hx.1))
    (fun x hx => complex_power_second s x (hn'.trans_le hx.1))
    (fun x hx => complex_power_second_bound s (n:ℝ) x hn' hx.1 hs)
  have he : lerchApprox (n+1) s - lerchApprox n s =
      f ((n:ℝ)+5/4) - f ((n:ℝ)+7/4) +
      (1/2:ℝ) • (f ((n:ℝ)+1) - f (n:ℝ)) := by
    unfold lerchApprox f
    rw [Finset.sum_range_succ]
    push_cast
    rw [exp_log_eq_cpow s ((n:ℝ)+1+1/4) (by positivity),
      exp_log_eq_cpow s ((n:ℝ)+1+3/4) (by positivity),
      exp_log_eq_cpow s ((n:ℝ)+1) (by positivity),
      show Complex.exp (-s * Complex.log (n:ℂ)) = (n:ℂ)^(-s) by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn))]; congr 1; ring,
      show (n:ℝ)+1+1/4 = (n:ℝ)+5/4 by ring,
      show (n:ℝ)+1+3/4 = (n:ℝ)+7/4 by ring]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [he]
  unfold C at hB
  convert hB using 1 <;> ring

/-- The exact factorization used in Manuscript 12, Eq. (400). -/
theorem lerch_increment_bound_radical (n : ℕ) (hn : 0 < n) (s : ℂ)
    (hs : -1 < s.re) :
    ‖lerchApprox (n+1) s - lerchApprox n s‖ ≤
      ((1/2:ℝ)*Real.sqrt (5/2))^2 * ‖s*(s+1)‖ / (n:ℝ)^(2+s.re) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := lerch_increment_bound n hn s hs
  have hsq : ((1/2:ℝ)*Real.sqrt (5/2))^2 = 5/8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2)]
    norm_num
  rw [hsq, div_eq_mul_inv, ← Real.rpow_neg hn'.le]
  rw [show -(2+s.re) = -s.re-2 by ring]
  exact h

#print axioms lerch_increment_bound_radical
#print axioms paired_increment_bound
#print axioms complex_power_derivative
#print axioms complex_power_second
#print axioms complex_power_second_bound
#print axioms exp_log_eq_cpow
#print axioms lerch_increment_bound

#print axioms lerchApprox_zero
#print axioms lerchApprox_entire
#print axioms lerchApprox_derivative
#print axioms euler_product_log
#print axioms lerchApprox_derivatives_limit
#print axioms lerch_from_locally_uniform
#print axioms betaD_entire
#print axioms scale_four
#print axioms exp_scale
#print axioms quarter_sine_even
#print axioms quarter_sine_one
#print axioms quarter_sine_three
#print axioms sine_beta_right
#print axioms sine_beta
#print axioms gamma_ratio_limit
#print axioms gamma_ratio_log_limit
#print axioms gammaR_two
#print axioms gammaR_derivative_two
#print axioms completed_product_identity
#print axioms differentiated_completed
end
end M12.QuarticStieltjesLerchReflection
