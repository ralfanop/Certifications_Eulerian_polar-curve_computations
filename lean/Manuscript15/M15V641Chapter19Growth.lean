import M15V641Chapter19Nonvanishing

/-! Chapter 19: analytic converse of the growth criteria. The Mellin integral
uses the actual Möbius dilation series, and zeta is regularized at its pole. -/
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology ArithmeticFunction
namespace M15V641.Chapter19.Growth
noncomputable section
open M15V641.Chapter19.Continuation
open M15V641.Chapter19.Riesz
set_option maxHeartbeats 500000

def growthStrip : Set ℂ := {z | 1/4 < z.re ∧ z.re < 1}
def actual (k : Kernel) := riesz (kernel k)
def growth (k : Kernel) : Prop :=
  ∀ ε : ℝ, 0 < ε → actual k =O[atTop] (fun x : ℝ => x ^ ((1:ℝ)/4+ε))

theorem growthStrip_open : IsOpen growthStrip :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)

theorem growthStrip_convex : Convex ℝ growthStrip := by
  intro x hx y hy a b ha hb hab
  change 1/4 < x.re ∧ x.re < 1 at hx
  change 1/4 < y.re ∧ y.re < 1 at hy
  change 1/4 < (a • x + b • y).re ∧ (a • x + b • y).re < 1
  simp only [add_re, smul_re,smul_eq_mul]
  rcases ha.eq_or_lt with ha'|ha'
  · have hb' : b=1 := by linarith
    simpa [← ha',hb'] using hy
  · constructor <;> nlinarith [mul_pos ha' (sub_pos.mpr hx.1),
      mul_nonneg hb (sub_nonneg.mpr hy.1.le),
      mul_pos ha' (sub_pos.mpr hx.2),
      mul_nonneg hb (sub_nonneg.mpr hy.2.le)]

theorem regular_analytic (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ zetaRegular z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hi : AnalyticAt ℂ (fun w : ℂ => 1/w) z := analyticAt_const.div analyticAt_id hz0
  have hh : AnalyticAt ℂ (fun w : ℂ => (w-1)*(completedRiemannZeta₀ w - 1/w)+1) z :=
    ((analyticAt_id.sub analyticAt_const).mul ((differentiable_completedZeta₀.analyticAt z).sub hi)).add analyticAt_const
  exact hh.mul (differentiable_Gammaℝ_inv.analyticAt z)

theorem growth_mellin_differentiable (k : Kernel) (hg : growth k)
    (hloc : LocallyIntegrableOn (actual k) (Ioi 0))
    (hzero : actual k =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x))
    (z : ℂ) (hz : z ∈ growthStrip) :
    DifferentiableAt ℂ (fun w : ℂ => mellin (actual k) (-w)) z := by
  let ε : ℝ := (z.re-1/4)/2
  have he : 0 < ε := by dsimp [ε]; exact half_pos (sub_pos.mpr hz.1)
  have ht := hg ε he
  have h : DifferentiableAt ℂ (mellin (actual k)) (-z) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (a := -(1/4+ε)) (b := -1) hloc
    · simpa using ht
    · simp [ε]; linarith [hz.1]
    · simpa using hzero
    · simp; linarith [hz.2]
  exact h.comp z differentiableAt_id.neg

theorem growth_mellin_analytic (k : Kernel) (hg : growth k)
    (hloc : LocallyIntegrableOn (actual k) (Ioi 0))
    (hzero : actual k =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x))
    (z : ℂ) (hz : z ∈ growthStrip) :
    AnalyticAt ℂ (fun w : ℂ => mellin (actual k) (-w)) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [growthStrip_open.mem_nhds hz] with w hw
  exact growth_mellin_differentiable k hg hloc hzero w hw

theorem product_identity (k : Kernel) (hg : growth k)
    (hloc : LocallyIntegrableOn (actual k) (Ioi 0))
    (hzero : actual k =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x))
    (z : ℂ) (hz : z ∈ growthStrip) :
    mellin (actual k) (-z) * zetaRegular (2*z) = (2*z-1)*numerator k z := by
  let F : ℂ → ℂ := fun w => mellin (actual k) (-w) * zetaRegular (2*w) - (2*w-1)*numerator k w
  have hA : AnalyticOnNhd ℂ F growthStrip := by
    intro w hw
    have hw0 : 0 < w.re := by linarith [hw.1]
    have hlin : AnalyticAt ℂ (fun w : ℂ => 2*w) w := by fun_prop
    have hzR : AnalyticAt ℂ (fun w : ℂ => zetaRegular (2*w)) w :=
      (regular_analytic (2*w) (by simp [mul_re]; linarith)).comp hlin
    exact ((growth_mellin_analytic k hg hloc hzero w hw).mul hzR).sub
      ((hlin.sub analyticAt_const).mul (numerator_analytic k w hw0 hw.2))
  have hpt : (3/4:ℂ) ∈ growthStrip := by norm_num [growthStrip,div_re]
  have heq : F =ᶠ[𝓝 (3/4:ℂ)] 0 := by
    filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_re)
      (show (3/4:ℂ) ∈ {w : ℂ | 1/2 < w.re} by norm_num [div_re]),
      IsOpen.mem_nhds (isOpen_lt continuous_re continuous_const)
      (show (3/4:ℂ) ∈ {w : ℂ | w.re < 1} by norm_num [div_re])] with w hw hw'
    have h0 : 2*w ≠ 0 := by intro h; have h' := congrArg Complex.re h; simp [mul_re] at h'; linarith
    have h1 : 2*w ≠ 1 := by intro h; have h' := congrArg Complex.re h; simp [mul_re] at h'; linarith
    have hn : riemannZeta (2*w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp [mul_re]; linarith)
    have hfactor := geometric_factor k w hw hw'
    change mellin (actual k) (-w) = transform k w at hfactor
    change _ - _ = _
    rw [hfactor,zetaRegular_factor _ h0 h1,transform,M15V641.Chapter19.Laurent.quotient]
    field_simp
    <;> ring
  have h := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero growthStrip_convex.isPreconnected hpt heq hz
  exact sub_eq_zero.mp h

theorem no_zero_right_of_growth (k : Kernel) (hg : growth k)
    (hloc : LocallyIntegrableOn (actual k) (Ioi 0))
    (hzero : actual k =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x))
    (ρ : ℂ) (hρ0 : 1/2 < ρ.re) (hρ1 : ρ.re < 1) : riemannZeta ρ ≠ 0 := by
  intro hz
  let z := ρ/2
  have hr : z.re = ρ.re/2 := by dsimp [z]; rw [div_re]; norm_num; ring
  have hs : z ∈ growthStrip := ⟨by rw [hr]; linarith,by rw [hr]; linarith⟩
  have hz2 : 2*z = ρ := by dsimp [z]; ring
  have h0 : ρ ≠ 0 := by intro h; rw [h,zero_re] at hρ0; norm_num at hρ0
  have h1 : ρ ≠ 1 := by intro h; simp [h] at hρ1
  have hp := product_identity k hg hloc hzero z hs
  rw [hz2,zetaRegular_factor ρ h0 h1,hz,mul_zero,mul_zero] at hp
  exact (mul_ne_zero (sub_ne_zero.2 h1) (numerator_nonzero k z (by linarith [hs.1]) hs.2)) hp.symm

/-- The functional equation reflects any off-line zero to a zero in the
right half of the critical strip. -/
theorem rh_of_no_right_zero
    (h : ∀ ρ : ℂ, 1/2 < ρ.re → ρ.re < 1 → riemannZeta ρ ≠ 0) :
    RiemannHypothesis := by
  intro ρ hz ht h1
  obtain ⟨hp,hlt⟩ := nontrivial_zero_strip ρ hz ht h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hless | hgreater
  · have hn : ∀ n : ℕ, ρ ≠ -n := by
      intro n he
      have hr := congrArg Complex.re he
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hf := riemannZeta_one_sub hn h1
    rw [hz,mul_zero] at hf
    exact h (1-ρ) (by simp; linarith) (by simp; linarith) hf
  · exact h ρ hgreater hlt hz

theorem growth_implies_rh (k : Kernel) (hg : growth k)
    (hloc : LocallyIntegrableOn (actual k) (Ioi 0))
    (hzero : actual k =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x)) :
    RiemannHypothesis :=
  rh_of_no_right_zero (no_zero_right_of_growth k hg hloc hzero)

open M15V641.Chapter19.Analysis

theorem kernel_norm_le_one (k : Kernel) (x : ℝ) (hx : 0 < x) : ‖kernel k x‖ ≤ 1 := by
  cases k
  · change ‖(1:ℂ)/(1+(x:ℂ))‖ ≤ 1
    rw [norm_div,norm_one,← ofReal_one,← ofReal_add, norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact (div_le_iff₀ (by linarith : 0 < 1+x)).2 (by linarith)
  · exact lens_norm_le x
  · change ‖radialVolume 0 x‖ ≤ 1
    by_cases h : x ∈ Ioc (0:ℝ) 1
    · unfold radialVolume volumeKernel
      rw [indicator_of_mem h]
      apply (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Icc]) (C := 1)
        (fun v hv => ?_)).trans
      · simp [Measure.real,Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h.2)]; linarith [hx]
      · simpa [weightedLens] using lens_norm_le v
    · simp [radialVolume,volumeKernel,indicator_of_not_mem h]

theorem kernel_measurable (k : Kernel) : Measurable (kernel k) := by
  cases k
  · change Measurable (fun x : ℝ => (1:ℂ)/(1+(x:ℂ)))
    exact measurable_const.div (measurable_const.add Complex.continuous_ofReal.measurable)
  · exact lens_measurable
  · change Measurable (radialVolume 0)
    let P : ℝ × ℝ → ℂ := ({p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1}).indicator (fun p => lens p.2)
    have hP : Measurable P := (lens_measurable.comp measurable_snd).indicator
      ((measurableSet_le measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
    have hm : Measurable (fun u : ℝ => ∫ v, P (u,v)) :=
      (hP.stronglyMeasurable.integral_prod_right').measurable
    have he : radialVolume 0 = (Ioc (0:ℝ) 1).indicator (fun u => ∫ v, P (u,v)) := by
      unfold radialVolume volumeKernel
      have hFn : (fun x : ℝ => ∫ v in Icc x 1, weightedLens 0 v) =
          (fun u : ℝ => ∫ v, P (u,v)) := by
        funext v
        have hP' : (fun t => P (v,t)) = (Icc v 1).indicator lens := by
          funext t
          by_cases ht : t ∈ Icc v 1
          · have hp : (v,t) ∈ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1} := ht
            change _ = _
            dsimp only [P]
            rw [indicator_of_mem hp,indicator_of_mem ht]
          · have hp : (v,t) ∉ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1} := ht
            dsimp only [P]
            rw [indicator_of_not_mem hp,indicator_of_not_mem ht]
        rw [hP',integral_indicator measurableSet_Icc]
        simp [weightedLens]
      rw [hFn]
    rw [he]
    exact hm.indicator measurableSet_Ioc

def term (k : Kernel) (x : ℝ) (n : ℕ) : ℂ :=
    if n = 0 then 0 else ((ArithmeticFunction.moebius n : ℤ):ℂ)/(n:ℂ)^2 * kernel k (x/(n:ℝ)^2)

theorem term_bound (k : Kernel) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ‖term k x n‖ ≤ ((n:ℝ)^2)⁻¹ := by
  by_cases hn : n=0
  · simp [term,hn]
  · have hnr : 0 < (n:ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [term,if_neg hn,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    have hm : ‖((ArithmeticFunction.moebius n : ℤ):ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,← Int.cast_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    calc _ ≤ ‖((ArithmeticFunction.moebius n : ℤ):ℂ)‖ / (n:ℝ)^2 :=
           mul_le_of_le_one_right (by positivity) (kernel_norm_le_one k _ (by positivity))
         _ ≤ _ := by rw [← one_div]; exact div_le_div_of_nonneg_right hm (by positivity)

theorem inverse_square_summable : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) :=
  Real.summable_nat_pow_inv.2 (by decide)

theorem term_summable (k : Kernel) (x : ℝ) (hx : 0 < x) : Summable (term k x) :=
  Summable.of_norm_bounded _ inverse_square_summable (term_bound k x hx)

theorem actual_measurable_pos (k : Kernel) : Measurable ((Ioi (0:ℝ)).indicator (actual k)) := by
  apply measurable_of_tendsto_metrizable
    (f := fun N x => (Ioi (0:ℝ)).indicator
      (fun t => (t:ℂ) * ∑ n ∈ Finset.range N, term k t n) x)
  · intro N
    apply Measurable.indicator _ measurableSet_Ioi
    apply Complex.continuous_ofReal.measurable.mul
    apply Finset.measurable_sum
    intro n hn
    by_cases h : n=0
    · simp [term,h]
    · simp only [term,h,if_false]
      exact measurable_const.mul ((kernel_measurable k).comp (measurable_id.div_const _))
  · apply tendsto_pi_nhds.2
    intro x
    by_cases hx : x ∈ Ioi (0:ℝ)
    · simp only [indicator_of_mem hx]
      change Tendsto (fun N => (x:ℂ)*∑ n ∈ Finset.range N, term k x n) atTop
        (𝓝 ((x:ℂ)*∑' n,term k x n))
      exact tendsto_const_nhds.mul (term_summable k x hx).hasSum.tendsto_sum_nat
    · simp [indicator_of_not_mem hx]

theorem actual_bound (k : Kernel) (x : ℝ) (hx : 0 < x) :
    ‖actual k x‖ ≤ x * ∑' n : ℕ, ((n:ℝ)^2)⁻¹ := by
  have hs := term_summable k x hx
  have hs' := summable_norm_iff.2 hs
  change ‖(x:ℂ) * ∑' n, term k x n‖ ≤ _
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hx]
  apply mul_le_mul_of_nonneg_left _ hx.le
  exact (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum (term_bound k x hx) hs' inverse_square_summable)

theorem actual_near_zero (k : Kernel) :
    actual k =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x) := by
  apply IsBigO.of_bound (∑' n : ℕ, ((n:ℝ)^2)⁻¹)
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ∈ Ioi (0:ℝ) at hx
  rw [Real.norm_eq_abs,abs_of_pos hx,mul_comm]
  exact actual_bound k x hx

theorem actual_locally_integrable (k : Kernel) :
    LocallyIntegrableOn (actual k) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro s hs hcomp
  obtain ⟨M,hM⟩ := hcomp.bddAbove
  have hconst : 0 ≤ ∑' n : ℕ, ((n:ℝ)^2)⁻¹ :=
    tsum_nonneg (fun _ => by positivity)
  apply IntegrableOn.congr_fun (g := actual k) (f := (Ioi (0:ℝ)).indicator (actual k)) _ (fun x hx => indicator_of_mem (hs hx) _) hcomp.measurableSet
  apply Measure.integrableOn_of_bounded hcomp.measure_lt_top.ne (actual_measurable_pos k).aestronglyMeasurable
    (M := M * ∑' n : ℕ, ((n:ℝ)^2)⁻¹)
  filter_upwards [ae_restrict_mem hcomp.measurableSet] with x hx
  rw [indicator_of_mem (hs hx)]
  exact (actual_bound k x (hs hx)).trans (mul_le_mul_of_nonneg_right (hM hx) hconst)

/-- The manuscript's growth bound for any of the three actual transforms
implies RH, with all small-X bounds and local integrability discharged. -/
theorem actual_growth_implies_rh (k : Kernel) (hg : growth k) : RiemannHypothesis :=
  growth_implies_rh k hg (actual_locally_integrable k) (actual_near_zero k)


end
end M15V641.Chapter19.Growth

#print axioms M15V641.Chapter19.Growth.growthStrip
#print axioms M15V641.Chapter19.Growth.actual
#print axioms M15V641.Chapter19.Growth.growth
#print axioms M15V641.Chapter19.Growth.growthStrip_open
#print axioms M15V641.Chapter19.Growth.growthStrip_convex
#print axioms M15V641.Chapter19.Growth.regular_analytic
#print axioms M15V641.Chapter19.Growth.growth_mellin_differentiable
#print axioms M15V641.Chapter19.Growth.growth_mellin_analytic
#print axioms M15V641.Chapter19.Growth.product_identity
#print axioms M15V641.Chapter19.Growth.no_zero_right_of_growth
#print axioms M15V641.Chapter19.Growth.rh_of_no_right_zero
#print axioms M15V641.Chapter19.Growth.growth_implies_rh
#print axioms M15V641.Chapter19.Growth.kernel_norm_le_one
#print axioms M15V641.Chapter19.Growth.kernel_measurable
#print axioms M15V641.Chapter19.Growth.term
#print axioms M15V641.Chapter19.Growth.term_bound
#print axioms M15V641.Chapter19.Growth.inverse_square_summable
#print axioms M15V641.Chapter19.Growth.term_summable
#print axioms M15V641.Chapter19.Growth.actual_measurable_pos
#print axioms M15V641.Chapter19.Growth.actual_bound
#print axioms M15V641.Chapter19.Growth.actual_near_zero
#print axioms M15V641.Chapter19.Growth.actual_locally_integrable
#print axioms M15V641.Chapter19.Growth.actual_growth_implies_rh
