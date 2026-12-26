import M15_V574H_ContourHolomorphic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Isolated zeros and genuine finite-order poles of the reciprocal
contour determinant. These are not yet identified with the physical
resonances of the undeformed operator. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave.Contour

theorem clamp_increment {R x y : ℝ} (hxy : x ≤ y) :
    clamp R y - clamp R x ≤ y-x := by
  let d := y-x
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  have hmin : min R y ≤ min R x + d := by
    have hh := min_le_min (show R ≤ R+d by linarith) (show y ≤ x+d by dsimp [d]; linarith)
    simpa [min_add_add_right] using hh
  have h := max_le_max (show -R ≤ -R+d by linarith) hmin
  unfold clamp
  rw [max_add_add_right] at h
  dsimp [d] at h
  linarith

theorem exterior_im_monotone (a : ℂ) (ha : 0 ≤ a.im) (R : ℝ) :
    Monotone (fun x => (exterior a R x).im) := by
  intro x y hxy
  unfold exterior
  simp [Complex.add_im,Complex.mul_im,Complex.sub_im]
  have h := mul_nonneg ha (sub_nonneg.mpr (clamp_increment (R:=R) hxy))
  linarith

theorem exterior_real_gap (a : ℂ) (ha : 0 ≤ a.im) (R t : ℝ) (ht : 0 ≤ t) (x y : ℝ) :
    ‖gap (exterior a R) (t:ℂ) x y‖ ≤ 2 := by
  have h : 0 ≤ (displacement (exterior a R) x y).im := by
    unfold displacement
    rw [Complex.sub_im]
    exact sub_nonneg.mpr (exterior_im_monotone a ha R (min_le_max))
  have hn : ‖Complex.exp (2*Complex.I*(t:ℂ)*displacement (exterior a R) x y)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp [Complex.mul_re,Complex.mul_im]
    nlinarith
  unfold gap
  have hh := norm_sub_le (1:ℂ) (Complex.exp (2*Complex.I*(t:ℂ)*displacement (exterior a R) x y))
  rw [norm_one] at hh
  linarith

theorem exterior_det_nonzero_somewhere (a : ℂ) (ha : 0 < a.im) (R : ℝ) (_hR : 0 ≤ R)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) (hU : Continuous U)
    (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    ∃ q ∈ tilted a, determinant (exterior a R) ν U q ≠ 0 := by
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  let m := ν.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  let t := 8*C*m+1
  have ht : 0 < t := by dsimp [t]; positivity
  have hq : (t:ℂ) ∈ tilted a := by
    change 0 < ((t:ℂ)*a).im
    simp [Complex.mul_im]; exact mul_pos ht ha
  let B := 2*(C/t)*m
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB' : B ≤ 1/4 := by
    dsimp [B]
    rw [show 2*(C/t)*m = 2*C*m/t by ring]
    apply (div_le_iff₀ ht).mpr
    dsimp [t]
    ring_nf
    linarith
  have hterm (n : ℕ) : ‖term (exterior a R) n ν U (t:ℂ)‖ ≤ (1/4:ℝ)^(n+1) := by
    have hh := term_bound _ (exterior_cont a R) (t:ℂ) 2 (by norm_num)
      (exterior_real_gap a ha.le R t ht.le) n ν U hU C hC
    rw [Complex.norm_real,Real.norm_of_nonneg ht.le] at hh
    change _ ≤ B^(n+1)/((n+1).factorial:ℝ) at hh
    have hfac : (1:ℝ) ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
    exact hh.trans ((div_le_self (by positivity) hfac).trans (pow_le_pow_left₀ hB hB' _))
  have hsum : Summable (fun n : ℕ => (1/4:ℝ)^(n+1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hs : Summable (fun n => ‖term (exterior a R) n ν U (t:ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  have hnorm : ‖∑' n, term (exterior a R) n ν U (t:ℂ)‖ ≤ 1/3 := by
    apply (norm_tsum_le_tsum_norm hs).trans
    apply (hs.tsum_le_tsum hterm hsum).trans
    simp only [pow_succ,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num : (1/4:ℝ)<1)]
    norm_num
  refine ⟨t,hq,?_⟩
  intro h
  have he : (∑' n, term (exterior a R) n ν U (t:ℂ)) = -1 := by
    unfold determinant at h
    linear_combination h
  rw [he,norm_neg,norm_one] at hnorm
  linarith

theorem tilted_preconnected (a : ℂ) : IsPreconnected (tilted a) := by
  apply Convex.isPreconnected
  intro x hx y hy r s hr hs hrs
  change 0 < ((r • x+s • y)*a).im
  change 0 < (x*a).im at hx
  change 0 < (y*a).im at hy
  rw [add_mul,Complex.add_im,Complex.real_smul,Complex.real_smul]
  simp [Complex.mul_im,Complex.mul_re]
  have hr' : 0 ≤ r*(x*a).im := mul_nonneg hr hx.le
  have hs' : 0 ≤ s*(y*a).im := mul_nonneg hs hy.le
  have hpos : 0 < r*(x*a).im+s*(y*a).im := by
    rcases eq_or_lt_of_le hr with he|he
    · have hs1 : s = 1 := by linarith
      rw [← he,hs1,zero_mul,one_mul,zero_add]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos he hx) hs'
  simp [Complex.mul_im] at hpos
  nlinarith

theorem exterior_det_analytic (a : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) (hU : Continuous U)
    (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    AnalyticOnNhd ℂ (determinant (exterior a R) ν U) (tilted a) := by
  intro q hq
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(tilted_open a).mem_nhds hq] with w hw
  exact (exterior_determinant_holomorphic a R hR ν U hU C hC w hw).differentiableAt ((tilted_open a).mem_nhds hw)

theorem exterior_det_not_locally_zero (a : ℂ) (ha : 0 < a.im) (R : ℝ) (hR : 0 ≤ R)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) (hU : Continuous U)
    (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) {q : ℂ} (hq : q ∈ tilted a) :
    ¬ ∀ᶠ w in 𝓝 q, determinant (exterior a R) ν U w = 0 := by
  intro he
  have H := (exterior_det_analytic a R hR ν U hU C hC).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (tilted_preconnected a) hq he
  obtain ⟨w,hw,hn⟩ := exterior_det_nonzero_somewhere a ha R hR ν U hU C hC
  exact hn (H hw)

theorem exterior_det_isolated (a : ℂ) (ha : 0 < a.im) (R : ℝ) (hR : 0 ≤ R)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) (hU : Continuous U)
    (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) {q : ℂ} (hq : q ∈ tilted a) :
    ∀ᶠ w in 𝓝[≠] q, determinant (exterior a R) ν U w ≠ 0 :=
  ((exterior_det_analytic a R hR ν U hU C hC) q hq).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (exterior_det_not_locally_zero a ha R hR ν U hU C hC hq)

theorem exterior_reciprocal_pole (a : ℂ) (ha : 0 < a.im) (R : ℝ) (hR : 0 ≤ R)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) (hU : Continuous U)
    (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) {q : ℂ} (hq : q ∈ tilted a)
    (hz : determinant (exterior a R) ν U q = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ G : ℂ → ℂ, AnalyticAt ℂ G q ∧ G q ≠ 0 ∧
        ∀ᶠ w in 𝓝[≠] q, (determinant (exterior a R) ν U w)⁻¹ = (w-q)⁻¹^n * G w := by
  obtain ⟨n,g,hg,hg0,he⟩ :=
    (((exterior_det_analytic a R hR ν U hU C hC) q hq).exists_eventuallyEq_pow_smul_nonzero_iff).mpr
      (exterior_det_not_locally_zero a ha R hR ν U hU C hC hq)
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h
    have hval : determinant (exterior a R) ν U q = g q := by
      simpa [hn0] using (Filter.EventuallyEq.eq_of_nhds he)
    exact hg0 (hval ▸ hz)
  refine ⟨n,hn,fun w => (g w)⁻¹,hg.inv hg0,inv_ne_zero hg0,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with w hw
  rw [hw,smul_eq_mul,mul_inv,← inv_pow]

end M15.Jost522.Fredholm.ComplexWave.Contour
