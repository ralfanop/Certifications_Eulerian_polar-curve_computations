import M15_V590M_ClosedOperator

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal Interval ContDiff
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.ClosedForm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

theorem rightJost_decay_bounds (w : UpperWave) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x,
      ‖rightJost w d.generator.scatteringProfile 1 c x‖ ≤ A*Real.exp (-w.q.im*x) ∧
      ‖deriv (rightJost w d.generator.scatteringProfile 1 c) x‖ ≤ A*Real.exp (-w.q.im*x) := by
  let p := d.generator.scatteringProfile
  let S := ∑' m : ℕ, (scaledBound w 1 c*p.measure.real univ)^m/(m.factorial:ℝ)
  let N := ∫ y, ‖source w p 1 c y‖
  have hS : 0 ≤ S := (norm_nonneg _).trans (solution_bound w p 1 c 0)
  have hN : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  let A := S+‖w.q‖*S+N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro x
  have hsol := solution_bound w p 1 c x
  have hder : ‖deriv (solution w p 1 c) x‖ ≤ N := by
    rw [(solution_deriv w p 1 c x).deriv,norm_neg]
    exact (complexModulated_norm_le w _ (source_integrable w p 1 c) x).trans
      (setIntegral_le_integral (source_integrable w p 1 c).norm (ae_of_all _ fun _ => norm_nonneg _))
  constructor
  · rw [rightJost,norm_mul,phase_norm_formula,mul_comm]
    exact mul_le_mul_of_nonneg_right (hsol.trans (by dsimp [A]; linarith [mul_nonneg (norm_nonneg w.q) hS])) (Real.exp_pos _).le
  · rw [(rightJost_deriv w p 1 c x).deriv,norm_mul,phase_norm_formula,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
    have hh := mul_le_mul_of_nonneg_left hsol (norm_nonneg w.q)
    dsimp [A]
    linarith

theorem right_left_decay {p ε : ℝ}
    (e : CentralData k n c a b B (Metric.ball (p:ℂ) ε)) (hy0 : 0 ≤ e.y) (hyT : e.y < bridgeUpper k n)
    {q : ℂ} (hq : q ∈ Metric.ball (p:ℂ) ε) (hqi : q ∈ upperHalf) (hqr : 0 ≤ q.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x,
      (‖e.rightProper q x‖ ≤ A*Real.exp (-q.im*x) ∧
       ‖e.rightMom q x‖ ≤ A*Real.exp (-q.im*x)) ∧
      (‖e.leftProper q x‖ ≤ A*Real.exp (q.im*x) ∧
       ‖e.leftMom q x‖ ≤ A*Real.exp (q.im*x)) := by
  let w := openWave q hqi
  have hT := (bridge_bounds e.band.hk e.band.hn).1.trans (bridge_bounds e.band.hk e.band.hn).2
  have hphase (v : ℝ) (hv : v ∈ Icc 0 (bridgeUpper k n)) : 0 < (q*phase k n v).im := by
    have hh := bridge_phase_bounds e.band.hk e.band.hn hv
    exact phase_positive_quadrant hqi hqr hh.1 hh.2
  have he := e.rightProper_matches (w:=w) hq hy0 hT hyT hphase
  change e.rightProper q = rightJost w e.generator.scatteringProfile 1 c at he
  have hm (x : ℝ) : e.rightMom q x = deriv (rightJost w e.generator.scatteringProfile 1 c) x := by
    rw [← he,(e.rightProper_deriv hq x).deriv]
  obtain ⟨A,hA,hb⟩ := e.rightJost_decay_bounds w
  refine ⟨A,hA,fun x => ⟨?_,?_⟩⟩
  · rw [he,hm]
    exact hb x
  · rw [e.leftProper_reflect,e.leftMom_reflect,norm_neg,he,hm]
    simpa [mul_neg,neg_mul] using hb (-x)

-- Tail bounds in the physical coordinate are sufficient for genuine L² membership.
theorem continuous_memLp_of_exp_tails {f : ℝ → ℂ} (hf : Continuous f) {T A s : ℝ}
    (_hT : 0 ≤ T) (hs : 0 < s) (hA : 0 ≤ A)
    (hb : ∀ x, T ≤ |x| → ‖f x‖ ≤ A*weight (-s) x) : MemLp f 2 volume := by
  have hcomp : IsCompact (Icc (-T) T) := isCompact_Icc
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  let C := max 0 M * Real.exp (s*T)+A
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (x : ℝ) : ‖f x‖ ≤ C*weight (-s) x := by
    by_cases hx : T ≤ |x|
    · exact (hb x hx).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [mul_nonneg (le_max_left 0 M) (Real.exp_pos (s*T)).le]) (weight_pos _ _).le)
    · have hxT : |x| ≤ T := le_of_lt (lt_of_not_ge hx)
      have hmem := abs_le.mp hxT
      have hm := hM x ⟨hmem.1,hmem.2⟩
      calc
        _ ≤ max 0 M := hm.trans (le_max_right _ _)
        _ ≤ max 0 M * (Real.exp (s*T)*weight (-s) x) := by
          apply le_mul_of_one_le_right (le_max_left _ _)
          rw [weight,← Real.exp_add,← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hxT)])
        _ ≤ C*weight (-s) x := by
          dsimp [C]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (weight_pos _ _).le
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  have hi := (integrable_weight_neg (show 2*(-s)<0 by linarith)).const_mul (C^2)
  apply hi.mono' (hf.norm.pow 2).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← weight_sq,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2


theorem lowerInt_tail {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {T x : ℝ} (hfs : Function.support f ⊆ Ioo (-T) T) (hx : T ≤ x) :
    d.lowerInt q (-T) f x = d.lowerInt q (-T) f T ∧ d.upperInt q T f x = 0 := by
  have hz (t : ℝ) (ht : t ∈ uIcc T x) : f t=0 := by
    rw [uIcc_of_le hx] at ht
    by_contra h
    exact (not_lt_of_ge ht.1) (hfs h).2
  have hZ (g : ℝ → ℂ) : (∫ t in T..x, g t*f t)=0 := by
    calc
      _ = ∫ t in T..x, (0:ℂ) := integral_congr (fun t ht => by rw [hz t ht,mul_zero])
      _ = _ := by simp
  have hc := (d.leftProper_solves hq).1.continuous.mul hf
  refine ⟨?_,?_⟩
  · unfold lowerInt
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-T) T) (hc.intervalIntegrable T x),hZ,add_zero]
  · rw [upperInt,integral_symm,hZ,neg_zero]

theorem upperInt_tail {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {T x : ℝ} (hfs : Function.support f ⊆ Ioo (-T) T) (hx : x ≤ -T) :
    d.upperInt q T f x = d.upperInt q T f (-T) ∧ d.lowerInt q (-T) f x = 0 := by
  have hz (t : ℝ) (ht : t ∈ uIcc x (-T)) : f t=0 := by
    rw [uIcc_of_le hx] at ht
    by_contra h
    exact (not_lt_of_ge ht.2) (hfs h).1
  have hZ (g : ℝ → ℂ) : (∫ t in x..(-T), g t*f t)=0 := by
    calc
      _ = ∫ t in x..(-T), (0:ℂ) := integral_congr (fun t ht => by rw [hz t ht,mul_zero])
      _ = _ := by simp
  have hc := (d.rightProper_solves hq).1.continuous.mul hf
  refine ⟨?_,?_⟩
  · unfold upperInt
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable x (-T)) (hc.intervalIntegrable (-T) T),hZ,zero_add]
  · rw [lowerInt,integral_symm,hZ,neg_zero]

theorem response_tail_right {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {T x : ℝ} (hfs : Function.support f ⊆ Ioo (-T) T) (hx : T ≤ x) :
    d.response q (-T) T f x = -(d.rightProper q x*d.lowerInt q (-T) f T)/d.W q ∧
    d.responseMom q (-T) T f x = -(d.rightMom q x*d.lowerInt q (-T) f T)/d.W q := by
  obtain ⟨h1,h2⟩ := d.lowerInt_tail hq hf hfs hx
  simp [response,responseMom,h1,h2]

theorem response_tail_left {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {T x : ℝ} (hfs : Function.support f ⊆ Ioo (-T) T) (hx : x ≤ -T) :
    d.response q (-T) T f x = -(d.leftProper q x*d.upperInt q T f (-T))/d.W q ∧
    d.responseMom q (-T) T f x = -(d.leftMom q x*d.upperInt q T f (-T))/d.W q := by
  obtain ⟨h1,h2⟩ := d.upperInt_tail hq hf hfs hx
  simp [response,responseMom,h1,h2]

theorem response_full_integral {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {T : ℝ} (hT : 0 ≤ T) (hfs : Function.support f ⊆ Ioo (-T) T) (x : ℝ) :
    d.response q (-T) T f x = ∫ t, d.green x t q*f t := by
  have hsupport : Function.support (fun t => d.green x t q*f t) ⊆ Ioc (-T) T := by
    intro t ht
    have he : f t ≠ 0 := fun h => ht (by simp [h])
    exact ⟨(hfs he).1,(hfs he).2.le⟩
  rw [← integral_eq_integral_of_support_subset hsupport]
  by_cases hx : x < -T
  · rw [(d.response_tail_left hq hf hfs hx.le).1]
    rw [show -(d.leftProper q x*d.upperInt q T f (-T))/d.W q = (-d.leftProper q x/d.W q)*d.upperInt q T f (-T) by ring,upperInt,← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
    dsimp only
    rw [d.green_left (hx.le.trans ht.1)]
    ring
  · by_cases hy : T < x
    · rw [(d.response_tail_right hq hf hfs hy.le).1]
      rw [show -(d.rightProper q x*d.lowerInt q (-T) f T)/d.W q = (-d.rightProper q x/d.W q)*d.lowerInt q (-T) f T by ring,lowerInt,← intervalIntegral.integral_const_mul]
      apply integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
      dsimp only
      rw [d.green_right (ht.2.trans hy.le)]
      ring
    · exact d.response_kernel_integral hq hf (le_of_not_gt hx) (le_of_not_gt hy)

theorem response_memLp {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {T s A : ℝ} (hT : 0 ≤ T) (hs : 0 < s) (hA : 0 ≤ A)
    (hfs : Function.support f ⊆ Ioo (-T) T)
    (hb : ∀ x, (‖d.rightProper q x‖ ≤ A*Real.exp (-s*x) ∧ ‖d.rightMom q x‖ ≤ A*Real.exp (-s*x)) ∧
      (‖d.leftProper q x‖ ≤ A*Real.exp (s*x) ∧ ‖d.leftMom q x‖ ≤ A*Real.exp (s*x))) (hn : d.W q ≠ 0) :
      MemLp (d.response q (-T) T f) 2 volume ∧ MemLp (d.responseMom q (-T) T f) 2 volume := by
  let C := (‖d.lowerInt q (-T) f T‖+‖d.upperInt q T f (-T)‖)*A/‖d.W q‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr (x : ℝ) (hx : T ≤ x) (v : ℂ) (hv : ‖v‖ ≤ A*Real.exp (-s*x)) :
      ‖-(v*d.lowerInt q (-T) f T)/d.W q‖ ≤ C*weight (-s) x := by
    rw [norm_div,norm_neg,norm_mul,weight,abs_of_nonneg (hT.trans hx)]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) (norm_nonneg _)).trans
    dsimp [C]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (d.upperInt q T f (-T))) hA) (Real.exp_pos (-s*x)).le]
  have hl (x : ℝ) (hx : x ≤ -T) (v : ℂ) (hv : ‖v‖ ≤ A*Real.exp (s*x)) :
      ‖-(v*d.upperInt q T f (-T))/d.W q‖ ≤ C*weight (-s) x := by
    rw [norm_div,norm_neg,norm_mul,weight,abs_of_nonpos (by linarith : x ≤ 0),mul_neg,neg_mul,neg_neg]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) (norm_nonneg _)).trans
    dsimp [C]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (d.lowerInt q (-T) f T)) hA) (Real.exp_pos (s*x)).le]
  have htail (x : ℝ) (hx : T ≤ |x|) :
      ‖d.response q (-T) T f x‖ ≤ C*weight (-s) x ∧ ‖d.responseMom q (-T) T f x‖ ≤ C*weight (-s) x := by
    rcases le_total 0 x with hx0|hx0
    · rw [abs_of_nonneg hx0] at hx
      obtain ⟨h1,h2⟩ := d.response_tail_right hq hf hfs hx
      rw [h1,h2]
      exact ⟨hr x hx _ (hb x).1.1,hr x hx _ (hb x).1.2⟩
    · rw [abs_of_nonpos hx0] at hx
      have hx' : x ≤ -T := by linarith
      obtain ⟨h1,h2⟩ := d.response_tail_left hq hf hfs hx'
      rw [h1,h2]
      exact ⟨hl x hx' _ (hb x).2.1,hl x hx' _ (hb x).2.2⟩
  exact ⟨continuous_memLp_of_exp_tails (continuous_iff_continuousAt.mpr fun x => (d.response_deriv hq hf (-T) T x).continuousAt) hT hs hC (fun x hx => (htail x hx).1),
    continuous_memLp_of_exp_tails (continuous_iff_continuousAt.mpr fun x => (d.responseMom_deriv hq hn hf (-T) T x).continuousAt) hT hs hC (fun x hx => (htail x hx).2)⟩

end M15.Normalized.ComplexGeometry.CentralData
