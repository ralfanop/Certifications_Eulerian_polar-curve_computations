import M15_V574H_ContourSeries

/-! Locally normal convergence of the complete contour determinant on
Im(q a)>0. An exact agreement at zero distortion is distinguished from
the additional contour-independence theorem required at nonzero distortion. -/
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Topology Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave.Contour

theorem local_tilted_ball (a q : ℂ) (hq : q ∈ tilted a) :
    ∃ r δ Q d : ℝ, 0 < r ∧ 0 < δ ∧ 0 < d ∧
      ∀ w ∈ Metric.ball q r, δ ≤ (w*a).im ∧ ‖w‖ ≤ Q ∧ d ≤ ‖w‖ := by
  let δ := (q*a).im/2
  let d := ‖q‖/2
  let Q := ‖q‖+1
  have hδ : 0 < δ := by exact div_pos hq (by norm_num)
  have hd : 0 < d := div_pos (norm_pos_iff.mpr (tilted_ne a hq)) (by norm_num)
  let O := {w : ℂ | δ < (w*a).im} ∩ {w : ℂ | ‖w‖ < Q} ∩ {w : ℂ | d < ‖w‖}
  have ho : IsOpen O := (isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_id.mul (continuous_const (y:=a))))).inter
      (isOpen_lt continuous_norm continuous_const) |>.inter (isOpen_lt continuous_const continuous_norm)
  have hmem : q ∈ O := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change δ < (q*a).im; dsimp [δ] at *; linarith
    · change ‖q‖ < Q; dsimp [Q]; linarith
    · change d < ‖q‖; dsimp [d] at *; linarith
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho q hmem
  exact ⟨r,δ,Q,d,hr,hδ,hd,fun w hw => ⟨(hsub hw).1.1.le,(hsub hw).1.2.le,(hsub hw).2.le⟩⟩

theorem orderedIntegral_holomorphic (a : ℂ) (E : ℝ → ℂ) (hEcont : Continuous E) (M : ℝ)
    (hE : ∀ x, ‖E x‖ ≤ M) (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    DifferentiableOn ℂ (orderedIntegral (affine a E) n ν U) (tilted a) := by
  intro q hq
  obtain ⟨r,δ,Q,d,hr,hδ,hd,hball⟩ := local_tilted_ball a q hq
  let F := affine a E
  let A := 1+Real.exp (4*Q*M)
  let B := Real.exp (4*Q*M)*(‖a‖/δ+4*M)
  have hM : 0 ≤ M := (norm_nonneg (E 0)).trans (hE 0)
  have hA : 1 ≤ A := by dsimp [A]; linarith [Real.exp_pos (4*Q*M)]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : Continuous F := (continuous_const.mul Complex.continuous_ofReal).add hEcont
  have hg (w : ℂ) (hw : w ∈ Metric.ball q r) :
      ∀ x y : ℝ, ‖gap F w x y‖ ≤ A :=
    affine_gap_bound a E M Q hE w (hball w hw).2.1 (hδ.le.trans (hball w hw).1)
  have hD (w : ℂ) (hw : w ∈ Metric.ball q r) :
      ∀ x y : ℝ, ‖gapD F w x y‖ ≤ B :=
    affine_gapD_bound a E M Q δ hδ hE w (hball w hw).2.1 (hball w hw).1
  let μ := (productMeasure (n+1) ν).restrict (orderedDomain n)
  have hF_int : Integrable (integrand F n U q) μ :=
    (integrable_const (A^n*C^(n+1))).mono' (integrand_cont F hF n U hU q).aestronglyMeasurable
      (ae_of_all _ (integrand_bound F q A (hg q (Metric.mem_ball_self hr)) n U C hC))
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀:=q)
      (F:=integrand F n U) (F':=integrandDeriv F n U)
      (bound:=fun _ => ((n:ℝ)*A^n*B)*C^(n+1)) hr
      (Filter.Eventually.of_forall fun w => (integrand_cont F hF n U hU w).aestronglyMeasurable)
      hF_int (integrandDeriv_cont F hF n U hU q).aestronglyMeasurable
      (ae_of_all _ fun x w hw => integrandDeriv_bound F w A B hA hB (hg w hw) (hD w hw) n U C hC x)
      (integrable_const _) (ae_of_all _ fun x w _ => integrand_deriv F n U w x)
  exact hh.2.differentiableAt.differentiableWithinAt

theorem term_holomorphic (a : ℂ) (E : ℝ → ℂ) (hEcont : Continuous E) (M : ℝ)
    (hE : ∀ x, ‖E x‖ ≤ M) (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    DifferentiableOn ℂ (term (affine a E) n ν U) (tilted a) := by
  intro q hq
  have hh : DifferentiableAt ℂ (fun w : ℂ => (Complex.I/(2*w))^(n+1)) q :=
    ((differentiableAt_const _).div ((differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) q).const_mul 2)
      (mul_ne_zero (by norm_num) (tilted_ne a hq))).pow _
  exact hh.differentiableWithinAt.mul (orderedIntegral_holomorphic a E hEcont M hE n ν U hU C hC q hq)

theorem determinant_holomorphic (a : ℂ) (E : ℝ → ℂ) (hEcont : Continuous E) (M : ℝ)
    (hE : ∀ x, ‖E x‖ ≤ M) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    DifferentiableOn ℂ (determinant (affine a E) ν U) (tilted a) := by
  intro q hq
  obtain ⟨r,δ,Q,d,hr,hδ,hd,hball⟩ := local_tilted_ball a q hq
  let A := 1+Real.exp (4*Q*M)
  let B := A*(C/d)*ν.real univ
  let major : ℕ → ℝ := fun n => B^(n+1)/((n+1).factorial:ℝ)
  have hA : 1 ≤ A := by dsimp [A]; linarith [Real.exp_pos (4*Q*M)]
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  have hF : Continuous (affine a E) := (continuous_const.mul Complex.continuous_ofReal).add hEcont
  have hmajor : Summable major := (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial B)
  have hsub (w : ℂ) (hw : w ∈ Metric.ball q r) : w ∈ tilted a := hδ.trans_le (hball w hw).1
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball q r) : ‖term (affine a E) n ν U w‖ ≤ major n := by
    have hb := hball w hw
    have hh := term_bound _ hF w A hA (affine_gap_bound a E M Q hE w hb.2.1 (hδ.le.trans hb.1))
       n ν U hU C hC
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hC0 hd hb.2.2) (by positivity)) (by positivity)
  have hdif := Complex.differentiableOn_tsum_of_summable_norm hmajor
      (fun n => (term_holomorphic a E hEcont M hE n ν U hU C hC).mono hsub) Metric.isOpen_ball hbound
  exact ((differentiableAt_const (1:ℂ)).add
    (hdif.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))).differentiableWithinAt

theorem exterior_determinant_holomorphic (a : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℂ) (hU : Continuous U)
    (C : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) :
    DifferentiableOn ℂ (determinant (exterior a R) ν U) (tilted a) :=
  determinant_holomorphic a (fun x => (1-a)*(clamp R x:ℂ)) (by unfold clamp; fun_prop)
    (‖1-a‖*R) (exterior_error_bound a hR) ν U hU C hC

theorem zero_distortion_displacement (x y : ℝ) :
    displacement Complex.ofReal x y = (|x-y|:ℝ) := by
  unfold displacement
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    push_cast; ring
  · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    push_cast; ring

theorem zero_distortion_gap (q : ℂ) (x y : ℝ) :
    gap Complex.ofReal q x y = rawGap q |x-y| := by
  simp [gap,rawGap,zero_distortion_displacement]

theorem zero_distortion_integral (n : ℕ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) :
    orderedIntegral Complex.ofReal n ν U q = rawOrdered n ν U q := by
  unfold orderedIntegral rawOrdered
  apply setIntegral_congr_fun (orderedDomain_measurable n)
  intro x hx
  unfold integrand rawIntegrand contourProduct gapProduct gapDistance
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [zero_distortion_gap,abs_of_nonneg (sub_nonneg.mpr (hx (Fin.castSucc_le_succ j))),
    max_eq_left (sub_nonneg.mpr (hx (Fin.castSucc_le_succ j)))]

theorem zero_distortion_term (n : ℕ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) :
    term Complex.ofReal n ν U q = frequencyTerm n ν U q := by
  simp [term,frequencyTerm,zero_distortion_integral]

theorem zero_distortion_det (R : ℝ) (ν : Measure ℝ) (U : ℝ → ℂ) (q : ℂ) :
    determinant (exterior 1 R) ν U q = frequencyDet ν U q := by
  simp [determinant,frequencyDet,exterior_one,zero_distortion_term]

end M15.Jost522.Fredholm.ComplexWave.Contour
