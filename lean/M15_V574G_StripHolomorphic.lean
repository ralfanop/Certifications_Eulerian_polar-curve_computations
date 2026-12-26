import M15_V574G_StripSeries

/-! Holomorphic continuation of the same outgoing Fredholm minor series
through nonzero real frequencies, for exponentially localized measures. -/
noncomputable section
set_option maxHeartbeats 2500000
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)

def expStrip (b : ℝ) : Set ℂ := {q | -b < q.im}
def puncturedStrip (b : ℝ) : Set ℂ := expStrip b ∩ {q | q ≠ 0}

theorem expStrip_open (b : ℝ) : IsOpen (expStrip b) :=
  isOpen_lt continuous_const Complex.continuous_im

theorem puncturedStrip_open (b : ℝ) : IsOpen (puncturedStrip b) :=
  (expStrip_open b).inter isOpen_compl_singleton

theorem rawOrdered_strip_holomorphic (b : ℝ) (hb : 0 ≤ b)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (rawOrdered n ν U) (expStrip b) := by
  intro q hq
  let μ := (productMeasure (n+1) ν).restrict (orderedDomain n)
  let δ := (q.im+b)/2
  let a := b-δ
  have hδ : 0 < δ := by change -b < q.im at hq; dsimp [δ]; linarith
  have ha : a < b := by dsimp [a]; linarith
  have hq' : -b ≤ q.im := le_of_lt hq
  have hw (w : ℂ) (hw : w ∈ Metric.ball q δ) : -a ≤ w.im := by
    rw [Metric.mem_ball,dist_eq_norm] at hw
    have h := Complex.abs_im_le_norm (w-q)
    rw [Complex.sub_im] at h
    dsimp [a,δ] at *
    linarith [neg_abs_le (w.im-q.im)]
  have hF_int : Integrable (rawIntegrand n U q) μ :=
    (((tupleWeight_integrable b ν hν (n+1)).const_mul (2^n*C^(n+1))).integrableOn).mono'
      (rawIntegrand_cont n U hU q).aestronglyMeasurable
      (ae_of_all _ (rawIntegrand_strip_bound b hb q hq' n U C hC))
  have hB : Integrable (fun x => (((n:ℝ)*2^n*(1/(b-a)))*C^(n+1))*tupleWeight b (n+1) x) μ :=
    ((tupleWeight_integrable b ν hν (n+1)).const_mul (((n:ℝ)*2^n*(1/(b-a)))*C^(n+1))).integrableOn
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀:=q)
      (F:=rawIntegrand n U) (F':=rawIntegrandDeriv n U)
      (bound:=fun x => (((n:ℝ)*2^n*(1/(b-a)))*C^(n+1))*tupleWeight b (n+1) x) hδ
      (Filter.Eventually.of_forall fun w => (rawIntegrand_cont n U hU w).aestronglyMeasurable)
      hF_int (rawIntegrandDeriv_cont n U hU q).aestronglyMeasurable
      (ae_of_all _ fun x w h => rawIntegrandDeriv_strip_bound b a hb ha w (hw w h) n U C hC x)
      hB (ae_of_all _ fun x w _ => rawIntegrand_deriv n U w x)
  exact hh.2.differentiableAt.differentiableWithinAt

theorem frequencyTerm_strip_holomorphic (b : ℝ) (hb : 0 ≤ b)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (n : ℕ) (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (frequencyTerm n ν U) (puncturedStrip b) := by
  intro q hq
  have hq0 : q ≠ 0 := hq.2
  have hh : DifferentiableAt ℂ (fun w : ℂ => (Complex.I/(2*w))^(n+1)) q :=
    ((differentiableAt_const _).div ((differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) q).const_mul 2) (mul_ne_zero (by norm_num) hq0)).pow _
  exact hh.differentiableWithinAt.mul ((rawOrdered_strip_holomorphic b hb ν hν n U hU C hC q hq.1).mono inter_subset_left)

theorem local_strip_ball (b : ℝ) (q : ℂ) (hq : q ∈ puncturedStrip b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball q δ, w ∈ puncturedStrip b ∧ δ ≤ ‖w‖ := by
  let δ := min (‖q‖/2) ((q.im+b)/2)
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq.2
  have hq1 : 0 < (q.im+b)/2 := by have h : -b < q.im := hq.1; linarith
  have hδ : 0 < δ := lt_min (by positivity) hq1
  refine ⟨δ,hδ,fun w hw => ?_⟩
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have hnorm := norm_sub_norm_le q w
  rw [norm_sub_rev] at hnorm
  have hδq : δ ≤ ‖q‖/2 := min_le_left _ _
  have hw0 : δ ≤ ‖w‖ := by linarith
  have hi := Complex.abs_im_le_norm (w-q)
  rw [Complex.sub_im] at hi
  have hδi : δ ≤ (q.im+b)/2 := min_le_right _ _
  have hwim : -b < w.im := by linarith [neg_abs_le (w.im-q.im)]
  exact ⟨⟨hwim,norm_pos_iff.mp (hδ.trans_le hw0)⟩,hw0⟩

theorem frequencyDet_strip_holomorphic (b : ℝ) (hb : 0 ≤ b)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (expWeight b) ν)
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (frequencyDet ν U) (puncturedStrip b) := by
  intro q hq
  obtain ⟨δ,hδ,hball⟩ := local_strip_ball b q hq
  let M := ∫ x, expWeight b x ∂ν
  have hM : 0 ≤ M := integral_nonneg (fun x => (expWeight_pos b x).le)
  have hC0 := (norm_nonneg (U 0)).trans (hC 0)
  let B := C/δ*M
  let A : ℕ → ℝ := fun n => (1/2)*(B^(n+1)/((n+1).factorial:ℝ))
  have hA : Summable A := ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial B)).mul_left (1/2:ℝ)
  have hterm (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball q δ) : ‖frequencyTerm n ν U w‖ ≤ A n := by
    have h := hball w hw
    have hi : -b ≤ w.im := le_of_lt h.1.1
    have hh := frequencyTerm_strip_bound b hb w hi ν hν n U hU C hC
    have hp : (C/‖w‖)*M ≤ B := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC0 hδ h.2) hM
    exact hh.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ C/‖w‖*M) hp _) (by positivity)) (by norm_num))
  have hd := Complex.differentiableOn_tsum_of_summable_norm hA
    (fun n => (frequencyTerm_strip_holomorphic b hb ν hν n U hU C hC).mono (fun w hw => (hball w hw).1)) Metric.isOpen_ball hterm
  exact ((differentiableAt_const (1:ℂ)).add
      (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))).differentiableWithinAt

theorem expWeight_restrict_integrable (b R : ℝ) (hb : 0 ≤ b) (_hR : 0 ≤ R)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (expWeight b) (ν.restrict (Icc (-R) R)) := by
  apply (integrable_const (Real.exp (4*b*R))).mono'
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=ν) measurableSet_Icc] with x hx
    rw [expWeight,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity))

def cutoffDet (ν : Measure ℝ) (R : ℝ) (U : ℝ → ℂ) (q : ℂ) : ℂ :=
    frequencyDet (ν.restrict (Icc (-R) R)) U q

theorem cutoffDet_holomorphic (ν : Measure ℝ) [IsFiniteMeasure ν] (R : ℝ) (hR : 0 ≤ R)
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) :
    DifferentiableOn ℂ (cutoffDet ν R U) {q | q ≠ 0} := by
  intro q hq
  let b := |q.im|+1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hq' : q ∈ puncturedStrip b := ⟨by change -b < q.im; dsimp [b]; linarith [neg_abs_le q.im],hq⟩
  have h := frequencyDet_strip_holomorphic b hb (ν.restrict (Icc (-R) R))
    (expWeight_restrict_integrable b R hb hR ν) U hU C hC
  exact (h.differentiableAt ((puncturedStrip_open b).mem_nhds hq')).differentiableWithinAt

theorem cutoffDet_full_minors (ν : Measure ℝ) [IsFiniteMeasure ν] (R : ℝ) (hR : 0 ≤ R)
    (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) (q : ℂ) :
    cutoffDet ν R U q = 1+∑' n, allPhysicalTerm q (ν.restrict (Icc (-R) R)) U n := by
  let b := |q.im|+1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  exact frequencyDet_full_strip b hb q (by dsimp [b]; linarith [neg_abs_le q.im])
    _ (expWeight_restrict_integrable b R hb hR ν) U hU C hC

theorem physical_cutoff_holomorphic (base : Profile) (R : ℝ) (hR : 0 ≤ R) (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (cutoffDet base.measure R (couplingWeight base σ z)) {q | q ≠ 0} :=
  cutoffDet_holomorphic base.measure R hR _ (couplingWeight_cont base σ z) _ (couplingWeight_norm base σ z)

end M15.Jost522.Fredholm.ComplexWave
