import M15_V607O_GlobalResummed

/-! Fixed Banach-valued Cauchy arrays for the three energy-entire
parity core operators, with a certified joint truncation error. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def diskTaylor (F : ℂ→E) (R : ℝ) (m : ℕ) : E :=
  cauchyPowerSeries F 0 R m (fun _ => 1)

theorem diskTaylor_hasSum {F : ℂ→E} {R : ℝ}
    (hF : DifferentiableOn ℂ F (closedBall 0 R)) (hR : 0<R)
    {z : ℂ} (hz : ‖z‖<R) :
    HasSum (fun n => z^n • diskTaylor F R n) (F z) := by
  let ρ : NNReal := ⟨R,hR.le⟩
  have h := hF.hasFPowerSeriesOnBall (R:=ρ) (show 0<ρ from hR)
  have hz' : z ∈ EMetric.ball 0 (ρ:ENNReal) := by
    rw [EMetric.mem_ball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_coe_iff (norm_nonneg _)]
    exact hz
  have hs := h.hasSum hz'
  rw [zero_add] at hs
  exact hs.congr_fun (fun n => (series_diagonal _ n z).symm)

theorem diskTaylor_bound {F : ℂ→E} {R A : ℝ}
    (hF : DifferentiableOn ℂ F (closedBall 0 R))
    (hR : 0<R) (hA : ∀ z, ‖z‖=R → ‖F z‖≤A) (n : ℕ) :
    ‖diskTaylor F R n‖≤A*(R⁻¹)^n := by
  unfold diskTaylor
  have h : ‖cauchyPowerSeries F 0 R n (fun _ => (1:ℂ))‖≤‖cauchyPowerSeries F 0 R n‖ := by
    simpa only [norm_one,Finset.prod_const_one,mul_one] using
      (cauchyPowerSeries F 0 R n).le_opNorm (fun _ => (1:ℂ))
  refine h.trans ((norm_cauchyPowerSeries_le F 0 R n).trans ?_)
  rw [abs_of_pos hR]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : Continuous (fun θ : ℝ => ‖F (circleMap 0 R θ)‖) :=
    (hF.continuousOn.comp_continuous (continuous_circleMap _ _)
      (fun θ => mem_closedBall_zero_iff.mpr (by rw [norm_circleMap_zero,abs_of_pos hR]))).norm
  have hi := intervalIntegral.integral_mono_on (μ:=volume) Real.two_pi_pos.le
    (hc.intervalIntegrable 0 (2*Real.pi)) (continuous_const.intervalIntegrable 0 (2*Real.pi))
    (fun θ _ => hA _ (by rw [norm_circleMap_zero,abs_of_pos hR]))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  field_simp [Real.pi_pos.ne']

theorem diskTaylor_remainder {F : ℂ→E} {R A : ℝ}
    (hF : DifferentiableOn ℂ F (closedBall 0 R))
    (hR : 0<R) (hA0 : 0≤A) (hA : ∀ z, ‖z‖=R → ‖F z‖≤A)
    {z : ℂ} (hz : ‖z‖/R≤1/2) (N : ℕ) :
    ‖F z-∑ n ∈ Finset.range N,z^n • diskTaylor F R n‖≤2*A*(‖z‖/R)^N := by
  let b := ‖z‖/R
  have hb : 0≤b := by positivity
  have hbb : b≤1/2 := hz
  have hb1 : b<1 := hz.trans_lt (by norm_num)
  let f := fun n : ℕ => z^n • diskTaylor F R n
  have hzR : ‖z‖<R := by
    have h := (div_lt_iff₀ hR).mp hb1
    linarith
  have hf := diskTaylor_hasSum hF hR hzR
  have hterm (n : ℕ) : ‖f n‖≤A*b^n := by
    dsimp only [f,b]
    rw [norm_smul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (diskTaylor_bound hF hR hA n) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv,mul_pow]
    ring
  have hgeom : Summable (fun k : ℕ => A*b^N*(1/2:ℝ)^k) :=
    (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).mul_left _
  have htail (k : ℕ) : ‖f (k+N)‖≤A*b^N*(1/2:ℝ)^k := by
    refine (hterm _).trans ?_
    rw [pow_add]
    trans A*((1/2:ℝ)^k*b^N)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbb _) (by positivity)) hA0
    · ring_nf; rfl
  have hnorm : Summable (fun k : ℕ => ‖f (k+N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail hgeom
  have ht := hf.summable.sum_add_tsum_nat_add N
  rw [hf.tsum_eq] at ht
  have he : F z-(∑ k ∈ Finset.range N,f k)=∑' k : ℕ,f (k+N) := by
    rw [← ht]
    abel
  change ‖F z-∑ k ∈ Finset.range N,f k‖≤_
  rw [he]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((Summable.tsum_le_tsum htail hnorm hgeom).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)]
  change A*b^N*(1-1/2)⁻¹=2*A*b^N
  <;> ring


def diskEnvelope (F : ℂ→E) (R : ℝ) : ℝ :=
  max 1 (sSup ((fun w : ℂ => ‖F w‖) '' sphere 0 R))

theorem diskEnvelope_pos (F : ℂ→E) (R : ℝ) : 0<diskEnvelope F R :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem diskEnvelope_bound {F : ℂ→E} {R : ℝ}
    (hF : ContinuousOn F (closedBall 0 R)) {w : ℂ} (hw : ‖w‖=R) :
    ‖F w‖≤diskEnvelope F R := by
  have hc : IsCompact ((fun w : ℂ => ‖F w‖) '' sphere 0 R) :=
    (isCompact_sphere _ _).image_of_continuousOn (hF.mono sphere_subset_closedBall).norm
  have hm : ‖F w‖ ∈ (fun w : ℂ => ‖F w‖) '' sphere 0 R :=
    ⟨w,by simpa only [mem_sphere,dist_zero_right] using hw,rfl⟩
  exact (le_csSup hc.bddAbove hm).trans (le_max_right _ _)

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def coreCrossCoefficient (R : ℝ) (m : ℕ) : g.CoreOp c R :=
  diskTaylor (g.crossOp c R) (R/2) m
def coreEvenCoefficient (R : ℝ) (m : ℕ) : g.CoreOp c R :=
  diskTaylor (g.evenOp c R) (R/2) m
def coreOddCoefficient (R : ℝ) (m : ℕ) : g.CoreOp c R :=
  diskTaylor (g.oddOp c R) (R/2) m

def coreCauchyEnvelope (R : ℝ) : ℝ :=
  max (diskEnvelope (g.crossOp c R) (R/2))
    (max (diskEnvelope (g.evenOp c R) (R/2)) (diskEnvelope (g.oddOp c R) (R/2)))

def corePolynomial (R : ℝ) (e a b : ℂ) (L : ℕ) : g.CoreOp c R :=
  ∑ m ∈ Finset.range L, e^m • (g.coreCrossCoefficient c R m+
    (a/b) • g.coreEvenCoefficient c R m+(b/a) • g.coreOddCoefficient c R m)

def corePolynomialError (R : ℝ) (a b : ℂ) (L : ℕ) : ℝ :=
  2*g.coreCauchyEnvelope c R*(1/2:ℝ)^L*(1+‖a/b‖+‖b/a‖)

theorem coreCauchyEnvelope_pos (R : ℝ) : 0<g.coreCauchyEnvelope c R :=
  (diskEnvelope_pos _ _).trans_le (le_max_left _ _)

theorem corePolynomial_hasSum (R : ℝ) (hR : 0<R) {e : ℂ} (he : ‖e‖<R/2) (a b : ℂ) :
    HasSum (fun m => e^m • (g.coreCrossCoefficient c R m+
      (a/b) • g.coreEvenCoefficient c R m+(b/a) • g.coreOddCoefficient c R m))
      (g.finitePartProjectiveOp c R e a b) := by
  have hsub : closedBall (0:ℂ) (R/2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  exact power_series_smul_sum _ _ _ _ _ _
    (diskTaylor_hasSum ((g.crossOp_analytic c R).differentiableOn.mono hsub) (by positivity) he)
    (diskTaylor_hasSum ((g.evenOp_analytic c R).differentiableOn.mono hsub) (by positivity) he)
    (diskTaylor_hasSum ((g.oddOp_analytic c R).differentiableOn.mono hsub) (by positivity) he)

theorem corePolynomial_error (R : ℝ) (hR : 0<R) {e : ℂ} (he : ‖e‖≤R/4)
    (a b : ℂ) (L : ℕ) :
    ‖g.finitePartProjectiveOp c R e a b-g.corePolynomial c R e a b L‖≤
      g.corePolynomialError c R a b L := by
  let M := g.coreCauchyEnvelope c R
  have hM := g.coreCauchyEnvelope_pos c R
  have hsub : closedBall (0:ℂ) (R/2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hr : 0<R/2 := by positivity
  have hz : ‖e‖/(R/2)≤1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hb (F : ℂ→g.CoreOp c R) (hF : AnalyticOnNhd ℂ F (ball 0 R))
      (hFM : diskEnvelope F (R/2)≤M) :
      ‖F e-∑ m ∈ Finset.range L,e^m • diskTaylor F (R/2) m‖≤(2*M)*(1/2:ℝ)^L := by
    have h := diskTaylor_remainder (hF.differentiableOn.mono hsub) hr hM.le
      (fun w hw => (diskEnvelope_bound (hF.continuousOn.mono hsub) hw).trans hFM) hz L
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr.le) hz L) (by positivity))
  unfold corePolynomial finitePartProjectiveOp corePolynomialError
  rw [power_series_partial_distrib (g.coreCrossCoefficient c R) (g.coreEvenCoefficient c R) (g.coreOddCoefficient c R) (a/b) (b/a) e L]
  apply projective_norm_remainder _ _ _ _ _ _ _ _ (2*M) ((1/2:ℝ)^L)
  · exact hb _ (g.crossOp_analytic c R) (le_max_left _ _)
  · exact hb _ (g.evenOp_analytic c R) ((le_max_left _ _).trans (le_max_right _ _))
  · exact hb _ (g.oddOp_analytic c R) ((le_max_right _ _).trans (le_max_right _ _))

theorem corePolynomialError_tendsto (R : ℝ) (a b : ℂ) :
    Tendsto (g.corePolynomialError c R a b) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ))
    (by norm_num : (1/2:ℝ)<1)).const_mul (2*g.coreCauchyEnvelope c R)).mul_const
    (1+‖a/b‖+‖b/a‖)
  simpa only [mul_zero,zero_mul,corePolynomialError] using h

def coreResummedOrder (R : ℝ) (a b : ℂ) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ L, g.corePolynomialError c R a b L≤ε then Nat.find h else 0

theorem coreResummedOrder_certified (R : ℝ) (a b : ℂ) {ε : ℝ} (hε : 0<ε) :
    g.corePolynomialError c R a b (g.coreResummedOrder c R a b ε)≤ε := by
  classical
  have h : ∃ L, g.corePolynomialError c R a b L≤ε :=
    ((g.corePolynomialError_tendsto c R a b).eventually_lt_const hε).exists.imp
      (fun _ h => h.le)
  unfold coreResummedOrder
  rw [dif_pos h]
  exact Nat.find_spec h

/-- Both sums are genuinely finite and all coefficients are fixed.
The two orders are adaptive, including at arbitrarily large windings. -/
theorem fully_resummed_operator_accuracy (R : ℝ) (hR : 0<R) {ε : ℝ} (hε : 0<ε) :
    ∀ ζ : ℂ, ‖energy ζ‖≤R/4 → g.W c ζ≠0 →
      let N := g.resummedOrder c R ζ (ε/2)
      let a := g.resummedA c ζ N
      let b := g.resummedB c ζ N
      let L := g.coreResummedOrder c R a b (ε/2)
      a≠0 ∧ b≠0 ∧ ‖g.impedance c ζ-b/a‖≤ε ∧ ‖g.admittance c ζ-a/b‖≤ε ∧
      ‖g.projectiveOp c R ζ-g.corePolynomial c R (energy ζ) a b L‖≤ε := by
  intro ζ he hw
  dsimp only
  have hε' : 0<ε/2 := by positivity
  obtain ⟨ha,hb,hi,hj,ho⟩ := g.global_resummed_accuracy c R hε' ζ hw
  let a := g.resummedA c ζ (g.resummedOrder c R ζ (ε/2))
  let b := g.resummedB c ζ (g.resummedOrder c R ζ (ε/2))
  let L := g.coreResummedOrder c R a b (ε/2)
  have hc := (g.corePolynomial_error c R hR he a b L).trans
    (g.coreResummedOrder_certified c R a b hε')
  refine ⟨ha,hb,hi.trans (by linarith),hj.trans (by linarith),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g.finitePartProjectiveOp c R (energy ζ) a b) _).trans
    ((add_le_add ho hc).trans_eq (by ring))

theorem fully_resummed_all_sheets (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) {ε : ℝ} (hε : 0<ε) :
    ∀ j : ℤ, g.W c (deck j ζ)≠0 →
      let w := deck j ζ
      let N := g.resummedOrder c R w (ε/2)
      let a := g.resummedA c w N
      let b := g.resummedB c w N
      let L := g.coreResummedOrder c R a b (ε/2)
      a≠0 ∧ b≠0 ∧ ‖g.impedance c w-b/a‖≤ε ∧ ‖g.admittance c w-a/b‖≤ε ∧
      ‖g.projectiveOp c R w-g.corePolynomial c R (energy ζ) a b L‖≤ε := by
  intro j hw
  have h : energy (deck j ζ)=energy ζ := by simp [energy,deck_exp]
  have hh : ‖energy (deck j ζ)‖≤R/4 := by rwa [h]
  simpa only [h] using g.fully_resummed_operator_accuracy c R hR hε (deck j ζ) hh hw

end M15.Normalized.ComplexGeometry.LogGeometry
