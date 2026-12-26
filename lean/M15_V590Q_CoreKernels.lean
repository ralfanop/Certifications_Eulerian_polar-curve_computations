import M15_V590Q_CoreGrowth

noncomputable section
set_option maxHeartbeats 900000
open Set Complex Filter Topology Metric
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.CentralODE M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def corePair (v w : State) (e : ℂ) (xy : ℝ × ℝ) :=
  g.basis c v e (min xy.1 xy.2)*g.basis c w e (max xy.1 xy.2)

def corePairRaw (R : ℝ) (v w : State) (e : ℂ) (xy : ℝ × ℝ) :=
  damping (g.coreExponent c R) xy.1*damping (g.coreExponent c R) xy.2*g.corePair c v w e xy

theorem corePair_cont (v w : State) (e : ℂ) : Continuous (g.corePair c v w e) :=
  (((g.basis_solves c v e).1.continuous.comp (continuous_fst.min continuous_snd)).mul
    ((g.basis_solves c w e).1.continuous.comp (continuous_fst.max continuous_snd)))

theorem corePairRaw_cont (R : ℝ) (v w : State) (e : ℂ) : Continuous (g.corePairRaw c R v w e) :=
  (((damping_cont _).comp continuous_fst).mul ((damping_cont _).comp continuous_snd)).mul
    (g.corePair_cont c v w e)

theorem corePairRaw_bound (R : ℝ) (v w : State) {e : ℂ} (he : e ∈ ball 0 R) (xy : ℝ × ℝ) :
    ‖g.corePairRaw c R v w e xy‖ ≤ ‖v‖*‖w‖ := by
  rcases xy with ⟨x,y⟩
  let L := g.coreExponent c R
  simp only [corePairRaw,corePair,norm_mul,damping_norm]
  calc
    _ ≤ Real.exp (-L*|x|)*Real.exp (-L*|y|)*(‖v‖*Real.exp (L*|min x y|)*
        (‖w‖*Real.exp (L*|max x y|))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (g.basis_uniform c R he v _) (g.basis_uniform c R he w _)
        (norm_nonneg _) (by positivity)
    _ = ‖v‖*‖w‖ := by
      rw [show Real.exp (-L*|x|)*Real.exp (-L*|y|)*(‖v‖*Real.exp (L*|min x y|)*
          (‖w‖*Real.exp (L*|max x y|))) =
        ‖v‖*‖w‖*(Real.exp (-L*|x|)*Real.exp (-L*|y|)*Real.exp (L*|min x y|)*
          Real.exp (L*|max x y|)) by ring]
      simp only [← Real.exp_add]
      rw [show -L*|x| + -L*|y| + L*|min x y|+L*|max x y| = 0 by
        nlinarith [congrArg (fun z : ℝ => L*z) (abs_min_max x y)],Real.exp_zero,mul_one]

def corePairBCF (R : ℝ) (v w : State) (e : ℂ) : BKernel := by
  classical
  exact if he : e ∈ ball 0 R then BoundedContinuousFunction.ofNormedAddCommGroup
    (g.corePairRaw c R v w e) (g.corePairRaw_cont c R v w e) (‖v‖*‖w‖)
    (g.corePairRaw_bound c R v w he) else 0

theorem corePairBCF_apply (R : ℝ) (v w : State) {e : ℂ} (he : e ∈ ball 0 R) (xy : ℝ × ℝ) :
    g.corePairBCF c R v w e xy = g.corePairRaw c R v w e xy := by
  simp [corePairBCF,he,BoundedContinuousFunction.coe_ofNormedAddCommGroup]

theorem corePairBCF_bound (R : ℝ) (v w : State) {e : ℂ} (he : e ∈ ball 0 R) :
    ‖g.corePairBCF c R v w e‖ ≤ ‖v‖*‖w‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro xy
  rw [g.corePairBCF_apply c R v w he]
  exact g.corePairRaw_bound c R v w he xy

theorem corePairRaw_analytic (R : ℝ) (v w : State) (xy : ℝ × ℝ) :
    AnalyticOnNhd ℂ (fun e => g.corePairRaw c R v w e xy) univ :=
  fun e he => (analyticAt_const.mul ((g.basis_analytic c v _ e he).mul (g.basis_analytic c w _ e he)))

theorem corePairBCF_analytic (R : ℝ) (v w : State) :
    AnalyticOnNhd ℂ (g.corePairBCF c R v w) (ball 0 R) := by
  intro e he
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball e he
  let r := ε/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : ball e (3*r) ⊆ ball (0:ℂ) R := (ball_subset_ball (by dsimp [r]; linarith)).trans hsub
  apply boundedMap_analytic hr (show 0 ≤ ‖v‖*‖w‖ by positivity)
  · intro xy z hz
    apply (g.corePairRaw_analytic c R v w xy z (mem_univ _)).congr
    filter_upwards [isOpen_ball.mem_nhds (hs hz)] with a ha
    exact (g.corePairBCF_apply c R v w ha xy).symm
  · intro z hz xy
    rw [g.corePairBCF_apply c R v w (hs hz)]
    exact g.corePairRaw_bound c R v w (hs hz) xy

def coreCrossBCF (R : ℝ) (e : ℂ) : BKernel :=
  (-1/2:ℂ) • (g.corePairBCF c R (1,0) (0,1) e-g.corePairBCF c R (0,1) (1,0) e)

def coreEvenBCF (R : ℝ) (e : ℂ) : BKernel :=
  (-1/2:ℂ) • g.corePairBCF c R (1,0) (1,0) e

def coreOddBCF (R : ℝ) (e : ℂ) : BKernel :=
  (1/2:ℂ) • g.corePairBCF c R (0,1) (0,1) e

theorem coreCrossBCF_apply (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (x y : ℝ) :
    g.coreCrossBCF c R e (x,y) = damping (g.coreExponent c R) x*damping (g.coreExponent c R) y*g.crossCore c e x y := by
  simp only [coreCrossBCF,BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sub_apply,smul_eq_mul,
    g.corePairBCF_apply c R _ _ he,corePairRaw,corePair,crossCore,evenBasis,oddBasis]
  ring

theorem coreEvenBCF_apply (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (x y : ℝ) :
    g.coreEvenBCF c R e (x,y) = damping (g.coreExponent c R) x*damping (g.coreExponent c R) y*g.evenCore c e x y := by
  simp only [coreEvenBCF,BoundedContinuousFunction.smul_apply,smul_eq_mul,g.corePairBCF_apply c R _ _ he,
    corePairRaw,corePair,evenCore,evenBasis]
  rw [← mul_assoc,minmax_mul]; ring

theorem coreOddBCF_apply (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (x y : ℝ) :
    g.coreOddBCF c R e (x,y) = damping (g.coreExponent c R) x*damping (g.coreExponent c R) y*g.oddCore c e x y := by
  simp only [coreOddBCF,BoundedContinuousFunction.smul_apply,smul_eq_mul,g.corePairBCF_apply c R _ _ he,
    corePairRaw,corePair,oddCore,oddBasis]
  rw [← mul_assoc,minmax_mul]; ring

theorem coreCrossBCF_analytic (R : ℝ) :
    AnalyticOnNhd ℂ (g.coreCrossBCF c R) (ball 0 R) :=
  analyticOnNhd_const.smul ((g.corePairBCF_analytic c R (1,0) (0,1)).sub
    (g.corePairBCF_analytic c R (0,1) (1,0)))

theorem coreEvenBCF_analytic (R : ℝ) :
    AnalyticOnNhd ℂ (g.coreEvenBCF c R) (ball 0 R) :=
  analyticOnNhd_const.smul (g.corePairBCF_analytic c R (1,0) (1,0))

theorem coreOddBCF_analytic (R : ℝ) :
    AnalyticOnNhd ℂ (g.coreOddBCF c R) (ball 0 R) :=
  analyticOnNhd_const.smul (g.corePairBCF_analytic c R (0,1) (0,1))

end M15.Normalized.ComplexGeometry.LogGeometry
