import M15_V590Q_ProjectiveOperator

noncomputable section
set_option maxHeartbeats 1200000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.CentralODE M15.SpatialContinuation
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem coreLocal_bound (R : ℝ) {ζ : ℂ} (he : ζ ∈ coreDomain R) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 ≤ A ∧ ball ζ ε ⊆ coreDomain R ∧
      ∀ z ∈ ball ζ ε, ∀ x : ℝ,
        ‖g.rightProper c z x‖ ≤ A*Real.exp (g.coreExponent c R*|x|) ∧
        ‖g.leftProper c z x‖ ≤ A*Real.exp (g.coreExponent c R*|x|) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (coreDomain_open R) ζ he
  have hcont : Continuous (fun z => g.stateProper c z 0) :=
    continuous_iff_continuousOn_univ.mpr (g.stateProper_spectral c 0).continuousOn
  obtain ⟨A,hA⟩ := (isCompact_closedBall ζ ε).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨ε,max A 0,hε,le_max_right _ _,hsub,fun z hz x => ?_⟩
  have hstart := (hA z (ball_subset_closedBall hz)).trans (le_max_left A 0)
  have hb (t : ℝ) : ‖g.coeff c z t‖ ≤ g.coreExponent c R :=
    g.energyCoeff_uniform c R (hsub hz) t
  have h (t : ℝ) : ‖g.rightProper c z t‖ ≤ max A 0 * Real.exp (g.coreExponent c R*|t|) :=
    (norm_fst_le (g.stateProper c z t)).trans ((g.stateProper_growth c z (g.coreExponent_ge c R) hb t).trans
      (mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le))
  exact ⟨h x,by rw [g.leftProper_reflect,← abs_neg x]; exact h (-x)⟩

theorem projectiveOp_physical (R : ℝ) {ζ : ℂ} (hz : ζ ∈ principalUpper) (he : ζ ∈ coreDomain R)
    (hr : 0 < (Complex.exp ζ).re) (hc : c.im=0) :
    ∃ a b : ℝ, ∃ D : Set ℂ, ∃ d : CentralData k n c a b B D,
      ∃ hq : ((Complex.exp ζ)^2).im ≠ 0,
        g.W c ζ ≠ 0 ∧
        ∃ hs : 0 ≤ g.coreWeight c R,
          g.projectiveOp c R ζ =
            (physicalOutput hs).comp ((d.physicalResolvent hq).comp (physicalInput hs)) := by
  obtain ⟨ε,A,hε,hA,hs,hb⟩ := g.coreLocal_bound c R he
  let e : g.GrowthRegion c := ⟨ball ζ ε,isOpen_ball,subset_univ _,g.coreExponent c R,g.coreExponent_ge c R,A,hA,hb⟩
  have hζ : ζ ∈ e.U := mem_ball_self hε
  obtain ⟨a,b,D,d,hq,hw,hphys⟩ := weighted_physical e hz hζ hr hc
  have hEq : g.projectiveOp c R ζ = e.weightedResolvent ζ := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [g.projectiveOp_ae c R he hw f,e.weightedResolvent_ae hζ f] with x hx hy
    exact hx.trans hy.symm
  exact ⟨a,b,D,d,hq,hw,e.exponent_pos.le,hEq.trans hphys⟩

end M15.Normalized.ComplexGeometry.LogGeometry
