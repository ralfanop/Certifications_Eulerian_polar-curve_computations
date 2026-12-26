import M15_V574F_VolterraResolvent
import M15_Jost540_AnalyticClosure

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (k : UpperWave) (base : Profile)
local notation "H" => Ltwo base.measure
local notation "P" => physicalOperator k base
local notation "L" => fun σ z => modKernel k (scaledWeight k base σ z) (scaledWeight_cont k base σ z) (scaledBound k σ z) (scaledWeight_norm k base σ z)

theorem physical_mod_scaled_trace {ι : Type*} (e : HilbertBasis ι ℂ H)
    (hi : 0 < k.q.im) (σ : ℝ) (z t : ℂ) (n : ℕ) :
    tr e ((-(t • P σ z))^(n+1)) = tr e ((-(t • (L σ z).op base.measure))^(n+1)) := by
  simp only [← neg_smul,smul_pow,trace_smul,physical_mod_trace k base e hi σ z]

theorem physical_mod_trace_log {ι : Type*} (e : HilbertBasis ι ℂ H)
    (hi : 0 < k.q.im) (σ : ℝ) (z t : ℂ) :
    absoluteDet e (-(t • P σ z)) = absoluteDet e (-(t • (L σ z).op base.measure)) := by
  unfold absoluteDet absoluteLog
  congr 1
  apply tsum_congr
  intro n
  unfold absoluteLogTerm
  rw [physical_mod_scaled_trace k base e hi σ z t n]

theorem physical_det_germ {ι : Type*} (e : HilbertBasis ι ℂ H)
    (hi : 0 < k.q.im) (σ : ℝ) (z : ℂ) :
    (fun t : ℂ => absoluteDet e (-(t • P σ z))) =ᶠ[𝓝 0] scaledMinorDet k base σ z := by
  filter_upwards [mod_det_germ k base.measure (scaledWeight k base σ z) (scaledWeight_cont k base σ z)
    (scaledBound k σ z) (scaledWeight_norm k base σ z) e hi base.measure_firstMoment] with t ht
  rw [physical_mod_trace_log k base e hi σ z t]
  exact ht

theorem physical_det_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • P σ z))) :
    F = scaledMinorDet k base σ z :=
  (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    ((scaledMinorDet_entire k base σ z).differentiableOn.analyticOnNhd isOpen_univ)
    (hg.trans (physical_det_germ k base e hi σ z))

theorem physical_det_wronskian_entire {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (σ : ℝ) (z : ℂ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t : ℂ => absoluteDet e (-(t • P σ z))) (x : ℝ) :
    wronskian k base σ z x = 2*Complex.I*k.q*F 1 := by
  rw [physical_det_unique_entire k base e hi σ z F hF hg,scaledMinorDet_one,wronskian_identity]

theorem physical_det_eq_minor_of_small {ι : Type*} (e : HilbertBasis ι ℂ H) (hi : 0 < k.q.im)
    (σ : ℝ) (z t : ℂ) (hsmall : ‖t • P σ z‖ < 1) :
    absoluteDet e (-(t • P σ z)) = scaledMinorDet k base σ z t := by
  let A := -(P σ z)
  have hA : Nuclear A := by
    rw [show A = (-1:ℂ) • P σ z by simp [A] ]
    exact nuc_smul _ (physicalOperator_nuclear k base σ z) _
  have hs : ‖t‖*‖A‖ < 1 := by
    rw [show ‖A‖ = ‖P σ z‖ by simp [A], ← norm_smul]
    exact hsmall
  -- Instead of dividing by ‖A‖, choose the radius by openness of s ↦ s‖A‖.
  have hc : Continuous (fun s : ℝ => s*‖A‖) := continuous_id.mul continuous_const
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually (gt_mem_nhds hs))
  let R := ‖t‖+ε/2
  have hR : 0 < R := by dsimp [R]; positivity
  have ht : ‖t‖ < R := by dsimp [R]; linarith
  have hRs : R*‖A‖ < 1 := by
    apply hB
    rw [Metric.mem_ball,Real.dist_eq,show R-‖t‖ = ε/2 by dsimp [R]; ring,abs_of_pos (by positivity)]
    linarith
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => absoluteDet e (w • A)) (Metric.ball 0 R) := by
    intro w hw
    apply scaled_absoluteDet_analyticAt e A hA w
    rw [norm_smul]
    have hn : ‖w‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)).trans_lt hRs
  have hb : AnalyticOnNhd ℂ (scaledMinorDet k base σ z) (Metric.ball 0 R) :=
    (scaledMinorDet_entire k base σ z).differentiableOn.analyticOnNhd Metric.isOpen_ball
  have hg : (fun w : ℂ => absoluteDet e (w • A)) =ᶠ[𝓝 0] scaledMinorDet k base σ z := by
    simpa only [A,smul_neg] using physical_det_germ k base e hi σ z
  have he := ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball (0:ℂ) R).isPreconnected (Metric.mem_ball_self hR) hg
  simpa only [A,smul_neg] using he (show t ∈ Metric.ball 0 R by simpa [Metric.mem_ball,dist_zero_right] using ht)

end M15.Jost522.Fredholm.ComplexWave
