import M15_V590N_ThresholdODE
import M15_V590N_ThresholdGreen
import M15_V590I_ModeUniqueness

noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.Jost522.Fredholm M15.SpatialContinuation
open M15.Jost522.Fredholm.Parametric (physicalPotential physicalPotential_cont physicalPotential_even)

def leftZero (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :=
  rightZero base σ c (-x)

theorem rightZero_solves (base : Profile) (σ : ℝ) (c : ℂ) :
    solvesReal (physicalPotential base σ c) (rightZero base σ c) :=
  ⟨fun x => (rightZero_deriv_local base σ c (show x-1 < x by linarith)).differentiableAt,
    rightZero_ode base σ c⟩

theorem leftZero_solves (base : Profile) (σ : ℝ) (c : ℂ) :
    solvesReal (physicalPotential base σ c) (leftZero base σ c) := by
  convert solvesReal_reflect (rightZero_solves base σ c) using 1
  funext x
  exact (physicalPotential_even base σ c x).symm

theorem leftZero_normalized (base : Profile) (σ : ℝ) (c : ℂ) :
    Tendsto (leftZero base σ c) atBot (𝓝 1) :=
  (rightZero_normalized base σ c).comp tendsto_neg_atBot_atTop

theorem rightZero_ne (base : Profile) (σ : ℝ) (c : ℂ) :
    rightZero base σ c ≠ 0 := by
  intro h
  have hz := rightZero_normalized base σ c
  rw [h] at hz
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x:= (0:ℂ))) hz)

theorem leftZero_ne (base : Profile) (σ : ℝ) (c : ℂ) :
    leftZero base σ c ≠ 0 := by
  intro h
  apply rightZero_ne base σ c
  funext x
  simpa [leftZero] using congrFun h (-x)

theorem rightData_zero (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) {x : ℝ} (hx : A ≤ x) :
    rightData A base σ c x zeroWave = rightZero base σ c x := by
  rw [rightZero_cutoff base σ c hx]
  simp [rightData,zeroWave]

theorem momentumData_zero (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) {x : ℝ} (hx : A ≤ x) :
    momentumData A base σ c x zeroWave = deriv (rightZero base σ c) x := by
  rw [(rightZero_deriv_local base σ c (show x-1 < x by linarith)).deriv]
  simp only [momentumData,zeroWave,mul_zero,zero_mul,Complex.exp_zero,zero_sub,one_mul,zeroMomentum]
  congr 1
  unfold modulated rightTail
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [zero_mul,mul_zero,Complex.exp_zero,one_mul,truncatedSource]
  have hxy : x < y := hy
  rw [← rightZero_cutoff base σ c (hx.trans hxy.le),
    ← rightZero_cutoff base σ c (show x-1 ≤ y by linarith)]

theorem leftZero_deriv (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    deriv (leftZero base σ c) x = -deriv (rightZero base σ c) (-x) := by
  have h := (((rightZero_solves base σ c).1 (-x)).hasDerivAt.scomp x (hasDerivAt_neg x))
  simpa [leftZero] using h.deriv

theorem thresholdW_eq_realWronskian (base : Profile) (σ : ℝ) (c : ℂ) :
    thresholdW base σ c zeroWave = realWronskian (leftZero base σ c) (rightZero base σ c) 0 := by
  rw [thresholdW,rightData_zero _ _ _ _ (le_refl (0:ℝ)),momentumData_zero _ _ _ _ (le_refl (0:ℝ)),
    realWronskian,leftZero_deriv]
  simp only [leftZero,neg_zero]
  ring

theorem threshold_resonance_iff (base : Profile) (σ : ℝ) (c : ℂ) :
    thresholdW base σ c zeroWave = 0 ↔ commonOutgoingMode (leftZero base σ c) (rightZero base σ c) := by
  rw [thresholdW_eq_realWronskian]
  exact wronskian_zero_iff_common_mode (physicalPotential_cont base σ c)
    (leftZero_solves base σ c) (rightZero_solves base σ c) (leftZero_ne base σ c) (rightZero_ne base σ c) 0

theorem threshold_center_criterion (base : Profile) (σ : ℝ) (c : ℂ) :
    thresholdW base σ c zeroWave = 0 ↔
      rightZero base σ c 0 = 0 ∨ deriv (rightZero base σ c) 0 = 0 := by
  rw [thresholdW_zero_iff_center,rightData_zero _ _ _ _ (le_refl (0:ℝ)),momentumData_zero _ _ _ _ (le_refl (0:ℝ))]

theorem threshold_center_nonzero_state (base : Profile) (σ : ℝ) (c : ℂ) :
    rightZero base σ c 0 ≠ 0 ∨ deriv (rightZero base σ c) 0 ≠ 0 :=
  nonzero_state (physicalPotential_cont base σ c) (rightZero_solves base σ c) (rightZero_ne base σ c) 0

theorem common_mode_has_nonzero_limits (base : Profile) (σ : ℝ) (c : ℂ)
    (h : thresholdW base σ c zeroWave = 0) :
    ∃ u : ℝ → ℂ, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ solvesReal (physicalPotential base σ c) u ∧
      Tendsto u atBot (𝓝 a) ∧ Tendsto u atTop (𝓝 b) := by
  obtain ⟨u,hu,⟨a,ha⟩,⟨b,hb⟩⟩ := (threshold_resonance_iff base σ c).mp h
  have ha0 : a ≠ 0 := by intro h; apply hu; rw [ha,h]; funext x; simp
  have hb0 : b ≠ 0 := by intro h; apply hu; rw [hb,h]; funext x; simp
  refine ⟨u,a,b,ha0,hb0,?_,?_,?_⟩
  · rw [ha]; exact solvesReal_smul (leftZero_solves base σ c) a
  · rw [ha]; simpa using (leftZero_normalized base σ c).const_mul a
  · rw [hb]; simpa using (rightZero_normalized base σ c).const_mul b

end M15.Threshold
