import M15_V574E_VolterraBoundary

/-! For complex q in the closed upper half-plane, the shifted exponential
must remain inside its right tail. An unshifted oscillatory source need
not be integrable on the entire line. -/
noncomputable section
set_option maxHeartbeats 350000
open MeasureTheory Filter Set Topology
open scoped Interval
namespace M15.Jost522.Fredholm.ComplexWave
variable (k : UpperWave)

theorem phase_norm_formula (s : ℝ) :
    ‖expPhase (Complex.I*k.q) s‖ = Real.exp (-k.q.im*s) := by
  rw [expPhase,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem doubled_phase_norm (s : ℝ) :
    ‖expPhase (2*Complex.I*k.q) s‖ = Real.exp (-2*k.q.im*s) := by
  rw [expPhase,Complex.norm_exp]
  congr 1
  norm_num [Complex.mul_re,Complex.mul_im]

theorem doubled_phase_bound (s : ℝ) (hs : 0 ≤ s) : ‖expPhase (2*Complex.I*k.q) s‖ ≤ 1 := by
  rw [doubled_phase_norm, ← Real.exp_zero,Real.exp_le_exp]
  nlinarith [mul_nonneg k.im_nonneg hs]

theorem phase_shift_product (x y : ℝ) :
    expPhase (-(2*Complex.I*k.q)) x * expPhase (2*Complex.I*k.q) y =
      expPhase (2*Complex.I*k.q) (y-x) := by
  unfold expPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def complexModulated (g : ℝ → ℂ) (x : ℝ) : ℂ :=
    ∫ y in Ioi x, expPhase (2*Complex.I*k.q) (y-x) * g y

def cutoffSource (g : ℝ → ℂ) (a : ℝ) (y : ℝ) : ℂ :=
    expPhase (2*Complex.I*k.q) (max a y) * g y

theorem cutoffSource_integrable (g : ℝ → ℂ) (hg : Integrable g) (a : ℝ) :
    Integrable (cutoffSource k g a) := by
  apply hg.bdd_mul ((expPhase_cont _).comp (continuous_const.max continuous_id)).aestronglyMeasurable
  refine ⟨Real.exp (-2*k.q.im*a),fun y => ?_⟩
  change ‖expPhase (2*Complex.I*k.q) (max a y)‖ ≤ _
  rw [doubled_phase_norm,Real.exp_le_exp]
  nlinarith [mul_nonneg k.im_nonneg (sub_nonneg.mpr (le_max_left a y))]

theorem cutoffSource_cont (g : ℝ → ℂ) (hc : Continuous g) (a : ℝ) :
    Continuous (cutoffSource k g a) :=
  ((expPhase_cont _).comp (continuous_const.max continuous_id)).mul hc

theorem complexModulated_cutoff (g : ℝ → ℂ) (a x : ℝ) (h : a ≤ x) :
    complexModulated k g x = expPhase (-(2*Complex.I*k.q)) x * rightTail (cutoffSource k g a) x := by
  unfold complexModulated rightTail
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hay : a ≤ y := h.trans (le_of_lt hy)
  change expPhase (2*Complex.I*k.q) (y-x)*g y = expPhase (-(2*Complex.I*k.q)) x*cutoffSource k g a y
  rw [cutoffSource,max_eq_right hay,← mul_assoc,phase_shift_product]

theorem complexModulated_deriv (g : ℝ → ℂ) (hg : Integrable g) (hc : Continuous g) (x : ℝ) :
    HasDerivAt (complexModulated k g) (-(2*Complex.I*k.q)*complexModulated k g x-g x) x := by
  let a := x-1
  have hax : a < x := by dsimp [a]; linarith
  have ht := rightTail_deriv _ (cutoffSource_integrable k g hg a) (cutoffSource_cont k g hc a) x
  have hh := (expPhase_deriv (-(2*Complex.I*k.q)) x).mul ht
  have he : (fun y => complexModulated k g y) =ᶠ[𝓝 x]
      fun y => expPhase (-(2*Complex.I*k.q)) y * rightTail (cutoffSource k g a) y := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    exact complexModulated_cutoff k g a y hy.le
  have hd := hh.congr_of_eventuallyEq he
  convert hd using 1
  rw [complexModulated_cutoff k g a x hax.le,cutoffSource,max_eq_right hax.le]
  have hp := expPhase_opposite (2*Complex.I*k.q) x
  have hneg : expPhase (-(2*Complex.I*k.q)) x = expPhase (2*Complex.I*k.q) (-x) := by
    unfold expPhase
    push_cast
    congr 1
    ring
  rw [hneg]
  linear_combination g x * hp

theorem complexModulated_cont (g : ℝ → ℂ) (hg : Integrable g) (hc : Continuous g) :
    Continuous (complexModulated k g) :=
  continuous_iff_continuousAt.mpr fun x => (complexModulated_deriv k g hg hc x).continuousAt

theorem complexModulated_integrableOn (g : ℝ → ℂ) (hg : Integrable g) (x : ℝ) :
    IntegrableOn (fun y => expPhase (2*Complex.I*k.q) (y-x)*g y) (Ioi x) := by
  have h0 : IntegrableOn (fun y => expPhase (-(2*Complex.I*k.q)) x * cutoffSource k g x y) (Ioi x) :=
    ((cutoffSource_integrable k g hg x).const_mul (expPhase (-(2*Complex.I*k.q)) x)).integrableOn
  exact h0.congr (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi x))] with y hy
    rw [cutoffSource,max_eq_right (le_of_lt hy),← mul_assoc,phase_shift_product])

theorem complexModulated_norm_le (g : ℝ → ℂ) (hg : Integrable g) (x : ℝ) :
    ‖complexModulated k g x‖ ≤ ∫ y in Ioi x, ‖g y‖ := by
  unfold complexModulated
  calc
    _ ≤ ∫ y in Ioi x, ‖expPhase (2*Complex.I*k.q) (y-x)*g y‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono_ae (complexModulated_integrableOn k g hg x).norm hg.norm.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (doubled_phase_bound k (y-x) (sub_nonneg.mpr hy.le)) (norm_nonneg (g y))

theorem complexModulated_top (g : ℝ → ℂ) (hg : Integrable g) :
    Tendsto (complexModulated k g) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (complexModulated_norm_le k g hg)
  have he : (⋂ x : ℝ, Ioi x) = ∅ := by
    ext y
    simp only [mem_iInter,mem_Ioi,mem_empty_iff_false,iff_false]
    exact fun h => lt_irrefl y (h y)
  have ht := tendsto_setIntegral_of_antitone (f := fun y => ‖g y‖) (μ := volume)
    (s := fun x : ℝ => Ioi x) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi h) ⟨0,hg.norm.integrableOn⟩
  simpa [he] using ht

theorem gap_integral_tails (g : ℝ → ℂ) (hg : Integrable g) (x : ℝ) :
    (∫ y, gapKernel k x y*g y) =
      (Complex.I/2)*(rightTail g x-complexModulated k g x) := by
  have heq : (fun y => gapKernel k x y*g y) = (Ioi x).indicator (fun y => gapKernel k x y*g y) := by
    funext y
    by_cases hy : x < y
    · rw [indicator_of_mem (show y ∈ Ioi x from hy)]
    · rw [indicator_of_not_mem (show y ∉ Ioi x from hy),gapKernel_below k (le_of_not_gt hy),zero_mul]
  rw [heq,integral_indicator measurableSet_Ioi]
  unfold complexModulated rightTail
  rw [← integral_sub hg.integrableOn (complexModulated_integrableOn k g hg x),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change gapKernel k x y*g y = (Complex.I/2)*(g y-expPhase (2*Complex.I*k.q) (y-x)*g y)
  rw [gapKernel_above k (le_of_lt hy)]
  unfold expPhase
  ring

end M15.Jost522.Fredholm.ComplexWave
