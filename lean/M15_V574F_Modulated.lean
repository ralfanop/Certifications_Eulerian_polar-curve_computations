import M15_V574E_Entire
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The complex outgoing kernel after the exponential gauge is bounded,
but the gauge itself need not be a bounded similarity on weighted L².
We instead identify all the cyclic diagonals pointwise. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave

variable (k : UpperWave)

def gauge (x : ℝ) : ℂ := Complex.exp ((Complex.I*k.q)*(x:ℂ))
theorem gauge_ne (x : ℝ) : gauge k x ≠ 0 := Complex.exp_ne_zero _

def modGreen (x y : ℝ) : ℂ := (Complex.I/2)*Complex.exp ((2*Complex.I*k.q)*((max (y-x) 0:ℝ):ℂ))

theorem modGreen_diag (x : ℝ) : modGreen k x x = Complex.I/2 := by simp [modGreen]
theorem modGreen_rank_gap (x y : ℝ) : modGreen k x y = Complex.I/2-gapKernel k x y := by
  unfold modGreen gapKernel; ring

theorem modGreen_norm (x y : ℝ) : ‖modGreen k x y‖ ≤ 1/2 := by
  rw [modGreen,norm_mul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
  change 1/2*‖expPhase (2*Complex.I*k.q) (max (y-x) 0)‖ ≤ 1/2
  rw [doubled_phase_norm]
  have h : Real.exp (-2*k.q.im*max (y-x) 0) ≤ 1 := Real.exp_le_one_iff.mpr (by
    nlinarith [mul_nonneg k.im_nonneg (le_max_right (y-x) 0)])
  linarith

theorem modGreen_gauge (x y : ℝ) :
    modGreen k x y = (gauge k x)⁻¹*freeGreen k x y*gauge k y := by
  unfold modGreen gauge freeGreen waveKernel
  rw [← Complex.exp_neg]
  have he : -(Complex.I*k.q*(x:ℂ)) + Complex.I*k.q*((|x-y|:ℝ):ℂ) + Complex.I*k.q*(y:ℂ) =
      (2*Complex.I*k.q)*((max (y-x) 0:ℝ):ℂ) := by
    by_cases h : x ≤ y
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      push_cast; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
      push_cast; ring
  rw [← he,Complex.exp_add,Complex.exp_add]
  ring

def modKernel (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) : BoundedKernel where
  k x y := modGreen k x y*U y
  measurable_k := (show Continuous (fun p : ℝ × ℝ => modGreen k p.1 p.2*U p.2) by
    unfold modGreen; fun_prop).stronglyMeasurable
  bound := C/2
  bound_nonneg := by linarith [norm_nonneg (U 0),hC 0]
  norm_le x y := by
    rw [norm_mul]
    have h := mul_le_mul (modGreen_norm k x y) (hC y) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
    linarith

def volKernel (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C) : BoundedKernel where
  k x y := gapKernel k x y*U y
  measurable_k := ((gapKernel_cont k).mul (hU.comp continuous_snd)).stronglyMeasurable
  bound := C
  bound_nonneg := (norm_nonneg (U 0)).trans (hC 0)
  norm_le x y := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (gapKernel_norm k x y) (hC y) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem cyclic_gauge_power (K L : BoundedKernel) (φ : ℝ → ℂ) (hφ : ∀ x, φ x ≠ 0)
    (h : ∀ x y, L.k x y = (φ x)⁻¹*K.k x y*φ y) (n : ℕ) (x y : ℝ) :
    (L.positivePower ν n).k x y = (φ x)⁻¹*(K.positivePower ν n).k x y*φ y := by
  induction n generalizing x y with
  | zero => exact h x y
  | succ n ih =>
    change (∫ z, (L.positivePower ν n).k x z*L.k z y ∂ν) =
      (φ x)⁻¹*(∫ z, (K.positivePower ν n).k x z*K.k z y ∂ν)*φ y
    rw [← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [ih,h]
      field_simp [hφ x,hφ z]
      ring

theorem cyclic_gauge_diagonal (K L : BoundedKernel) (φ : ℝ → ℂ) (hφ : ∀ x, φ x ≠ 0)
    (h : ∀ x y, L.k x y = (φ x)⁻¹*K.k x y*φ y) (n : ℕ) (x : ℝ) :
    (L.positivePower ν n).k x x = (K.positivePower ν n).k x x := by
  rw [cyclic_gauge_power ν K L φ hφ h]
  field_simp [hφ x]

theorem vol_power_support (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
    (n : ℕ) (x y : ℝ) (h : y ≤ x) :
    ((volKernel k U hU C hC).positivePower ν n).k x y = 0 := by
  induction n generalizing x y with
  | zero => change gapKernel k x y*U y = 0; rw [gapKernel_below k h,zero_mul]
  | succ n ih =>
    change (∫ z, ((volKernel k U hU C hC).positivePower ν n).k x z*
      (gapKernel k z y*U y) ∂ν) = 0
    rw [← integral_zero ℝ ℂ (μ := ν)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      by_cases hz : z ≤ x
      · rw [ih x z hz,zero_mul]
      · rw [gapKernel_below k (h.trans (le_of_not_ge hz)),zero_mul,mul_zero]

theorem vol_power_diag (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)
    (n : ℕ) (x : ℝ) : ((volKernel k U hU C hC).positivePower ν n).k x x = 0 :=
  vol_power_support k ν U hU C hC n x x le_rfl

end M15.Jost522.Fredholm.ComplexWave
