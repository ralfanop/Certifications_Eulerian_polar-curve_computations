import M15_V607E_ActualVolterraMomentum
import M15_V607E_QuadraticVolterra

/-! The actual nonlinear equation obtained from the outgoing Jost
solution by its logarithmic derivative, with its true contour Jacobian.
First the finite Volterra identity is proved; then the boundary term at
infinity is shown to vanish without any formal series manipulation. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry.RayData
open M15.GeneralContour
variable {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

def riccati : ℝ → ℂ := fun t => d.modTail t/d.normalizedJost t

theorem riccati_nonzero_tail :
    ∃ X : ℝ, d.R < X ∧ ∀ t ≥ X, d.normalizedJost t ≠ 0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (d.normalizedJost_tendsto.eventually_ne one_ne_zero)
  exact ⟨max T (d.R+1), (by linarith [le_max_right T (d.R+1)]),
    fun t ht => hT t ((le_max_left _ _).trans ht)⟩

theorem riccati_deriv {t : ℝ} (ht : d.R < t) (hf : d.normalizedJost t ≠ 0) :
    HasDerivAt d.riccati
      (-(2*I*q)*d.jac t*d.riccati t-d.weight t+d.jac t*d.riccati t^2) t := by
  have hh := (d.modTail_deriv ht).div (d.normalizedJost_deriv ht) hf
  apply hh.congr_deriv
  have hj : d.jac t=Jplus k n (shifted y t) := by simp [jac,rayJac,max_eq_right ht.le]
  have hs : d.source t=d.weight t*d.normalizedJost t := by
    rw [d.source_value ht,d.weight_exact ht.le]
  rw [hs,← hj]
  unfold riccati
  field_simp [hf]
  <;> ring

def riccatiPhase (x t : ℝ) : ℂ :=
  Complex.exp (2*I*q*(d.coordinate t-d.coordinate x))

theorem riccatiPhase_cont (x : ℝ) : Continuous (d.riccatiPhase x) :=
  (continuous_const.mul (d.coordinate_cont.sub continuous_const)).cexp

theorem riccatiPhase_bound (x t : ℝ) (ht : x ≤ t) : ‖d.riccatiPhase x t‖ ≤ 1 :=
  exp_projected_bound q _ (d.coordinate_order x t ht)

theorem riccatiPhase_deriv (x : ℝ) {t : ℝ} (ht : d.R < t) :
    HasDerivAt (d.riccatiPhase x) (2*I*q*d.jac t*d.riccatiPhase x t) t := by
  have h := (((d.coordinate_deriv ht).sub_const (d.coordinate x)).const_mul (2*I*q)).cexp
  convert h using 1
  simp [riccatiPhase,jac,rayJac,max_eq_right ht.le,mul_comm,mul_left_comm,mul_assoc]

/-- The exact Riccati Volterra identity over a finite, actual ray
segment. The nonlinear term is quadratic in the logarithmic derivative. -/
theorem riccati_finite_volterra {x T : ℝ} (hx : d.R < x) (hT : x ≤ T)
    (hzero : ∀ t ≥ x, d.normalizedJost t ≠ 0) :
    d.riccati x = d.riccatiPhase x T*d.riccati T+
      ∫ t in x..T, d.riccatiPhase x t*(d.weight t-d.jac t*d.riccati t^2) := by
  have hJ : Continuous d.jac :=
    rayJac_cont k n y d.R (fun _ hz => d.ray_outer hz)
  have hF : ContinuousOn d.normalizedJost (Icc x T) :=
    fun t ht => (d.normalizedJost_contAt (hx.trans_le ht.1)).continuousWithinAt
  have hR : ContinuousOn d.riccati (Icc x T) :=
    d.modTail_cont.continuousOn.div hF (fun _ ht => hzero _ ht.1)
  have hc : ContinuousOn (fun t => d.riccatiPhase x t*(d.weight t-d.jac t*d.riccati t^2))
      (Icc x T) :=
    (d.riccatiPhase_cont x).continuousOn.mul (d.weight_cont.continuousOn.sub (hJ.continuousOn.mul (hR.pow 2)))
  have hder (t : ℝ) (ht : t ∈ [[x,T]]) :
      HasDerivAt (fun t => -(d.riccatiPhase x t*d.riccati t))
      (d.riccatiPhase x t*(d.weight t-d.jac t*d.riccati t^2)) t := by
    rw [uIcc_of_le hT] at ht
    have h := ((d.riccatiPhase_deriv x (hx.trans_le ht.1)).mul
      (d.riccati_deriv (hx.trans_le ht.1) (hzero t ht.1))).neg
    apply h.congr_deriv
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable_of_Icc hT)
  rw [show d.riccatiPhase x x=1 by simp [riccatiPhase],one_mul] at hh
  rw [hh]
  ring

theorem modTail_tendsto_zero : Tendsto d.modTail atTop (𝓝 0) := by
  have he : (⋂ t : ℝ, Ioi t) = (∅ : Set ℝ) := by
    ext u
    simp only [mem_iInter,mem_Ioi,mem_empty_iff_false,iff_false]
    exact fun h => lt_irrefl u (h u)
  have hh := tendsto_setIntegral_of_antitone (f:=fun u => ‖d.source u‖) (μ:=volume)
    (s:=fun t : ℝ => Ioi t) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi h) ⟨0,d.source_integrable.norm.integrableOn⟩
  simp only [he,Measure.restrict_empty,integral_zero_measure] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [] with t
  rw [d.modTail_integral]
  have hi : IntegrableOn (fun u => d.riccatiPhase t u*d.source u) (Ioi t) := by
    have hi := (d.modSource_integrable.const_mul (d.inversePhase t)).integrableOn (s:=Ioi t)
    apply hi.congr
    filter_upwards [] with u
    unfold modSource inversePhase sourcePhase riccatiPhase
    rw [← mul_assoc,← Complex.exp_add]
    congr 2
    ring
  calc
    _ ≤ ∫ u in Ioi t, ‖d.riccatiPhase t u*d.source u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi t, ‖d.source u‖ := by
      apply integral_mono_ae hi.norm d.source_integrable.norm.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (d.riccatiPhase_bound t u hu.le) (norm_nonneg _)).trans_eq (one_mul _)

theorem riccati_tendsto_zero : Tendsto d.riccati atTop (𝓝 0) := by
  simpa [riccati] using (d.modTail_tendsto_zero.div d.normalizedJost_tendsto one_ne_zero)

theorem riccati_boundary_zero (x : ℝ) :
    Tendsto (fun T => d.riccatiPhase x T*d.riccati T) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (tendsto_zero_iff_norm_tendsto_zero.mp d.riccati_tendsto_zero)
  filter_upwards [eventually_ge_atTop x] with t ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (d.riccatiPhase_bound x t ht) (norm_nonneg _)).trans_eq (one_mul _)

/-- The improper nonlinear Volterra equation, with no residual
boundary term at infinity. Absolute integrability of the quadratic
term at a specified radial/log scale is a separate obligation. -/
theorem riccati_improper_volterra {x : ℝ} (hx : d.R < x)
    (hzero : ∀ t ≥ x, d.normalizedJost t ≠ 0) :
    Tendsto (fun T => ∫ t in x..T, d.riccatiPhase x t*
      (d.weight t-d.jac t*d.riccati t^2)) atTop (𝓝 (d.riccati x)) := by
  have hh := (tendsto_const_nhds (x:=d.riccati x)).sub (d.riccati_boundary_zero x)
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop x] with T hT
  have hh := d.riccati_finite_volterra hx hT hzero
  linear_combination hh

end M15.Normalized.ComplexGeometry.RayData
