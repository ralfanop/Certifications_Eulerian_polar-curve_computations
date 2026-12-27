import M15_V607K_SingularMatching
import M15_V607K_CoefficientIncrements
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Spatial differentiation of the frequency-independent coefficient
sequence. The contour is allowed to depend on the point at which the
spatial derivative is verified, but the coefficient does not. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E]

theorem fixedTaylor_spatial_derivative {F D : ℂ→ℝ→E} {t R ε L : ℝ}
    (hR : 0<R) (hε : 0<ε)
    (hF : ∀ u, Differentiable ℂ (fun w => F w u))
    (hD : Differentiable ℂ (fun w => D w t))
    (hd : ∀ w, ‖w‖=R → ∀ u∈ball t ε, HasDerivAt (F w) (D w u) u)
    (hb : ∀ w, ‖w‖=R → ∀ u∈ball t ε, ‖D w u‖≤L) (m : ℕ) :
    HasDerivAt (fun u => fixedTaylor (fun w => F w u) m)
      (fixedTaylor (fun w => D w t) m) t := by
  let z := circleMap (0:ℂ) R
  let a := fun θ : ℝ => deriv z θ * (z θ)⁻¹ ^ m * (z θ)⁻¹
  let μ := volume.restrict (Ioc 0 (2*Real.pi))
  have hz (θ : ℝ) : ‖z θ‖=R := by simp [z,norm_circleMap_zero,abs_of_pos hR]
  have hza : ∀ θ, z θ≠0 := fun θ h => by have hh := hz θ; rw [h,norm_zero] at hh; exact hR.ne' hh.symm
  have ha : Continuous a := by
    have hz' : Continuous z := continuous_circleMap _ _
    have hi : Continuous (fun θ => (z θ)⁻¹) := hz'.inv₀ hza
    have hdz : Continuous (deriv z) := by
      simp only [z,funext (deriv_circleMap (0:ℂ) R)]
      fun_prop
    exact (hdz.mul (hi.pow m)).mul hi
  have hcontF (u : ℝ) : Continuous (fun θ => a θ • F (z θ) u) :=
    ha.smul ((hF u).continuous.comp (continuous_circleMap _ _))
  have hcontD : Continuous (fun θ => a θ • D (z θ) t) :=
    ha.smul (hD.continuous.comp (continuous_circleMap _ _))
  have hfi : ∀ u, Integrable (fun θ => a θ • F (z θ) u) μ :=
    fun u => (hcontF u).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hai : Integrable (fun θ => ‖a θ‖*L) μ :=
    ((ha.norm.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (ε_pos:=hε) (F:=fun u θ => a θ • F (z θ) u)
    (F':=fun u θ => a θ • D (z θ) u) (bound:=fun θ => ‖a θ‖*L)
    (Eventually.of_forall fun u => (hfi u).aestronglyMeasurable) (hfi t)
    hcontD.aestronglyMeasurable
    (Eventually.of_forall fun θ u hu => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb _ (hz θ) _ hu) (norm_nonneg _))
    hai (Eventually.of_forall fun θ u hu => (hd _ (hz θ) _ hu).const_smul (a θ))
  have he (G : ℂ→E) (hG : Differentiable ℂ G) :
      fixedTaylor G m=(2*Real.pi*I:ℂ)⁻¹ • ∫ θ, a θ • G (z θ) ∂μ := by
    unfold fixedTaylor
    rw [fixedTaylor_radius_independent hG hR,cauchyPowerSeries_apply]
    simp only [sub_zero,one_div,circleIntegral,intervalIntegral.integral_of_le Real.two_pi_pos.le,z,a,μ,mul_smul]
  simpa only [he _ (hF _), he _ hD] using H.2.const_smul ((2*Real.pi*I:ℂ)⁻¹)

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem innerCoefficient_derivative (v : State) (m : ℕ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun u => g.innerCoefficient c v u m) (g.velocityCoefficient c v t m) t := by
  obtain ⟨K,hK,h⟩ := g.innerVelocity_bound c
  let R := 1/(2*(1+t))
  let ε := min (t/2) 1
  have hR : 0<R := by dsimp [R]; positivity
  have hε : 0<ε := lt_min (by positivity) zero_lt_one
  refine fixedTaylor_spatial_derivative (R:=R) (ε:=ε) (L:=K*(Real.exp K*‖v‖)) hR hε
    (fun u => g.innerFrame_entire c v u) (g.innerVelocity_entire c v t)
    (fun w _ u _ => g.innerFrame_hasDerivAt c v w u) ?_ m
  intro w hw u hu
  have hab := mem_ball.mp hu
  rw [Real.dist_eq,abs_lt] at hab
  have h0 : 0≤u := by have he := min_le_left (t/2) 1; dsimp [ε] at hab; linarith
  have hwt : ‖w‖*u≤1 := by
    rw [hw]; dsimp [R]; rw [one_div,mul_comm,← div_eq_mul_inv]
    apply (div_le_one (by positivity)).mpr
    have he := min_le_right (t/2) 1
    dsimp [ε] at hab
    linarith
  refine (h v w u h0 hwt).trans ?_
  apply div_le_self (by positivity)
  nlinarith

theorem velocityCoefficient_odd_zero (v : State) (t : ℝ) {m : ℕ} (hm : Odd m) :
    g.velocityCoefficient c v t m=0 :=
  fixedTaylor_even_odd (g.innerVelocity_entire c v t) (fun w => g.innerVelocity_even c v w t) hm

end M15.Normalized.ComplexGeometry.LogGeometry
