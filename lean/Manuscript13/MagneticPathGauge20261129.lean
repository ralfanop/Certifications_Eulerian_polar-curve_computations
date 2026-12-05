import Mathlib
import Manuscript13.MellinPlancherelMultiplier20261124

/-! Actual path integration of an exact real gauge potential on the
line, its complex phase, and closed graph transport by an actual L²
unitary multiplier. This is not yet the arbitrary manifold holonomy
or differential-domain identification. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.MagneticPathGauge20261129
noncomputable section
open Manuscript13.MellinPlancherelMultiplier20261124 (H mulOperator mulOperator_ae mulOperator_norm_le)

def lineIntegral (χ γ : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, deriv χ (γ t) * deriv γ t

theorem exact_line_integral (χ γ : ℝ → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) :
    lineIntegral χ γ = χ (γ 1) - χ (γ 0) := by
  unfold lineIntegral
  have hd (t : ℝ) : HasDerivAt (χ ∘ γ) (deriv χ (γ t) * deriv γ t) t :=
    ((hχ.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp t
      ((hγ.differentiable (by norm_num)).differentiableAt.hasDerivAt)
  have hc : Continuous (fun t => deriv χ (γ t) * deriv γ t) :=
    ((hχ.continuous_deriv (by norm_num)).comp hγ.continuous).mul
      (hγ.continuous_deriv (by norm_num))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)

theorem exact_loop_zero (χ γ : ℝ → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) (hl : γ 1 = γ 0) :
    lineIntegral χ γ = 0 := by
  rw [exact_line_integral χ γ hχ hγ,hl,sub_self]

def phase (χ : ℝ → ℝ) (q t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((q*χ t : ℝ) : ℂ))

theorem phase_norm (χ : ℝ → ℝ) (q t : ℝ) : ‖phase χ q t‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

theorem phase_comp (χ : ℝ → ℝ) (p q t : ℝ) :
    phase χ (p+q) t = phase χ p t * phase χ q t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_zero (χ : ℝ → ℝ) (t : ℝ) : phase χ 0 t = 1 := by simp [phase]

theorem phase_path (χ γ : ℝ → ℝ) (q : ℝ)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) :
    Complex.exp (Complex.I * ((q*lineIntegral χ γ : ℝ) : ℂ)) *
      phase χ q (γ 0) = phase χ q (γ 1) := by
  rw [exact_line_integral χ γ hχ hγ]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_deriv (χ : ℝ → ℝ) (q t : ℝ) (hχ : DifferentiableAt ℝ χ t) :
    HasDerivAt (phase χ q) ((Complex.I * ((q*deriv χ t : ℝ) : ℂ)) * phase χ q t) t := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hχ.hasDerivAt.const_mul q)
  have hd := hc.const_mul Complex.I
  convert hd.cexp using 1 <;> first | (funext x; simp [phase,Complex.ofRealCLM_apply] <;> ring) | (simp [phase,Complex.ofRealCLM_apply,mul_comm] <;> ring)

def gauge (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ) : H volume →L[ℂ] H volume :=
  mulOperator (phase χ q) (by unfold phase; fun_prop) 1 zero_le_one
    (Eventually.of_forall (fun t => (phase_norm χ q t).le))

theorem gauge_ae (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ) (f : H volume) :
    (fun t => gauge χ hχ q f t) =ᵐ[volume] (fun t => phase χ q t * f t) :=
  mulOperator_ae _ _ _ _ _ f

theorem gauge_add (χ : ℝ → ℝ) (hχ : Continuous χ) (p q : ℝ) (f : H volume) :
    gauge χ hχ (p+q) f = gauge χ hχ p (gauge χ hχ q f) := by
  apply Lp.ext
  filter_upwards [gauge_ae χ hχ (p+q) f,gauge_ae χ hχ p (gauge χ hχ q f),
    gauge_ae χ hχ q f] with t h1 h2 h3
  rw [h1,h2,h3,phase_comp,mul_assoc]

theorem gauge_zero (χ : ℝ → ℝ) (hχ : Continuous χ) (f : H volume) :
    gauge χ hχ 0 f = f := by
  apply Lp.ext
  filter_upwards [gauge_ae χ hχ 0 f] with t ht
  rw [ht,phase_zero,one_mul]

theorem gauge_inverse (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ) (f : H volume) :
    gauge χ hχ (-q) (gauge χ hχ q f) = f := by
  rw [← gauge_add,neg_add_cancel,gauge_zero]

theorem gauge_contraction (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ) :
    ‖gauge χ hχ q‖ ≤ 1 := mulOperator_norm_le _ _ _ _ _

theorem gauge_isometry (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ) (f : H volume) :
    ‖gauge χ hχ q f‖ = ‖f‖ := by
  have hb (p : ℝ) (g : H volume) : ‖gauge χ hχ p g‖ ≤ ‖g‖ := by
    calc
      _ ≤ ‖gauge χ hχ p‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (gauge_contraction χ hχ p) (norm_nonneg g)
  apply le_antisymm (hb q f)
  simpa only [gauge_inverse] using hb (-q) (gauge χ hχ q f)

def gaugeUnitary (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ) : H volume ≃ₗᵢ[ℂ] H volume where
  toLinearEquiv :=
    { toLinearMap := (gauge χ hχ q).toLinearMap
      invFun := gauge χ hχ (-q)
      left_inv := gauge_inverse χ hχ q
      right_inv := by
        intro f
        simpa using gauge_inverse χ hχ (-q) f }
  norm_map' := gauge_isometry χ hχ q

/-- Actual transported graph of an operator on complex L², including
unbounded closed operators described by their graph. -/
def gaugeGraph (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ)
    (G : Set (H volume × H volume)) : Set (H volume × H volume) :=
  (fun z => (gaugeUnitary χ hχ (-q) z.1,gaugeUnitary χ hχ (-q) z.2)) ⁻¹' G

theorem gaugeGraph_closed (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ)
    (G : Set (H volume × H volume)) (hG : IsClosed G) :
    IsClosed (gaugeGraph χ hχ q G) := by
  apply hG.preimage
  exact ((gaugeUnitary χ hχ (-q)).continuous.comp continuous_fst).prodMk
    ((gaugeUnitary χ hχ (-q)).continuous.comp continuous_snd)

theorem gaugeGraph_transport (χ : ℝ → ℝ) (hχ : Continuous χ) (q : ℝ)
    (G : Set (H volume × H volume)) (f g : H volume) :
    (gauge χ hχ q f,gauge χ hχ q g) ∈ gaugeGraph χ hχ q G ↔ (f,g) ∈ G := by
  change (gauge χ hχ (-q) (gauge χ hχ q f),
    gauge χ hχ (-q) (gauge χ hχ q g)) ∈ G ↔ _
  rw [gauge_inverse,gauge_inverse]

end
end Manuscript13.MagneticPathGauge20261129
#print axioms Manuscript13.MagneticPathGauge20261129.lineIntegral
#print axioms Manuscript13.MagneticPathGauge20261129.exact_line_integral
#print axioms Manuscript13.MagneticPathGauge20261129.exact_loop_zero
#print axioms Manuscript13.MagneticPathGauge20261129.phase
#print axioms Manuscript13.MagneticPathGauge20261129.phase_norm
#print axioms Manuscript13.MagneticPathGauge20261129.phase_comp
#print axioms Manuscript13.MagneticPathGauge20261129.phase_zero
#print axioms Manuscript13.MagneticPathGauge20261129.phase_path
#print axioms Manuscript13.MagneticPathGauge20261129.phase_deriv
#print axioms Manuscript13.MagneticPathGauge20261129.gauge
#print axioms Manuscript13.MagneticPathGauge20261129.gauge_ae
#print axioms Manuscript13.MagneticPathGauge20261129.gauge_add
#print axioms Manuscript13.MagneticPathGauge20261129.gauge_zero
#print axioms Manuscript13.MagneticPathGauge20261129.gauge_inverse
#print axioms Manuscript13.MagneticPathGauge20261129.gauge_contraction
#print axioms Manuscript13.MagneticPathGauge20261129.gauge_isometry
#print axioms Manuscript13.MagneticPathGauge20261129.gaugeUnitary
#print axioms Manuscript13.MagneticPathGauge20261129.gaugeGraph
#print axioms Manuscript13.MagneticPathGauge20261129.gaugeGraph_closed
#print axioms Manuscript13.MagneticPathGauge20261129.gaugeGraph_transport
