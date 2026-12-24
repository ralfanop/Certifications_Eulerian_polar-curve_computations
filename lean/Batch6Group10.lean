import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500

/- Historical replay, pinned toolchain adaptation: EWRadialTraceIntegral.lean -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace M15.Semantic502Batch6.EWRadialTraceIntegral

-- Proposition ew-spectral-trace, equations ew-v-integral and ew-v-bs.
-- p and q are the first and second proper-distance derivatives of R.
theorem radial_second_mass (p q : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : ∀ x, 0 ≤ q x)
    (h0 : p 0=0) (hLim : Tendsto p atTop (𝓝 1)) :
    IntegrableOn q (Ioi (0:ℝ)) ∧ (∫ x in Ioi (0:ℝ), q x)=1 := by
  have hi := integrableOn_Ioi_deriv_of_nonneg'
    (a := (0:ℝ)) (fun x _ => hp x) (fun x _ => hq x) hLim
  refine ⟨hi,?_⟩
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0:ℝ)) (fun x _ => hp x) hi hLim
  simpa [h0] using he

theorem radial_potential_integrable (a : ℝ) (ha : 0 < a) (R q : ℝ → ℝ)
    (hR : ∀ x, a ≤ R x) (hq : ∀ x, 0 ≤ q x)
    (hRc : Continuous R) (hqc : Continuous q)
    (hi : IntegrableOn q (Ioi (0:ℝ))) :
    IntegrableOn (fun x => q x/R x) (Ioi (0:ℝ)) := by
  have hRp : ∀ x, 0 < R x := fun x => ha.trans_le (hR x)
  have hc : Continuous (fun x => q x/R x) :=
    hqc.div hRc (fun x => (hRp x).ne')
  have hia : Integrable (fun x => q x/a) (volume.restrict (Ioi (0:ℝ))) :=
    hi.div_const a
  apply hia.mono' hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hq x) (hRp x).le)]
  exact div_le_div_of_nonneg_left (hq x) ha (hR x)

theorem radial_potential_trace_identity (a : ℝ) (ha : 0 < a)
    (R p q : ℝ → ℝ)
    (hR : ∀ x, a ≤ R x)
    (hRp : ∀ x, HasDerivAt R (p x) x)
    (hpq : ∀ x, HasDerivAt p (q x) x)
    (hqc : Continuous q) (hq : ∀ x, 0 ≤ q x)
    (hp0 : p 0=0) (hpLim : Tendsto p atTop (𝓝 1))
    (hp01 : ∀ x ≥ 0, 0 ≤ p x ∧ p x ≤ 1)
    (hInv : Tendsto (fun x => (R x)⁻¹) atTop (𝓝 0)) :
    IntegrableOn (fun x => (p x/R x)^2) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), q x/R x) =
      ∫ x in Ioi (0:ℝ), (p x/R x)^2 := by
  have hpos : ∀ x, 0 < R x := fun x => ha.trans_le (hR x)
  have hRc : Continuous R := continuous_iff_continuousAt.mpr
    (fun x => (hRp x).continuousAt)
  have hpc : Continuous p := continuous_iff_continuousAt.mpr
    (fun x => (hpq x).continuousAt)
  have hmass := radial_second_mass p q hpq hq hp0 hpLim
  have hV := radial_potential_integrable a ha R q hR hq hRc hqc hmass.1
  have hder (x : ℝ) : HasDerivAt (fun y => -(R y)⁻¹) (p x/(R x)^2) x := by
    have hd := ((hRp x).inv (hpos x).ne').neg
    convert hd using 1 <;> ring
  have hdom : IntegrableOn (fun x => p x/(R x)^2) (Ioi (0:ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hder x)
      (fun x hx => div_nonneg (hp01 x hx.le).1 (sq_nonneg _))
      (by simpa using hInv.neg)
  have hcont : Continuous (fun x => (p x/R x)^2) :=
    (hpc.div hRc (fun x => (hpos x).ne')).pow 2
  have hsq : IntegrableOn (fun x => (p x/R x)^2) (Ioi (0:ℝ)) := by
    apply hdom.mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hh := hp01 x (le_of_lt hx)
    have hp2 : (p x)^2 ≤ p x := by nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow]
    exact div_le_div_of_nonneg_right hp2 (sq_nonneg _)
  have hlog (x : ℝ) : HasDerivAt (fun y => p y/R y)
      (q x/R x-(p x/R x)^2) x := by
    have hd := (hpq x).div (hRp x) (hpos x).ne'
    convert hd using 1 <;> field_simp [(hpos x).ne'] <;> ring
  have hlim : Tendsto (fun x => p x/R x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hpLim.mul hInv
  have hdint : IntegrableOn (fun x => q x/R x-(p x/R x)^2) (Ioi (0:ℝ)) :=
    hV.sub hsq
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0:ℝ)) (fun x _ => hlog x) hdint hlim
  rw [integral_sub hV hsq] at h
  simp [hp0] at h
  exact ⟨hsq,sub_eq_zero.mp h⟩

end M15.Semantic502Batch6.EWRadialTraceIntegral

/- Historical replay, pinned toolchain adaptation: EWRealScattering.lean -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Batch6.EWRealScattering

theorem jost_product_error (m d w : ℂ) (e f B : ℝ)
    (hm : ‖m-1‖ ≤ e) (hd : ‖d-w‖ ≤ f) (hw : ‖w‖ ≤ B) :
    ‖m*d-w‖ ≤ e*(B+f)+f := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans hm
  have h1 : ‖d‖ ≤ B+f := by
    calc
      ‖d‖ = ‖w+(d-w)‖ := by congr 1; ring
      _ ≤ ‖w‖+‖d-w‖ := norm_add_le _ _
      _ ≤ B+f := add_le_add hw hd
  calc
    ‖m*d-w‖ = ‖(m-1)*d+(d-w)‖ := by congr 1; ring
    _ ≤ ‖(m-1)*d‖+‖d-w‖ := norm_add_le _ _
    _ = ‖m-1‖*‖d‖+‖d-w‖ := by rw [norm_mul]
    _ ≤ e*(B+f)+f := add_le_add
      (mul_le_mul hm h1 (norm_nonneg _) h0) hd

theorem stable_denominator (z w : ℂ) (b e : ℝ)
    (hb : 0 < b) (he : e ≤ b/2) (hw : b ≤ ‖w‖)
    (h : ‖w-z‖ ≤ e) : b/2 ≤ ‖z‖ := by
  have hh : ‖w‖ ≤ ‖z‖+‖w-z‖ := by
    calc
      ‖w‖ = ‖z+(w-z)‖ := by congr 1; ring
      _ ≤ ‖z‖+‖w-z‖ := norm_add_le _ _
  linarith

theorem normalized_transmission_error (z w : ℂ) (b e : ℝ)
    (hb : 0 < b) (he : e ≤ b/2) (hw : b ≤ ‖w‖)
    (h : ‖w-z‖ ≤ e) :
    ‖Complex.I/z-Complex.I/w‖ ≤ 2*e/b^2 := by
  have hz := stable_denominator z w b e hb he hw h
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hz
    linarith
  have hw0 : w ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hw
    linarith
  have he0 : 0 ≤ e := (norm_nonneg _).trans h
  have hd : b/2*b ≤ ‖z‖*‖w‖ :=
    mul_le_mul hz hw (by positivity) (norm_nonneg _)
  have heq : Complex.I/z-Complex.I/w=Complex.I*(w-z)/(z*w) := by
    field_simp [hz0,hw0] <;> ring
  rw [heq, norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul]
  calc
    ‖w-z‖/(‖z‖*‖w‖) ≤ e/(‖z‖*‖w‖) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ ≤ e/(b/2*b) := div_le_div_of_nonneg_left he0 (by positivity) hd
    _ = 2*e/b^2 := by ring

end M15.Semantic502Batch6.EWRealScattering


#print axioms M15.Semantic502Batch6.EWRadialTraceIntegral.radial_second_mass
#print axioms M15.Semantic502Batch6.EWRadialTraceIntegral.radial_potential_integrable
#print axioms M15.Semantic502Batch6.EWRadialTraceIntegral.radial_potential_trace_identity
#print axioms M15.Semantic502Batch6.EWRealScattering.jost_product_error
#print axioms M15.Semantic502Batch6.EWRealScattering.stable_denominator
#print axioms M15.Semantic502Batch6.EWRealScattering.normalized_transmission_error

noncomputable section
namespace M15.Semantic502Batch6.Direct10

theorem elastic_amplitude_bound (a w D omega t : ℝ)
    (ha : 0 < a) (hw : 0 ≤ w) (hD : 0 < D) (ho : 0 < omega) :
    |2*w*D/(a*omega)*Real.sin (omega*t)|/D ≤ 2*w/(a*omega) := by
  have hA : 0 ≤ 2*w*D/(a*omega) := by positivity
  rw [abs_mul, abs_of_nonneg hA]
  apply (div_le_iff₀ hD).2
  have hx := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (omega*t)) hA
  have he : 2*w/(a*omega)*D = 2*w*D/(a*omega) := by ring
  rw [he]
  simpa using hx
theorem elastic_amplitude_attained (a w D omega : ℝ)
    (ha : 0 < a) (hw : 0 ≤ w) (hD : 0 < D) (ho : 0 < omega) :
    ∃ t : ℝ, 0 ≤ t ∧ |2*w*D/(a*omega)*Real.sin (omega*t)|/D = 2*w/(a*omega) := by
  refine ⟨Real.pi/(2*omega), by positivity, ?_⟩
  have ht : omega*(Real.pi/(2*omega)) = Real.pi/2 := by field_simp [ho.ne'] <;> ring
  rw [ht,Real.sin_pi_div_two,mul_one,abs_of_nonneg (by positivity)]
  field_simp [hD.ne',ha.ne',ho.ne'] <;> ring
theorem elastic_energy (mu a w D omega t : ℝ) (ha : a ≠ 0) (ho : omega ≠ 0) :
    mu/2*((2*w*D/a*Real.cos (omega*t))^2+
      omega^2*(2*w*D/(a*omega)*Real.sin (omega*t))^2)=2*mu*w^2*D^2/a^2 := by
  have h := Real.sin_sq_add_cos_sq (omega*t)
  calc
    _ = (2*mu*w^2*D^2/a^2)*(Real.sin (omega*t)^2+Real.cos (omega*t)^2) := by
      field_simp [ha,ho] <;> ring_nf <;>
        linear_combination (4*mu*w^2*D^2*omega^2*a^4)*h
    _ = _ := by rw [h,mul_one]
theorem elastic_speed_sufficient (a w omega eps : ℝ) (ha : 0 < a) (ho : 0 < omega)
    (he : 0 ≤ eps) (h : w ≤ a*omega/2*Real.log (1+eps)) :
    Real.exp (2*w/(a*omega))-1 ≤ eps := by
  have hpos : 0 < a*omega := mul_pos ha ho
  have hh : 2*w/(a*omega) ≤ Real.log (1+eps) := by
    apply (div_le_iff₀ hpos).2
    linarith
  have hx := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (by linarith : 0 < 1+eps)] at hx
  linarith
theorem elastic_impulse_speed (a w omega eps : ℝ) (ha : 0 < a) (ho : 0 < omega) :
    2*w/(a*omega) ≤ eps ↔ w ≤ a*omega*eps/2 := by
  rw [div_le_iff₀ (mul_pos ha ho)]
  constructor <;> intro h <;> linarith

end M15.Semantic502Batch6.Direct10
#print axioms M15.Semantic502Batch6.Direct10.elastic_amplitude_bound
#print axioms M15.Semantic502Batch6.Direct10.elastic_amplitude_attained
#print axioms M15.Semantic502Batch6.Direct10.elastic_energy
#print axioms M15.Semantic502Batch6.Direct10.elastic_speed_sufficient
#print axioms M15.Semantic502Batch6.Direct10.elastic_impulse_speed
