import SpecialImaginaryPoint.Section74MagneticHeat
import SpecialImaginaryPoint.M14MagneticFormClosure

/-! M14.125 Eq. (197): actual product oscillator spectral sum and
the uniform second scalar inequality. The magnetic operator trace
comparison is not established by these statements. -/
set_option maxHeartbeats 4000000

noncomputable section
namespace Manuscript14.MagneticUniformTrace
open Manuscript14.MagneticHeat

theorem oscillator_double_sum (x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, ∑' m : ℕ, weight x n * weight x m) =
      1/(4*(Real.sinh x)^2) := by
  simp_rw [tsum_mul_left, odd_heat_tsum x hx]
  rw [tsum_mul_right, odd_heat_tsum x hx]
  unfold heat
  have hs := (Real.sinh_pos_iff.mpr hx).ne'
  field_simp [hs] <;> ring

theorem oscillator_uniform_scalar (t k h b : ℝ)
    (ht : 0 < t) (hk : 0 < k) (hh : h ≤ 1/2) :
    Real.exp (t*b)/(4*(Real.sinh (t*Real.sqrt ((1-h)*k)))^2) ≤
      Real.exp (t*b)/(4*(Real.sinh (t*Real.sqrt (k/2)))^2) := by
  have hrad : k/2 ≤ (1-h)*k := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hk.le]
  have hx : 0 < t*Real.sqrt (k/2) := by positivity
  have hle : t*Real.sqrt (k/2) ≤ t*Real.sqrt ((1-h)*k) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) ht.le
  have hs : 0 < Real.sinh (t*Real.sqrt (k/2)) := Real.sinh_pos_iff.mpr hx
  have hsle : Real.sinh (t*Real.sqrt (k/2)) ≤
      Real.sinh (t*Real.sqrt ((1-h)*k)) := by
    rw [Real.sinh_eq, Real.sinh_eq]
    have hplus := Real.exp_le_exp.mpr hle
    have hminus := Real.exp_le_exp.mpr (neg_le_neg hle)
    linarith
  have hd : 4*(Real.sinh (t*Real.sqrt (k/2)))^2 ≤
      4*(Real.sinh (t*Real.sqrt ((1-h)*k)))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsle)
      (show 0 ≤ Real.sinh (t*Real.sqrt ((1-h)*k)) + Real.sinh (t*Real.sqrt (k/2)) by linarith)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hd

theorem oscillator_shifted_uniform (t k h b : ℝ)
    (ht : 0 < t) (hk : 0 < k) (hh : h ≤ 1/2) :
    Real.exp (t*b) *
      (∑' n : ℕ, ∑' m : ℕ,
        weight (t*Real.sqrt ((1-h)*k)) n *
          weight (t*Real.sqrt ((1-h)*k)) m) ≤
      Real.exp (t*b)/(4*(Real.sinh (t*Real.sqrt (k/2)))^2) := by
  have hpos : 0 < (1-h)*k := mul_pos (by linarith) hk
  rw [oscillator_double_sum _ (mul_pos ht (Real.sqrt_pos.2 hpos))]
  rw [mul_one_div]
  exact oscillator_uniform_scalar t k h b ht hk hh

#print axioms Manuscript14.MagneticUniformTrace.oscillator_double_sum
#print axioms Manuscript14.MagneticUniformTrace.oscillator_uniform_scalar
#print axioms Manuscript14.MagneticUniformTrace.oscillator_shifted_uniform

open MeasureTheory
open scoped InnerProductSpace
open Manuscript14.MagneticCovariantPDE Manuscript14.MagneticFormClosure

def magneticField (a1 a2 : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ a2 x e1 - fderiv ℝ a1 x e2

def kineticDensity (h : ℝ) (a1 a2 : Plane → ℝ) (f : Field) (x : Plane) : ℝ :=
  ‖mag h e1 a1 f x‖^2 + ‖mag h e2 a2 f x‖^2

theorem mag_contDiff_one (h : ℝ) (v : Plane) (a : Plane → ℝ) (f : Field)
    (ha : ContDiff ℝ 1 a) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (mag h v a f) := by
  unfold mag momentum
  exact (contDiff_const.mul (partial_contDiff v f hf)).sub
    ((Complex.ofRealCLM.contDiff.comp ha).mul (hf.of_le (by norm_num)))

theorem real_directional_cast (a : Plane → ℝ) (v : Plane) (x : Plane)
    (ha : DifferentiableAt ℝ a x) :
    directional v (fun y => (a y:ℂ)) x = (fderiv ℝ a x v : ℂ) := by
  unfold directional
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ a) x v = _
  rw [hd.fderiv]
  rfl

theorem mag_commutator_real (h : ℝ) (a1 a2 : Plane → ℝ) (f : Field)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2) (hf : ContDiff ℝ 2 f)
    (x : Plane) :
    mag h e1 a1 (mag h e2 a2 f) x-mag h e2 a2 (mag h e1 a1 f) x =
      Complex.I*(h:ℂ)*(magneticField a1 a2 x:ℂ)*f x := by
  have hh := real_momentum_commutator h a1 a2 f ha1 ha2 hf x
  dsimp only at hh
  unfold mag
  rw [hh,real_directional_cast a2 e1 x (ha2.differentiable one_ne_zero x),
    real_directional_cast a1 e2 x (ha1.differentiable one_ne_zero x)]
  simp [magneticField]

/-- This is the exact integrated commutator on the genuine smooth
compactly supported magnetic core. -/
theorem integrated_mag_commutator (h : ℝ) (a1 a2 : Plane → ℝ) (f : Field)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (∫ x, star (mag h e1 a1 f x)*mag h e2 a2 f x)-
      (∫ x, star (mag h e2 a2 f x)*mag h e1 a1 f x) =
        ∫ x, Complex.I*(h:ℂ)*(magneticField a1 a2 x:ℂ)*((‖f x‖^2:ℝ):ℂ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let g1 := mag h e1 a1 f
  let g2 := mag h e2 a2 f
  have hg1 := mag_contDiff_one h e1 a1 f ha1 hf
  have hg2 := mag_contDiff_one h e2 a2 f ha2 hf
  have hc1 := mag_support h e1 a1 f hc
  have hc2 := mag_support h e2 a2 f hc
  rw [magnetic_formal_adjoint h e1 (Or.inl rfl) a1 ha1.continuous f g2 hf1 hg2 hc hc2,
    magnetic_formal_adjoint h e2 (Or.inr rfl) a2 ha2.continuous f g1 hf1 hg1 hc hc1]
  have hi : Integrable (fun x => star (f x)*mag h e1 a1 g2 x) volume :=
    ((continuous_star.comp hf.continuous).mul
      (mag_cont h e1 a1 g2 ha1.continuous hg2)).integrable_of_hasCompactSupport
      ((mag_support h e1 a1 g2 hc2).mul_left)
  have hj : Integrable (fun x => star (f x)*mag h e2 a2 g1 x) volume :=
    ((continuous_star.comp hf.continuous).mul
      (mag_cont h e2 a2 g1 ha2.continuous hg1)).integrable_of_hasCompactSupport
      ((mag_support h e2 a2 g1 hc1).mul_left)
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← mul_sub]
  change star (f x)*(mag h e1 a1 (mag h e2 a2 f) x-
    mag h e2 a2 (mag h e1 a1 f) x) = _
  rw [mag_commutator_real h a1 a2 f ha1 ha2 hf x]
  have hnorm : star (f x)*f x = ((‖f x‖^2:ℝ):ℂ) := by
    simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.conj_mul' (f x)
  rw [← hnorm]
  ring

theorem norm_sq_covariant_sum (a b : ℂ) :
    ‖a+Complex.I*b‖^2=‖a‖^2+‖b‖^2-(star a*b-star b*a).im := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.sub_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem magneticField_continuous (a1 a2 : Plane → ℝ)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2) :
    Continuous (magneticField a1 a2) := by
  unfold magneticField
  exact ((ha2.continuous_fderiv (by norm_num)).clm_apply continuous_const).sub
    ((ha1.continuous_fderiv (by norm_num)).clm_apply continuous_const)

set_option maxHeartbeats 20000000 in
theorem core_field_energy_lower (h : ℝ) (a1 a2 : Plane → ℝ) (f : Field)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    h*(∫ x, magneticField a1 a2 x*‖f x‖^2) ≤ ∫ x, kineticDensity h a1 a2 f x := by
  let g1 := mag h e1 a1 f
  let g2 := mag h e2 a2 f
  let c : Plane → ℂ := fun x => star (g1 x)*g2 x
  let d : Plane → ℂ := fun x => star (g2 x)*g1 x
  let w : Plane → ℝ := fun x => magneticField a1 a2 x*‖f x‖^2
  have hg1 := mag_contDiff_one h e1 a1 f ha1 hf
  have hg2 := mag_contDiff_one h e2 a2 f ha2 hf
  have hc1 := mag_support h e1 a1 f hc
  have hc2 := mag_support h e2 a2 f hc
  have hi : Integrable c volume := ((continuous_star.comp hg1.continuous).mul
    hg2.continuous).integrable_of_hasCompactSupport hc2.mul_left
  have hj : Integrable d volume := ((continuous_star.comp hg2.continuous).mul
    hg1.continuous).integrable_of_hasCompactSupport hc1.mul_left
  have hw : Integrable w volume := ((magneticField_continuous a1 a2 ha1 ha2).mul
    (hf.continuous.norm.pow 2)).integrable_of_hasCompactSupport
    ((hc.comp_left (g:=fun y : ℂ => ‖y‖^2) (by simp)).mul_left)
  have hi1 : Integrable (fun x : Plane => ‖g1 x‖^2) volume := by
    have hcont : Continuous (fun x : Plane => ‖g1 x‖^2) :=
      hg1.continuous.norm.pow 2
    have hs : HasCompactSupport (fun x : Plane => ‖g1 x‖^2) :=
      hc1.comp_left (g:=fun y : ℂ => ‖y‖^2) (by simp)
    exact hcont.integrable_of_hasCompactSupport hs
  have hi2 : Integrable (fun x : Plane => ‖g2 x‖^2) volume := by
    have hcont : Continuous (fun x : Plane => ‖g2 x‖^2) :=
      hg2.continuous.norm.pow 2
    have hs : HasCompactSupport (fun x : Plane => ‖g2 x‖^2) :=
      hc2.comp_left (g:=fun y : ℂ => ‖y‖^2) (by simp)
    exact hcont.integrable_of_hasCompactSupport hs
  have hkin : Integrable (kineticDensity h a1 a2 f) volume := by
    change Integrable (fun x : Plane => ‖g1 x‖^2 + ‖g2 x‖^2) volume
    exact hi1.add hi2
  have hcomm := integrated_mag_commutator h a1 a2 f ha1 ha2 hf hc
  change (∫ x,c x)-(∫ x,d x)=_ at hcomm
  rw [← integral_sub hi hj] at hcomm
  have hrhs : (fun x : Plane => Complex.I*(h:ℂ)*(magneticField a1 a2 x:ℂ)*
      ((‖f x‖^2:ℝ):ℂ)) = fun x => Complex.I*(h:ℂ)*Complex.ofReal (w x) := by
    funext x
    simp [w]
    ring
  rw [hrhs,integral_const_mul] at hcomm
  have hcast : (∫ x, Complex.ofReal (w x)) = Complex.ofReal (∫ x,w x) :=
    Complex.ofRealCLM.integral_comp_comm hw
  rw [hcast] at hcomm
  have him := congrArg Complex.im hcomm
  have hIm : (∫ x, (c x-d x).im) = (∫ x,c x-d x).im :=
    Complex.imCLM.integral_comp_comm (hi.sub hj)
  rw [← hIm] at him
  have him' : (∫ x, (c x-d x).im)=h*(∫ x,w x) := by
    simpa [Complex.mul_im,Complex.mul_re] using him
  have hnonneg : 0 ≤ ∫ x, ‖g1 x+Complex.I*g2 x‖^2 :=
    integral_nonneg (fun x => sq_nonneg _)
  have hid : (fun x : Plane => ‖g1 x+Complex.I*g2 x‖^2) =
      fun x => kineticDensity h a1 a2 f x-(c x-d x).im := by
    funext x
    exact norm_sq_covariant_sum _ _
  have himint : Integrable (fun x : Plane => (c x-d x).im) volume := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Pi.sub_apply] using
      Complex.imCLM.integrable_comp (hi.sub hj)
  rw [hid,integral_sub hkin himint,him'] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- Trace/half-time Hilbert-Schmidt identity on any actual Hilbert
basis for a bounded self-adjoint half-time operator. -/
theorem half_time_trace_term {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (v : H) :
    (⟪v,(T.comp T) v⟫_ℂ).re=‖T v‖^2 := by
  have ha := ContinuousLinearMap.isSelfAdjoint_iff'.mp hT
  change (⟪v,T (T v)⟫_ℂ).re=_
  rw [← ha, T.adjoint_inner_right, ha]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (T v)

theorem half_time_trace_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*}
    (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    (∑' i, (⟪b i,(T.comp T) (b i)⟫_ℂ).re) = ∑' i, ‖T (b i)‖^2 := by
  apply tsum_congr
  intro i
  exact half_time_trace_term T hT (b i)

#print axioms Manuscript14.MagneticUniformTrace.mag_contDiff_one
#print axioms Manuscript14.MagneticUniformTrace.real_directional_cast
#print axioms Manuscript14.MagneticUniformTrace.mag_commutator_real
#print axioms Manuscript14.MagneticUniformTrace.integrated_mag_commutator
#print axioms Manuscript14.MagneticUniformTrace.norm_sq_covariant_sum
#print axioms Manuscript14.MagneticUniformTrace.magneticField_continuous
#print axioms Manuscript14.MagneticUniformTrace.core_field_energy_lower
#print axioms Manuscript14.MagneticUniformTrace.half_time_trace_term
#print axioms Manuscript14.MagneticUniformTrace.half_time_trace_sum
end Manuscript14.MagneticUniformTrace
