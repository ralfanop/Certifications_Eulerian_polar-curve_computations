import UniformLanczos.Theorem515CommonHolomorphic20261206
import UniformLanczos.ActualFourierCauchy20261205
import UniformLanczos.Theorem516Contract20261205
import UniformLanczos.ActualProfileRegularity20261205
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option maxHeartbeats 12000000

noncomputable section
open Set Metric Finset MeasureTheory
open UniformLanczos.Theorem515CommonHolomorphic20261206
namespace UniformLanczos.Theorem516CommonContour20261206

/-- Positively oriented ellipse enclosing the real interval [-r,r],
with both excess semiaxes equal to e. -/
def ellipse (r e t : ℝ) : ℂ :=
  (((r+e)*Real.cos (2*Real.pi*t):ℝ):ℂ) +
    (((e*Real.sin (2*Real.pi*t):ℝ):ℂ)*Complex.I)

theorem ellipse_smooth_closed (r e : ℝ) :
    ContDiff ℝ ⊤ (ellipse r e) ∧ ellipse r e 0 = ellipse r e 1 := by
  constructor
  · unfold ellipse
    have h₁ : ContDiff ℝ ⊤ (fun t : ℝ => (r+e)*Real.cos (2*Real.pi*t)) := by fun_prop
    have h₂ : ContDiff ℝ ⊤ (fun t : ℝ => e*Real.sin (2*Real.pi*t)) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h₁).add ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)
  · simp [ellipse, Real.cos_two_pi, Real.sin_two_pi]

/-- The ellipse is in an explicit thickening of the real spectral
interval. Its real comparison point uses the unextended semiaxis. -/
theorem ellipse_in_thickening (r e : ℝ) (hr : 0≤r) (he : 0<e) (t : ℝ) :
    ellipse r e t ∈ Metric.thickening (3*e)
      ((fun x : ℝ => (x:ℂ)) '' Set.Icc (-r) r) := by
  let a := 2*Real.pi*t
  have hc := Real.abs_cos_le_one a
  have hs := Real.abs_sin_le_one a
  have hx : r*Real.cos a ∈ Set.Icc (-r) r := by
    have h := abs_le.mp hc
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h.1 hr],
      by nlinarith [mul_le_mul_of_nonneg_left h.2 hr]⟩
  apply Metric.mem_thickening_iff.mpr
  refine ⟨((r*Real.cos a:ℝ):ℂ),⟨_,hx,rfl⟩,?_⟩
  rw [dist_eq_norm]
  have h : ellipse r e t-((r*Real.cos a:ℝ):ℂ) =
      ((e*Real.cos a:ℝ):ℂ)+((e*Real.sin a:ℝ):ℂ)*Complex.I := by
    unfold ellipse a
    push_cast
    ring
  rw [h]
  calc
    _ ≤ ‖((e*Real.cos a:ℝ):ℂ)‖+‖((e*Real.sin a:ℝ):ℂ)*Complex.I‖ :=
      norm_add_le _ _
    _ = e*|Real.cos a|+e*|Real.sin a| := by
      rw [norm_mul,Complex.norm_I,mul_one]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg he.le]
    _ ≤ 2*e := by nlinarith [mul_le_mul_of_nonneg_left hc he.le,
      mul_le_mul_of_nonneg_left hs he.le]
    _ < _ := by linarith

/-- No point of the ellipse is on the closed spectral interval. -/
theorem ellipse_avoids_band (r e : ℝ) (hr : 0≤r) (he : 0<e)
    (t x : ℝ) (hx : x ∈ Set.Icc (-r) r) : ellipse r e t ≠ (x:ℂ) := by
  intro h
  have hi := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [ellipse,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero] at hi hre
  have hs : Real.sin (2*Real.pi*t)=0 := (mul_eq_zero.mp hi).resolve_left he.ne'
  have htrig := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  rw [hs] at htrig
  have hc : Real.cos (2*Real.pi*t)=1 ∨ Real.cos (2*Real.pi*t)= -1 := by
    have hprod : (Real.cos (2*Real.pi*t)-1)*(Real.cos (2*Real.pi*t)+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1|h2
    · left; linarith
    · right; linarith
  rcases hc with hc|hc <;> rw [hc] at hre <;> nlinarith [hx.1,hx.2]

/-- Explicit strict common spectral separation. Scaling the real and
imaginary coordinates back to the unit circle yields the lower bound
e²/(2(r+e)); no compact minimizer or unbounded elaboration is needed. -/
theorem ellipse_uniform_distance (r e : ℝ) (hr : 0≤r) (he : 0<e) :
    ∃ d : ℝ, 0<d ∧ ∀ t∈Set.Icc (0:ℝ) 1, ∀ x∈Set.Icc (-r) r,
      d≤‖ellipse r e t-(x:ℂ)‖ := by
  have hR : 0 < r+e := by linarith
  let δ : ℝ := e/(2*(r+e))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδle : δ ≤ 1/2 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 2*(r+e))).2
    linarith
  have hδeq : (r+e)*δ = e/2 := by
    dsimp [δ]
    field_simp [ne_of_gt hR] <;> ring
  refine ⟨e*δ, mul_pos he hδ, ?_⟩
  intro t ht x hx
  by_contra! hn
  let u := Real.cos (2*Real.pi*t)
  let v := Real.sin (2*Real.pi*t)
  let w := ellipse r e t-(x:ℂ)
  change ‖w‖ < e*δ at hn
  have hre : w.re = (r+e)*u-x := by
    simp only [w,ellipse,u,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
  have him : w.im = e*v := by
    simp only [w,ellipse,v,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero]
  have hreal : |(r+e)*u-x| ≤ ‖w‖ := by
    rw [← hre]
    exact Complex.abs_re_le_norm w
  have himag : |e*v| ≤ ‖w‖ := by
    rw [← him]
    exact Complex.abs_im_le_norm w
  have hxabs : |x| ≤ r := abs_le.mpr hx
  have hu : (r+e)*|u| ≤ ‖w‖+r := by
    calc
      _ = |(r+e)*u| := by rw [abs_mul,abs_of_nonneg hR.le]
      _ = |((r+e)*u-x)+x| := by congr 1; ring
      _ ≤ |(r+e)*u-x|+|x| := abs_add_le _ _
      _ ≤ _ := add_le_add hreal hxabs
  have hud : (r+e)*|u| < (r+e)*(1-δ) := by
    calc
      _ ≤ ‖w‖+r := hu
      _ < e*δ+r := by linarith
      _ ≤ e/2+r := by linarith [mul_le_mul_of_nonneg_left hδle he.le]
      _ = _ := by linarith [hδeq]
  have hu' : |u| < 1-δ := (mul_lt_mul_left hR).mp hud
  have hv' : |v| < δ := by
    apply (mul_lt_mul_left he).mp
    calc
      e*|v| = |e*v| := by rw [abs_mul,abs_of_nonneg he.le]
      _ ≤ ‖w‖ := himag
      _ < _ := hn
  have htrig : |v|^2+|u|^2 = 1 := by
    rw [sq_abs,sq_abs]
    exact Real.sin_sq_add_cos_sq (2*Real.pi*t)
  have hs : |v|+|u| < 1 := by linarith
  have hp : 0 < (1-(|v|+|u|))*(1+(|v|+|u|)) :=
    mul_pos (sub_pos.mpr hs) (by positivity)
  nlinarith [mul_nonneg (abs_nonneg v) (abs_nonneg u)]

/-- Existence of one common smooth closed geometric contour for all
finite canonical coefficients and a compact spectral band. Winding
and Cauchy transport are separate proof obligations. -/
theorem common_ellipse (N : ℕ) (r : ℝ) (hr : 0≤r) (hr2 : r<1/2) :
    ∃ (U : Set ℂ) (f : ℕ → ℂ → ℂ) (e d : ℝ),
      IsOpen U ∧ 0<e ∧ 0<d ∧
      (∀ q<N, AnalyticOnNhd ℂ (f q) U) ∧
      (∀ t : ℝ, ellipse r e t ∈ U) ∧
      (∀ t∈Set.Icc (0:ℝ) 1, ∀ x∈Set.Icc (-r) r,d≤‖ellipse r e t-(x:ℂ)‖) := by
  obtain ⟨U,f,hU,hmem,hf⟩ := finite_common_extension N
  let K := (fun x : ℝ => (x:ℂ)) '' Set.Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : K⊆U := by
    rintro z ⟨x,hx,rfl⟩
    exact hmem x ⟨by linarith [hx.1],hx.2.trans_lt hr2⟩
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open hU hsub
  let e := δ/4
  have he : 0<e := by dsimp [e]; positivity
  obtain ⟨d,hd,hdist⟩ := ellipse_uniform_distance r e hr he
  refine ⟨U,f,e,d,hU,he,hd,fun q hq => (hf q hq).1,?_,hdist⟩
  intro t
  obtain ⟨y,hy,ht⟩ := Metric.mem_thickening_iff.mp (ellipse_in_thickening r e hr he t)
  exact hthick (Metric.mem_thickening_iff.mpr ⟨y,hy,ht.trans (by dsimp [e]; linarith)⟩)

end UniformLanczos.Theorem516CommonContour20261206
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_smooth_closed
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_in_thickening
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_avoids_band
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_uniform_distance
#print axioms UniformLanczos.Theorem516CommonContour20261206.common_ellipse

namespace UniformLanczos.Theorem516CommonContour20261206

open MeasureTheory
open UniformLanczos.ActualFourierCauchy20261205

/-- The spectral parameter of the literal Fourier multiplier lies
in the real band enclosed by the common ellipse. -/
theorem symbol_in_band (a r theta : ℝ) (ha : 0 ≤ a) (har : 2*a ≤ r) :
    2*a*Real.cos theta ∈ Set.Icc (-r) r := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*a)]
  calc
    _ ≤ (2*a)*1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one theta) (by positivity)
    _ ≤ r := by simpa only [mul_one] using har

/-- Absolute integrability of the actual two-variable Fourier-Cauchy
integrand on the common geometric ellipse. The compact separation
established above removes the product-integrability premise of the
existing Fourier-Cauchy transport, at every finite pole order. -/
theorem ellipse_fourier_cauchy_integrable
    (r e a : ℝ) (hr : 0 ≤ r) (he : 0 < e) (ha : 0 ≤ a) (har : 2*a ≤ r)
    (U : Set ℂ) (f : ℂ → ℂ) (w : ℝ → ℂ) (p : ℕ)
    (hf : AnalyticOnNhd ℂ f U)
    (hmem : ∀ t : ℝ, ellipse r e t ∈ U)
    (hw : ContinuousOn w (Set.Icc (-Real.pi) Real.pi)) :
    IntegrableOn
      (Function.uncurry (fun (t theta : ℝ) =>
        (contourNorm*f (ellipse r e t)*deriv (ellipse r e) t)*
          (fourierNorm*(w theta/(ellipse r e t-symbol a theta)^p))))
      (uIoc (0:ℝ) 1 ×ˢ uIoc (-Real.pi) Real.pi) volume := by
  let K := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hg : Continuous (ellipse r e) := (ellipse_smooth_closed r e).1.continuous
  have hs : ContDiff ℝ 1 (ellipse r e) :=
    (ellipse_smooth_closed r e).1.of_le (by simp)
  have hd : Continuous (deriv (ellipse r e)) := by
    simpa only [iteratedDeriv_one] using ContDiff.continuous_iteratedDeriv' 1 hs
  have hg' : Continuous (fun v : ℝ × ℝ => ellipse r e v.1) :=
    hg.comp continuous_fst
  have hsym : Continuous (fun v : ℝ × ℝ => symbol a v.2) := by
    unfold symbol
    fun_prop
  have hf' : ContinuousOn (fun v : ℝ × ℝ => f (ellipse r e v.1)) K :=
    hf.continuousOn.comp hg'.continuousOn (fun v _ => hmem v.1)
  have hd' : ContinuousOn (fun v : ℝ × ℝ => deriv (ellipse r e) v.1) K :=
    (hd.comp continuous_fst).continuousOn
  have hw' : ContinuousOn (fun v : ℝ × ℝ => w v.2) K :=
    hw.comp continuous_snd.continuousOn (fun v hv => hv.2)
  have hden : ContinuousOn (fun v : ℝ × ℝ =>
      (ellipse r e v.1-symbol a v.2)^p) K :=
    ((hg'.sub hsym).pow p).continuousOn
  have hn : ∀ v ∈ K, (ellipse r e v.1-symbol a v.2)^p ≠ 0 := by
    intro v hv
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    unfold symbol
    exact ellipse_avoids_band r e hr he v.1 _ (symbol_in_band a r v.2 ha har)
  have hi : ContinuousOn
      (Function.uncurry (fun (t theta : ℝ) =>
        (contourNorm*f (ellipse r e t)*deriv (ellipse r e) t)*
          (fourierNorm*(w theta/(ellipse r e t-symbol a theta)^p)))) K := by
    exact ((continuousOn_const.mul hf').mul hd').mul
      (continuousOn_const.mul (hw'.div hden hn))
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  apply (hi.integrableOn_compact hk).mono_set
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1), uIoc_of_le hpi]
  exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

/-- The existing classical Fubini transport, now instantiated on the
actual common ellipse without a separate integrability hypothesis.
The scalar Cauchy evaluation and its winding normalization are not
asserted by this declaration. -/
theorem ellipse_fourier_cauchy_exchange
    (r e a : ℝ) (hr : 0 ≤ r) (he : 0 < e) (ha : 0 ≤ a) (har : 2*a ≤ r)
    (U : Set ℂ) (f : ℂ → ℂ) (w : ℝ → ℂ) (p : ℕ)
    (hf : AnalyticOnNhd ℂ f U)
    (hmem : ∀ t : ℝ, ellipse r e t ∈ U)
    (hw : ContinuousOn w (Set.Icc (-Real.pi) Real.pi)) :
    contourApply f (ellipse r e) (multiplierEntry a p w) =
      fourierNorm * ∫ theta in (-Real.pi)..Real.pi,
        w theta*scalarCauchy f (ellipse r e) a theta p := by
  exact literal_cauchy_exchange f (ellipse r e) a p w
    (ellipse_fourier_cauchy_integrable r e a hr he ha har U f w p hf hmem hw)

end UniformLanczos.Theorem516CommonContour20261206
#print axioms UniformLanczos.Theorem516CommonContour20261206.symbol_in_band
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_fourier_cauchy_integrable
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_fourier_cauchy_exchange

namespace UniformLanczos.Theorem516CommonContour20261206

/-- The backward unit turn, used to remove one full positive winding
from the manuscript's actual ellipse. -/
def reverseTurn (t : ℝ) : ℂ :=
  Complex.exp (-(2*(Real.pi:ℂ)*Complex.I)*(t:ℂ))

theorem reverse_turn_trig (t : ℝ) :
    reverseTurn t = ((Real.cos (2*Real.pi*t):ℝ):ℂ) -
      ((Real.sin (2*Real.pi*t):ℝ):ℂ)*Complex.I := by
  have h : -(2*(Real.pi:ℂ)*Complex.I)*(t:ℂ) =
      ((-(2*Real.pi*t):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [reverseTurn,h,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp [Real.cos_neg,Real.sin_neg,sub_eq_add_neg]

theorem reverse_turn_deriv (t : ℝ) :
    HasDerivAt reverseTurn (-(2*(Real.pi:ℂ)*Complex.I)*reverseTurn t) t := by
  let k : ℂ := -(2*(Real.pi:ℂ)*Complex.I)
  have hlin : HasDerivAt (fun y : ℝ => k*(y:ℂ)) k t := by
    simpa only [mul_one,Complex.ofRealCLM_apply,Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul k
  have h := (Complex.hasDerivAt_exp (k*(t:ℂ))).scomp t hlin
  simpa only [reverseTurn,k,Function.comp_apply,smul_eq_mul] using h

/-- Removing the unit turn leaves a curve in the principal logarithm
domain. This is a geometric property of the actual ellipse and all
real points of the enclosed spectral band. -/
theorem ellipse_unwound_in_slit_plane (r e x t : ℝ)
    (hr : 0≤r) (he : 0<e) (hx : x∈Set.Icc (-r) r) :
    (ellipse r e t-(x:ℂ))*reverseTurn t ∈ Complex.slitPlane := by
  let u := Real.cos (2*Real.pi*t)
  let v := Real.sin (2*Real.pi*t)
  let q := (ellipse r e t-(x:ℂ))*reverseTurn t
  have htrig : v^2+u^2=1 := Real.sin_sq_add_cos_sq _
  have hu : |u|≤1 := Real.abs_cos_le_one _
  have hre : q.re=((r+e)*u-x)*u+e*v*v := by
    simp only [q,ellipse,reverse_turn_trig,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      u,v,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub]
    ring
  have him : q.im=(x-r*u)*v := by
    simp only [q,ellipse,reverse_turn_trig,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      u,v,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub]
    ring
  change q∈Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_cases h : q.im=0
  · left
    rw [him] at h
    rcases mul_eq_zero.mp h with h1|h2
    · have hx' : x=r*u := sub_eq_zero.mp h1
      rw [hre,hx']
      have heq : ((r+e)*u-r*u)*u+e*v*v=e*(u^2+v^2) := by ring
      rw [heq,add_comm (u^2) (v^2),htrig,mul_one]
      exact he 
    · have hxabs : |x|≤r := abs_le.mpr hx
      have hxu : x*u≤r := by
        calc
          x*u ≤ |x*u| := le_abs_self _
          _ = |x| * |u| := abs_mul _ _
          _ ≤ r*1 := mul_le_mul hxabs hu (abs_nonneg _) hr
          _ = r := mul_one _
      have hu2 : u^2=1 := by rw [h2] at htrig; simpa using htrig
      rw [hre,h2]
      have hcalc : ((r+e)*u-x)*u+e*0*0 = (r+e)*u^2-x*u := by ring
      rw [hcalc,hu2,mul_one]
      linarith
  · exact Or.inr h

/-- The literal ellipse contour has normalized index one about every
point of the frozen real spectral interval. Apply the existing
principal-log derivative and the interval fundamental theorem to the
unwound curve; no winding-number axiom is used. -/
theorem ellipse_normalized_winding (r e x : ℝ) (hr : 0≤r)
    (he : 0<e) (hx : x∈Set.Icc (-r) r) :
    (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
      (∫ t in (0:ℝ)..1, (ellipse r e t-(x:ℂ))⁻¹*deriv (ellipse r e) t) = 1 := by
  let k : ℂ := -(2*(Real.pi:ℂ)*Complex.I)
  let g := ellipse r e
  let q : ℝ → ℂ := fun t => (g t-(x:ℂ))*reverseTurn t
  let F : ℝ → ℂ := fun t => (g t-(x:ℂ))⁻¹*deriv g t
  have hgc : ContDiff ℝ ⊤ g := (ellipse_smooth_closed r e).1
  have hg : Continuous g := hgc.continuous
  have hd : Continuous (deriv g) := by
    have h1 : ContDiff ℝ 1 g := hgc.of_le (by simp)
    simpa only [iteratedDeriv_one] using ContDiff.continuous_iteratedDeriv' 1 h1
  have hn (t : ℝ) : g t-(x:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (ellipse_avoids_band r e hr he t x hx)
  have hF : Continuous F :=
    ((hg.sub continuous_const).inv₀ hn).mul hd
  have hlog (t : ℝ) : HasDerivAt (fun y => Complex.log (q y)) (F t+k) t := by
    have hg' : HasDerivAt g (deriv g t) t :=
      (hgc.differentiable (by simp) t).hasDerivAt
    have hq : HasDerivAt q
        (deriv g t*reverseTurn t+(g t-(x:ℂ))*(k*reverseTurn t)) t :=
      (hg'.sub_const (x:ℂ)).mul (reverse_turn_deriv t)
    have hslit : q t∈Complex.slitPlane := ellipse_unwound_in_slit_plane r e x t hr he hx
    have hh := (Complex.hasDerivAt_log hslit).scomp t hq
    have hv : reverseTurn t≠0 := Complex.exp_ne_zero _
    have hval : (deriv g t*reverseTurn t+(g t-(x:ℂ))*(k*reverseTurn t)) • (q t)⁻¹ =
        F t+k := by
      simp only [smul_eq_mul,q,F]
      field_simp [hn t,hv] <;> ring
    rw [hval] at hh
    exact hh
  have hi : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => k) volume 0 1 := intervalIntegrable_const
  have hqend : q 0=q 1 := by
    have ht : reverseTurn 0=reverseTurn 1 := by
      rw [reverse_turn_trig,reverse_turn_trig]
      simp [Real.cos_two_pi,Real.sin_two_pi]
    exact congrArg₂ (· * ·)
      (congrArg (fun z : ℂ => z-(x:ℂ)) (ellipse_smooth_closed r e).2) ht
  have hft : (∫ t in (0:ℝ)..1, F t+k) = Complex.log (q 1)-Complex.log (q 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hlog t) (hi.add hc)
  have hconst : (∫ _t in (0:ℝ)..1, k) = k := by simp
  rw [intervalIntegral.integral_add hi hc,hconst,← hqend,sub_self] at hft
  have hzero : (∫ t in (0:ℝ)..1,F t)+k=0 := hft
  have heq : (∫ t in (0:ℝ)..1,F t)=2*(Real.pi:ℂ)*Complex.I := by
    dsimp [k] at hzero
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hzero)
  change (2*(Real.pi:ℂ)*Complex.I)⁻¹*(∫ t in (0:ℝ)..1,F t)=1
  rw [heq]
  exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

end UniformLanczos.Theorem516CommonContour20261206
#print axioms UniformLanczos.Theorem516CommonContour20261206.reverse_turn_trig
#print axioms UniformLanczos.Theorem516CommonContour20261206.reverse_turn_deriv
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_unwound_in_slit_plane
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_normalized_winding

namespace UniformLanczos.Theorem516CommonContour20261206

open MeasureTheory
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204

/-- Instantiate the literal contour contract using the actual ellipse
and its normalized index, including absolute interval integrability. -/
theorem ellipse_admissible_at (b : Profiles) (N : ℕ) (a e : ℝ)
    (U : Set ℂ) (f : ℕ → ℂ → ℂ)
    (hr : 0≤2*b 0 a) (he : 0<e) (ho : IsOpen U) (hc : Convex ℝ U)
    (hband : ∀ x∈Set.Icc (-(2*b 0 a)) (2*b 0 a), (x:ℂ)∈U)
    (hf : ∀ q<N, AnalyticOnNhd ℂ (f q) U)
    (hmem : ∀ t : ℝ, ellipse (2*b 0 a) e t∈U) :
    AdmissibleAt f (fun y => ellipse (2*b 0 y) e) b N a := by
  let r := 2*b 0 a
  let g := ellipse r e
  have hgc : ContDiff ℝ ⊤ g := (ellipse_smooth_closed r e).1
  have hg : Continuous g := hgc.continuous
  have hd : Continuous (deriv g) := by
    have h1 : ContDiff ℝ 1 g := hgc.of_le (by simp)
    simpa only [iteratedDeriv_one] using ContDiff.continuous_iteratedDeriv' 1 h1
  refine ⟨U,ho,hc,?_,hf,hgc.of_le (by simp),hg.continuousOn,(ellipse_smooth_closed r e).2,?_,?_⟩
  · intro x hx
    exact hband x (by simpa only [neg_mul] using hx)
  · intro t ht
    refine ⟨hmem t,?_⟩
    intro x hx
    exact ellipse_avoids_band r e hr he t x (by simpa only [r,neg_mul] using hx)
  · intro x hx
    have hx' : x∈Set.Icc (-r) r := by simpa only [r,neg_mul] using hx
    have hn (t : ℝ) : g t-(x:ℂ)≠0 :=
      sub_ne_zero.mpr (ellipse_avoids_band r e hr he t x hx')
    exact ⟨(((hg.sub continuous_const).inv₀ hn).mul hd).intervalIntegrable 0 1,
      ellipse_normalized_winding r e x hr he hx'⟩

/-- One family of holomorphic extensions works for all positive
proportional indices. The ellipse widths can depend on the index;
no globally fixed distance from the limiting edge is imposed. -/
theorem canonical_admissible_contours (b : Profiles) (N : ℕ)
    (hb : ∀ a>0, b 0 a=leading a) :
    ∃ (f : ℕ → ℂ → ℂ) (gamma : ℝ → ℝ → ℂ),
      (∀ q<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2),
        f q (x:ℂ)=(canonicalF q x:ℂ)) ∧
      (∀ a>0, AdmissibleAt f gamma b N a) := by
  classical
  obtain ⟨U,f,ho,hreal,hf⟩ := finite_common_extension N
  have hbounds (a : ℝ) (ha : 0<a) :
      0≤2*b 0 a ∧ 2*b 0 a<1/2 := by
    rw [hb a ha]
    have h := UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha
    unfold leading
    constructor <;> linarith [h.1,h.2]
  have hband (a : ℝ) (ha : 0<a) :
      ∀ x∈Set.Icc (-(2*b 0 a)) (2*b 0 a), (x:ℂ)∈U := by
    intro x hx
    exact hreal x ⟨by linarith [hx.1,(hbounds a ha).2],
      hx.2.trans_lt (hbounds a ha).2⟩
  have hex (a : ℝ) (ha : 0<a) :
      ∃ e : ℝ, 0<e ∧ ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ V ⊆ U ∧
        (∀ x∈Set.Icc (-(2*b 0 a)) (2*b 0 a), (x:ℂ)∈V) ∧
        (∀ t : ℝ, ellipse (2*b 0 a) e t∈V) := by
    let K := (fun x : ℝ => (x:ℂ)) '' Set.Icc (-(2*b 0 a)) (2*b 0 a)
    have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
    have hsub : K⊆U := by
      rintro z ⟨x,hx,rfl⟩
      exact hband a ha x hx
    obtain ⟨delta,hd,hthick⟩ := hK.exists_thickening_subset_open ho hsub
    let e := delta/4
    have he : 0<e := by dsimp [e]; positivity
    have hcK : Convex ℝ K := by
      exact (convex_Icc _ _).linear_image Complex.ofRealCLM.toLinearMap
    refine ⟨e,he,Metric.thickening delta K,Metric.isOpen_thickening,
      hcK.thickening delta,hthick,?_,?_⟩
    · intro x hx
      exact Metric.self_subset_thickening hd K ⟨x,hx,rfl⟩
    · intro t
      exact Metric.thickening_mono (by dsimp [e]; linarith : 3*e≤delta) K
        (ellipse_in_thickening (2*b 0 a) e (hbounds a ha).1 he t)
  let width (a : ℝ) : ℝ := if ha : 0<a then Classical.choose (hex a ha) else 1
  let gamma (a : ℝ) : ℝ → ℂ := ellipse (2*b 0 a) (width a)
  refine ⟨f,gamma,fun q hq => (hf q hq).2,?_⟩
  intro a ha
  have hw : 0<width a ∧ ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ V ⊆ U ∧
      (∀ x∈Set.Icc (-(2*b 0 a)) (2*b 0 a), (x:ℂ)∈V) ∧
      (∀ t : ℝ, ellipse (2*b 0 a) (width a) t∈V) := by
    simpa only [width,dif_pos ha] using Classical.choose_spec (hex a ha)
  obtain ⟨V,hVo,hVc,hVU,hVband,hVmem⟩ := hw.2
  exact ellipse_admissible_at b N a (width a) V f (hbounds a ha).1
    hw.1 hVo hVc hVband (fun q hq => ((hf q hq).1).mono hVU) hVmem

end UniformLanczos.Theorem516CommonContour20261206
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_admissible_at
#print axioms UniformLanczos.Theorem516CommonContour20261206.canonical_admissible_contours

namespace UniformLanczos.Theorem516CommonContour20261206

open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualProfileRegularity20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204

/-- A single fixed ellipse is admissible for every spectral band
contained in its real comparison interval. -/
theorem ellipse_admissible_subband (b : Profiles) (N : ℕ) (a r e : ℝ)
    (U : Set ℂ) (f : ℕ → ℂ → ℂ)
    (hr : 0≤r) (he : 0<e) (har : 2*b 0 a≤r) (ho : IsOpen U) (hc : Convex ℝ U)
    (hband : ∀ x∈Set.Icc (-r) r, (x:ℂ)∈U)
    (hf : ∀ q<N, AnalyticOnNhd ℂ (f q) U)
    (hmem : ∀ t : ℝ, ellipse r e t∈U) :
    AdmissibleAt f (fun _ => ellipse r e) b N a := by
  let g := ellipse r e
  have hgc : ContDiff ℝ ⊤ g := (ellipse_smooth_closed r e).1
  have hg : Continuous g := hgc.continuous
  have hd : Continuous (deriv g) := by
    have h1 : ContDiff ℝ 1 g := hgc.of_le (by simp)
    simpa only [iteratedDeriv_one] using ContDiff.continuous_iteratedDeriv' 1 h1
  have hs : Set.Icc (-2*b 0 a) (2*b 0 a) ⊆ Set.Icc (-r) r := by
    intro x hx
    exact ⟨by linarith [hx.1],hx.2.trans har⟩
  refine ⟨U,ho,hc,fun x hx => hband x (hs hx),hf,hgc.of_le (by simp),hg.continuousOn,
    (ellipse_smooth_closed r e).2,?_,?_⟩
  · intro t ht
    exact ⟨hmem t,fun x hx => ellipse_avoids_band r e hr he t x (hs hx)⟩
  · intro x hx
    have hn (t : ℝ) : g t-(x:ℂ)≠0 :=
      sub_ne_zero.mpr (ellipse_avoids_band r e hr he t x (hs hx))
    exact ⟨(((hg.sub continuous_const).inv₀ hn).mul hd).intervalIntegrable 0 1,
      ellipse_normalized_winding r e x hr he (hs hx)⟩

/-- Uniform fixed-contour construction on any nonempty compact
positive proportional-index set. In particular a whole closed
neighborhood of each positive index uses one and the same contour.
The canonical extensions, strict spectral margin, and positive
distance from the spectral interval are all actual data. -/
theorem canonical_fixed_contour_on_compact (b : Profiles) (N : ℕ)
    (S : Set ℝ) (hS : IsCompact S) (hne : S.Nonempty)
    (hpos : S ⊆ Set.Ioi 0) (hb : ∀ a>0, b 0 a=leading a) :
    ∃ (U : Set ℂ) (f : ℕ → ℂ → ℂ) (r e d : ℝ),
      IsOpen U ∧ 0<r ∧ r<1/2 ∧ 0<e ∧ 0<d ∧
      (∀ q<N, AnalyticOnNhd ℂ (f q) U) ∧
      (∀ q<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2),
        f q (x:ℂ)=(canonicalF q x:ℂ)) ∧
      (∀ a∈S, AdmissibleAt f (fun _ => ellipse r e) b N a) ∧
      (∀ a∈S, ∀ t∈Set.Icc (0:ℝ) 1, ∀ x∈Set.Icc (-2*b 0 a) (2*b 0 a),
        d≤‖ellipse r e t-(x:ℂ)‖) := by
  obtain ⟨l,u,hl,hu,hm⟩ := leading_uniform_margins S hS hne hpos
  obtain ⟨a,ha⟩ := hne
  have hlu : l≤u := (hm a ha).1.trans (hm a ha).2
  let r := 2*u
  have hr : 0<r := by dsimp [r]; linarith
  have hr2 : r<1/2 := by dsimp [r]; linarith
  obtain ⟨U,f,ho,hreal,hf⟩ := finite_common_extension N
  have hband (x : ℝ) (hx : x∈Set.Icc (-r) r) : (x:ℂ)∈U :=
    hreal x ⟨by linarith [hx.1],hx.2.trans_lt hr2⟩
  let K := (fun x : ℝ => (x:ℂ)) '' Set.Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K⊆U := by
    rintro z ⟨x,hx,rfl⟩
    exact hband x hx
  obtain ⟨delta,hdelta,hthick⟩ := hK.exists_thickening_subset_open ho hKU
  let e := delta/4
  have he : 0<e := by dsimp [e]; positivity
  let V := Metric.thickening delta K
  have hVc : Convex ℝ V := by
    have hcK : Convex ℝ K := by
      exact (convex_Icc _ _).linear_image Complex.ofRealCLM.toLinearMap
    exact hcK.thickening delta
  have hVband (x : ℝ) (hx : x∈Set.Icc (-r) r) : (x:ℂ)∈V :=
    Metric.self_subset_thickening hdelta K ⟨x,hx,rfl⟩
  have hmem (t : ℝ) : ellipse r e t∈V :=
    Metric.thickening_mono (by dsimp [e]; linarith : 3*e≤delta) K
      (ellipse_in_thickening r e hr.le he t)
  obtain ⟨d,hd,hdist⟩ := ellipse_uniform_distance r e hr.le he
  have har (x : ℝ) (hx : x∈S) : 2*b 0 x≤r := by
    rw [hb x (hpos hx)]
    dsimp [r]
    linarith [(hm x hx).2]
  refine ⟨V,f,r,e,d,Metric.isOpen_thickening,hr,hr2,he,hd,
    fun q hq => ((hf q hq).1).mono hthick,
    fun q hq => (hf q hq).2,?_,?_⟩
  · intro x hx
    exact ellipse_admissible_subband b N x r e V f hr.le he (har x hx)
      Metric.isOpen_thickening hVc hVband (fun q hq => ((hf q hq).1).mono hthick) hmem
  · intro x hx t ht y hy
    exact hdist t ht y ⟨by linarith [hy.1,har x hx],hy.2.trans (har x hx)⟩

end UniformLanczos.Theorem516CommonContour20261206
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_admissible_subband
#print axioms UniformLanczos.Theorem516CommonContour20261206.canonical_fixed_contour_on_compact


namespace UniformLanczos.Theorem516CommonContour20261206

open Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204

/-- Conjugation of the literal integral via the existing real-linear
isomorphism integration theorem. -/
theorem conjugate_interval (F : ℝ → ℂ) (a b : ℝ) :
    conj (∫ t in a..b, F t) = ∫ t in a..b, conj (F t) := by
  unfold intervalIntegral
  rw [map_sub]
  congr 1
  · exact (Complex.conjCLE.integral_comp_comm F).symm
  · exact (Complex.conjCLE.integral_comp_comm F).symm

/-- Reality of the frozen Fourier resolvent under spectral conjugation.
The change of Fourier variable reverses the complex Fourier mode. -/
theorem frozen_conjugation (a : ℝ) (z : ℂ) (i j : ℤ) :
    conj (frozenKernel a z i j) = frozenKernel a (conj z) i j := by
  unfold frozenKernel
  rw [map_mul, map_inv₀, Complex.conj_ofReal, conjugate_interval]
  congr 1
  let F : ℝ → ℂ := fun θ =>
    Complex.exp (((i-j:ℤ):ℂ)*(θ:ℂ)*I)/(conj z-((2*a*Real.cos θ:ℝ):ℂ))
  have he (θ : ℝ) :
      conj (Complex.exp (((i-j:ℤ):ℂ)*(θ:ℂ)*I)/(z-((2*a*Real.cos θ:ℝ):ℂ))) =
        F (-θ) := by
    simp only [F,map_div₀,map_sub,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_I,Complex.ofReal_neg,Real.cos_neg,map_intCast]
    congr 2 <;> push_cast <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_neg]
  simp only [neg_neg, F]

/-- All finite resolvent jets inherit the same conjugation law,
with their actual real Taylor bond coefficients. -/
theorem resolvent_jet_conjugation (b : Profiles) (a : ℝ) (z : ℂ) (q : ℕ) :
    ∀ i j : ℤ, conj (resolventJet b a z q i j) =
      resolventJet b a (conj z) q i j := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero =>
      intro i j
      rw [resolvent_zero,resolvent_zero]
      exact frozen_conjugation (b 0 a) z i j
    | succ n =>
      intro i j
      rw [resolventJet,resolventJet,map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      unfold resolventStep
      rw [Complex.conj_tsum]
      apply tsum_congr
      intro m
      have hlt : n-k.val < n+1 := by omega
      simp only [map_mul,map_add,Complex.conj_ofReal,frozen_conjugation,ih _ hlt]

/-- Reflection of the actual contour integral. The only geometric
inputs are reflection of the path and its tangent; the analytic
input is conjugation of the holomorphic potential on that path.
This applies at arbitrary jet order and does not project to re. -/
theorem contour_reality_from_reflection (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (b : Profiles) (a : ℝ) (q : ℕ)
    (hg : ∀ t : ℝ, conj (γ a t) = γ a (1-t))
    (hd : ∀ t : ℝ, conj (deriv (γ a) t) = -deriv (γ a) (1-t))
    (hf : ∀ k ≤ q, ∀ t : ℝ, conj (f k (γ a t)) = f k (γ a (1-t))) :
    (contourG f γ b a q).im = 0 := by
  let F : ℝ → ℂ := fun t =>
    (∑ k ∈ range (q+1), f k (γ a t)*resolventJet b a (γ a t) (q-k) 0 (-1)) *
      deriv (γ a) t
  have hF (t : ℝ) : conj (F t) = -F (1-t) := by
    simp only [F,map_mul,map_sum,resolvent_jet_conjugation,hg,hd,mul_neg]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    rw [hf k (by have := mem_range.mp hk; omega) t]
  have hI : conj (∫ t in (0:ℝ)..1, F t) = -(∫ t in (0:ℝ)..1, F t) := by
    rw [conjugate_interval]
    simp_rw [hF]
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left]
    simp
  apply Complex.conj_eq_iff_im.mp
  change conj ((2*(Real.pi:ℂ)*I)⁻¹*(∫ t in (0:ℝ)..1,F t)) = _
  change _ = (2*(Real.pi:ℂ)*I)⁻¹*(∫ t in (0:ℝ)..1,F t)
  rw [map_mul,hI,map_inv₀,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp [Complex.conj_ofNat]

end UniformLanczos.Theorem516CommonContour20261206
#print axioms UniformLanczos.Theorem516CommonContour20261206.conjugate_interval
#print axioms UniformLanczos.Theorem516CommonContour20261206.frozen_conjugation
#print axioms UniformLanczos.Theorem516CommonContour20261206.resolvent_jet_conjugation
#print axioms UniformLanczos.Theorem516CommonContour20261206.contour_reality_from_reflection


namespace UniformLanczos.Theorem516CommonContour20261206

open Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204

/-- The actual ellipse is invariant under conjugation with reversed
parameter. Use the existing trigonometric periodicity identities. -/
theorem ellipse_reflection (r e t : ℝ) :
    conj (ellipse r e t) = ellipse r e (1-t) := by
  have h : 2*Real.pi*(1-t) = 2*Real.pi-2*Real.pi*t := by ring
  simp only [ellipse,h,Real.cos_two_pi_sub,Real.sin_two_pi_sub,
    map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul]

/-- Differentiate the exact reflection identity using the existing
real-linear conjugation map and the chain rule. -/
theorem ellipse_tangent_reflection (r e t : ℝ) :
    conj (deriv (ellipse r e) t) = -deriv (ellipse r e) (1-t) := by
  have hd : Differentiable ℝ (ellipse r e) :=
    (ellipse_smooth_closed r e).1.differentiable (by simp)
  have hL : HasDerivAt (fun u : ℝ => conj (ellipse r e u))
      (conj (deriv (ellipse r e) t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hd t).hasDerivAt
  have hrev : HasDerivAt (fun u : ℝ => 1-u) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  have hR : HasDerivAt (fun u : ℝ => ellipse r e (1-u))
      (-deriv (ellipse r e) (1-t)) t := by
    simpa only [Function.comp_apply,neg_smul,one_smul] using
      (hd (1-t)).hasDerivAt.scomp t hrev
  have heq : (fun u : ℝ => conj (ellipse r e u)) =
      (fun u : ℝ => ellipse r e (1-u)) := funext (ellipse_reflection r e)
  rw [heq] at hL
  exact hL.deriv.symm.trans hR.deriv

/-- The actual ellipse now needs only the holomorphic Schwarz
symmetry of the canonical coefficients, not independent geometric
reflection hypotheses. -/
theorem ellipse_contour_real (f : ℕ → ℂ → ℂ) (b : Profiles)
    (a r e : ℝ) (q : ℕ)
    (hf : ∀ k ≤ q, ∀ t : ℝ,
      conj (f k (ellipse r e t)) = f k (conj (ellipse r e t))) :
    (contourG f (fun _ => ellipse r e) b a q).im = 0 := by
  apply contour_reality_from_reflection
  · exact ellipse_reflection r e
  · exact ellipse_tangent_reflection r e
  · intro k hk t
    rw [hf k hk t,ellipse_reflection]

end UniformLanczos.Theorem516CommonContour20261206
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_reflection
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_tangent_reflection
#print axioms UniformLanczos.Theorem516CommonContour20261206.ellipse_contour_real
