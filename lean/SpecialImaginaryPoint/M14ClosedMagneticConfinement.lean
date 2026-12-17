import SpecialImaginaryPoint.M14ActualFriedrichsOperator
import SpecialImaginaryPoint.M14MagneticConfinementCore

/-! Extend the actual confinement estimate from the smooth core to the
closed magnetic form. Restriction to a measurable exterior is an
actual contraction between L² spaces. The resulting uniform tail
bound for the actual resolvent is a compactness prerequisite, not a
substitute for local Rellich compactness. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.ClosedMagneticConfinement
open Manuscript14.MagneticCovariantPDE Manuscript14.MagneticFormClosure
open Manuscript14.MagneticWeakOperator Manuscript14.MagneticUniformTrace
open Manuscript14.MagneticConfinementCore Manuscript14.ConcreteFriedrichsForm
open Manuscript14.ActualFriedrichsOperator MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

abbrev Restricted (s : Set Plane) := Lp ℂ 2 (volume.restrict s)

def cut (s : Set Plane) (u : H) : Restricted s :=
  (u.memLp.restrict s).toLp u

theorem cut_rep (s : Set Plane) (u : H) :
    (cut s u : Plane → ℂ)=ᵐ[volume.restrict s] u :=
  (u.memLp.restrict s).coeFn_toLp

theorem cut_add (s : Set Plane) (u v : H) : cut s (u+v)=cut s u+cut s v := by
  apply Lp.ext
  filter_upwards [cut_rep s (u+v),cut_rep s u,cut_rep s v,
    (Lp.coeFn_add u v).filter_mono (ae_mono Measure.restrict_le_self),
    Lp.coeFn_add (cut s u) (cut s v)] with x h1 h2 h3 h4 h5
  rw [h1,h4,h5]
  simp only [Pi.add_apply,h2,h3]

theorem cut_smul (s : Set Plane) (a : ℂ) (u : H) : cut s (a • u)=a • cut s u := by
  apply Lp.ext
  filter_upwards [cut_rep s (a • u),cut_rep s u,
    (Lp.coeFn_smul a u).filter_mono (ae_mono Measure.restrict_le_self),
    Lp.coeFn_smul a (cut s u)] with x h1 h2 h3 h4
  rw [h1,h3,h4]
  simp only [Pi.smul_apply,h2]

theorem cut_norm (s : Set Plane) (u : H) : ‖cut s u‖≤‖u‖ := by
  rw [cut,Lp.norm_toLp,Lp.norm_def u]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ Measure.restrict_le_self)

def cutLinear (s : Set Plane) : H →ₗ[ℂ] Restricted s where
  toFun := cut s
  map_add' := cut_add s
  map_smul' := cut_smul s

def cutCLM (s : Set Plane) : H →L[ℂ] Restricted s :=
  (cutLinear s).mkContinuous 1 (by intro u; simpa using cut_norm s u)

theorem cut_lipschitz (s : Set Plane) (u v : H) : ‖cut s u-cut s v‖≤‖u-v‖ := by
  change ‖cutCLM s u-cutCLM s v‖≤_
  rw [← map_sub]
  exact cut_norm s _

theorem cut_continuous (s : Set Plane) : Continuous (cut s) := (cutCLM s).continuous

theorem norm_sq_integral {μ : Measure Plane} (u : Lp ℂ 2 μ) :
    ‖u‖^2=∫ x,‖u x‖^2 ∂μ := by
  have h : (⟪u,u⟫_ℂ).re=‖u‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [L2.inner_def] at h
  have he : (∫ x,⟪u x,u x⟫_ℂ ∂μ) = ∫ x,(‖u x‖^2:ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    apply Complex.ext <;> simp [RCLike.inner_apply,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply] <;> ring
  rw [he,integral_complex_ofReal,Complex.ofReal_re] at h
  exact h.symm

theorem norm_rep {μ : Measure Plane} (u : Lp ℂ 2 μ) (f : Field)
    (hu : (u : Plane → ℂ)=ᵐ[μ] f) : ‖u‖^2=∫ x,‖f x‖^2 ∂μ := by
  rw [norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

theorem cut_norm_rep (s : Set Plane) (u : H) (f : Field)
    (hu : (u : Plane → ℂ)=ᵐ[volume] f) :
    ‖cut s u‖^2=∫ x in s,density f x := by
  exact norm_rep _ _ ((cut_rep s u).trans (hu.filter_mono (ae_mono Measure.restrict_le_self)))

def graphEnergy (p : H × H × H) : ℝ := ‖p.2.1‖^2+‖p.2.2‖^2

theorem graphEnergy_nonneg (p : H × H × H) : 0≤graphEnergy p := by unfold graphEnergy; positivity

theorem graphEnergy_continuous : Continuous graphEnergy := by
  unfold graphEnergy
  fun_prop

theorem core_energy_exact (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2)
    (p : H × H × H) (f : Field) (hf : Smooth f) (hc : HasCompactSupport f)
    (hd1 : (p.2.1 : Plane → ℂ)=ᵐ[volume] mag h e1 a1 f)
    (hd2 : (p.2.2 : Plane → ℂ)=ᵐ[volume] mag h e2 a2 f) :
    graphEnergy p=energy h a1 a2 f := by
  unfold graphEnergy energy kineticDensity
  rw [norm_rep _ _ hd1,norm_rep _ _ hd2]
  have h1 : Integrable (fun x=>‖mag h e1 a1 f x‖^2) volume :=
    density_integrable _ (mag_cont h e1 a1 f ha1 (hf.of_le (by norm_num))) (mag_support h e1 a1 f hc)
  have h2 : Integrable (fun x=>‖mag h e2 a2 f x‖^2) volume :=
    density_integrable _ (mag_cont h e2 a2 f ha2 (hf.of_le (by norm_num))) (mag_support h e2 a2 f hc)
  exact (integral_add h1 h2).symm

def tailNorm (q0 : Plane) (r : ℝ) (u : H) : ℝ :=
  ‖cut (exterior q0 r) u‖^2

theorem tail_nonneg (q0 : Plane) (r : ℝ) (u : H) : 0≤tailNorm q0 r u := by unfold tailNorm; positivity

theorem tail_continuous (q0 : Plane) (r : ℝ) : Continuous (tailNorm q0 r) :=
  ((cut_continuous (exterior q0 r)).norm).pow 2

theorem core_tail (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (r : ℝ)
    (hh : 0<h) (hk : 0<k) (hr : 0<r)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (p : H × H × H) (hp : p∈jointGraph h a1 a2) :
    h*k*r^2*tailNorm q0 r p.1+h*b*‖p.1‖^2≤graphEnergy p := by
  obtain ⟨f,hf,hc,hu,hd1,hd2⟩ := hp
  have he := exterior_energy_tail h b k a1 a2 q0 hh hk r hr ha1 ha2 hb f (hf.of_le (by norm_num)) hc
  have he' := (le_div_iff₀ (mul_pos (mul_pos hh hk) (sq_pos_of_ne_zero hr.ne'))).mp he
  rw [core_energy_exact h a1 a2 ha1.continuous ha2.continuous p f hf hc hd1 hd2,
    norm_rep p.1 f hu]
  unfold tailNorm mass density
  rw [cut_norm_rep (exterior q0 r) p.1 f hu]
  unfold density at he'
  nlinarith only [he']

theorem closed_tail (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (r : ℝ)
    (hh : 0<h) (hk : 0<k) (hr : 0<r)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (p : H × H × H) (hp : p∈closedJoint h a1 a2) :
    h*k*r^2*tailNorm q0 r p.1+h*b*‖p.1‖^2≤graphEnergy p := by
  have hc : IsClosed {p : H × H × H |
      h*k*r^2*tailNorm q0 r p.1+h*b*‖p.1‖^2≤graphEnergy p} :=
    isClosed_le ((continuous_const.mul ((tail_continuous q0 r).comp continuous_fst)).add
      (continuous_const.mul (continuous_fst.norm.pow 2))) graphEnergy_continuous
  exact closure_minimal (fun p hp=>core_tail h b k a1 a2 q0 r hh hk hr ha1 ha2 hb p hp) hc hp

theorem closed_lower (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane)
    (hh : 0<h) (hk : 0<k)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (p : H × H × H) (hp : p∈closedJoint h a1 a2) :
    h*b*‖p.1‖^2≤graphEnergy p := by
  have he := closed_tail h b k a1 a2 q0 1 hh hk (by norm_num) ha1 ha2 hb p hp
  have hpos := mul_nonneg (mul_nonneg hh.le hk.le) (tail_nonneg q0 1 p.1)
  nlinarith only [he,hpos]

theorem form_norm_exact (h : ℝ) (a1 a2 : Plane → ℝ) (v : V h a1 a2) :
    ‖v‖^2=‖inclusion h a1 a2 v‖^2+graphEnergy (unpack v.val) := by
  have he := congrArg Complex.re (form_inner h a1 a2 v v)
  simp only [Complex.add_re,inner_self_eq_norm_sq,inclusion_value,graphEnergy] at *
  linarith

theorem form_tail_bound (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (r : ℝ)
    (hh : 0<h) (hk : 0<k) (hr : 0<r) (hb0 : 0≤b)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (v : V h a1 a2) :
    tailNorm q0 r (inclusion h a1 a2 v)≤‖v‖^2/(h*k*r^2) := by
  have he := closed_tail h b k a1 a2 q0 r hh hk hr ha1 ha2 hb _ (form_coordinates h a1 a2 v)
  have hnorm := form_norm_exact h a1 a2 v
  rw [inclusion_value] at hnorm ⊢
  apply (le_div_iff₀ (mul_pos (mul_pos hh hk) (sq_pos_of_ne_zero hr.ne'))).2
  have hn : 0≤h*b*‖(unpack v.val).1‖^2 := by positivity
  nlinarith only [he,hnorm,hn,sq_nonneg ‖(unpack v.val).1‖]

theorem operator_lower (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane)
    (hh : 0<h) (hk : 0<k)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (u : (A h a1 a2).domain) :
    h*b*‖u.val‖^2≤(⟪A h a1 a2 u,u.val⟫_ℂ).re := by
  obtain ⟨d1,d2,hd,he⟩ := A_energy h a1 a2 ha1.continuous ha2.continuous u
  rw [he]
  exact closed_lower h b k a1 a2 q0 hh hk ha1 ha2 hb (u.val,d1,d2) hd

theorem resolvent_tail (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane) (r : ℝ)
    (hh : 0<h) (hk : 0<k) (hr : 0<r) (hb0 : 0≤b)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x≤magneticField a1 a2 x)
    (f : H) :
    tailNorm q0 r (R h a1 a2 f)≤‖f‖^2/(4*h*k*r^2) := by
  obtain ⟨d1,d2,hd,he⟩ := R_form_gradient_bound h a1 a2 ha1.continuous ha2.continuous f
  have ht := closed_tail h b k a1 a2 q0 r hh hk hr ha1 ha2 hb (R h a1 a2 f,d1,d2) hd
  change h*k*r^2*tailNorm q0 r (R h a1 a2 f)+h*b*‖R h a1 a2 f‖^2≤‖d1‖^2+‖d2‖^2 at ht
  apply (le_div_iff₀ (by positivity : 0<4*h*k*r^2)).2
  have hn : 0≤h*b*‖R h a1 a2 f‖^2 := by positivity
  nlinarith only [ht,he,hn]

end Manuscript14.ClosedMagneticConfinement

#print axioms Manuscript14.ClosedMagneticConfinement.cut
#print axioms Manuscript14.ClosedMagneticConfinement.cut_rep
#print axioms Manuscript14.ClosedMagneticConfinement.cut_add
#print axioms Manuscript14.ClosedMagneticConfinement.cut_smul
#print axioms Manuscript14.ClosedMagneticConfinement.cut_norm
#print axioms Manuscript14.ClosedMagneticConfinement.cutLinear
#print axioms Manuscript14.ClosedMagneticConfinement.cutCLM
#print axioms Manuscript14.ClosedMagneticConfinement.cut_lipschitz
#print axioms Manuscript14.ClosedMagneticConfinement.cut_continuous
#print axioms Manuscript14.ClosedMagneticConfinement.norm_sq_integral
#print axioms Manuscript14.ClosedMagneticConfinement.norm_rep
#print axioms Manuscript14.ClosedMagneticConfinement.cut_norm_rep
#print axioms Manuscript14.ClosedMagneticConfinement.graphEnergy
#print axioms Manuscript14.ClosedMagneticConfinement.graphEnergy_nonneg
#print axioms Manuscript14.ClosedMagneticConfinement.graphEnergy_continuous
#print axioms Manuscript14.ClosedMagneticConfinement.core_energy_exact
#print axioms Manuscript14.ClosedMagneticConfinement.tailNorm
#print axioms Manuscript14.ClosedMagneticConfinement.tail_nonneg
#print axioms Manuscript14.ClosedMagneticConfinement.tail_continuous
#print axioms Manuscript14.ClosedMagneticConfinement.core_tail
#print axioms Manuscript14.ClosedMagneticConfinement.closed_tail
#print axioms Manuscript14.ClosedMagneticConfinement.closed_lower
#print axioms Manuscript14.ClosedMagneticConfinement.form_norm_exact
#print axioms Manuscript14.ClosedMagneticConfinement.form_tail_bound
#print axioms Manuscript14.ClosedMagneticConfinement.operator_lower
#print axioms Manuscript14.ClosedMagneticConfinement.resolvent_tail
