import SpecialImaginaryPoint.M14MagneticUniformTrace

/-! Theorem 7.5: concrete smooth-core confinement and tail estimate
using the already certified commutator inequality. Euclidean radius
is explicit, not the product max norm. This is a prerequisite for
the compactness of the Friedrichs form embedding, not that theorem. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.MagneticConfinementCore
open Manuscript14.MagneticCovariantPDE Manuscript14.MagneticFormClosure
open Manuscript14.MagneticUniformTrace MeasureTheory Set
open scoped ENNReal

def radiusSq (q0 x : Plane) : ℝ := (x.1-q0.1)^2+(x.2-q0.2)^2
def density (f : Field) (x : Plane) : ℝ := ‖f x‖^2
def mass (f : Field) : ℝ := ∫ x,density f x
def moment (q0 : Plane) (f : Field) : ℝ := ∫ x,radiusSq q0 x*density f x
def energy (h : ℝ) (a1 a2 : Plane → ℝ) (f : Field) : ℝ :=
  ∫ x,kineticDensity h a1 a2 f x

theorem radius_nonneg (q0 x : Plane) : 0 ≤ radiusSq q0 x := by
  unfold radiusSq
  positivity

theorem density_integrable (f : Field) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (density f) volume := by
  have hcont : Continuous (density f) := hf.norm.pow 2
  have hs : HasCompactSupport (density f) :=
    hc.comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp)
  exact hcont.integrable_of_hasCompactSupport hs

theorem moment_integrable (q0 : Plane) (f : Field) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x=>radiusSq q0 x*density f x) volume := by
  have hcont : Continuous (fun x : Plane => radiusSq q0 x*density f x) := by
    have hr : Continuous (radiusSq q0) := by unfold radiusSq; fun_prop
    exact hr.mul (hf.norm.pow 2)
  have hs : HasCompactSupport (density f) :=
    hc.comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp)
  exact hcont.integrable_of_hasCompactSupport hs.mul_left

theorem field_weight_integrable (a1 a2 : Plane → ℝ) (f : Field)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x=>magneticField a1 a2 x*density f x) volume := by
  have hcont : Continuous (fun x : Plane => magneticField a1 a2 x*density f x) :=
    (magneticField_continuous a1 a2 ha1 ha2).mul (hf.norm.pow 2)
  have hs : HasCompactSupport (density f) :=
    hc.comp_left (g:=fun z : ℂ => ‖z‖^2) (by simp)
  exact hcont.integrable_of_hasCompactSupport hs.mul_left

theorem confinement_integral (a1 a2 : Plane → ℝ) (q0 : Plane) (b k : ℝ)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x ≤ magneticField a1 a2 x)
    (f : Field) (hf : Continuous f) (hc : HasCompactSupport f) :
    b*mass f+k*moment q0 f ≤ ∫ x,magneticField a1 a2 x*density f x := by
  have h1 := (density_integrable f hf hc).const_mul b
  have h2 := (moment_integrable q0 f hf hc).const_mul k
  have h3 := field_weight_integrable a1 a2 f ha1 ha2 hf hc
  have hm : (fun x : Plane=>b*density f x+k*(radiusSq q0 x*density f x)) ≤
      fun x=>magneticField a1 a2 x*density f x := by
    intro x
    have hh := mul_le_mul_of_nonneg_right (hb x) (show 0 ≤ density f x by unfold density; positivity)
    nlinarith only [hh]
  have he := integral_mono (h1.add h2) h3 hm
  change (∫ x : Plane, b*density f x+k*(radiusSq q0 x*density f x)) ≤ _ at he
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul] at he
  exact he

theorem actual_core_confinement (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane)
    (hh : 0 ≤ h) (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x ≤ magneticField a1 a2 x)
    (f : Field) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    h*(b*mass f+k*moment q0 f) ≤ energy h a1 a2 f := by
  have h1 := confinement_integral a1 a2 q0 b k ha1 ha2 hb f hf.continuous hc
  exact (mul_le_mul_of_nonneg_left h1 hh).trans
    (core_field_energy_lower h a1 a2 f ha1 ha2 hf hc)

theorem shifted_core_split (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane)
    (hh : 0 < h) (hh1 : h ≤ 1)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x ≤ magneticField a1 a2 x)
    (f : Field) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    energy h a1 a2 f/h + (1-h)*k/h*moment q0 f-b*mass f ≤
      (energy h a1 a2 f-h*b*mass f)/h^2 := by
  have he := actual_core_confinement h b k a1 a2 q0 hh.le ha1 ha2 hb f hf hc
  have hp := mul_nonneg (sub_nonneg.mpr hh1) (sub_nonneg.mpr he)
  apply (le_div_iff₀ (sq_pos_of_ne_zero hh.ne')).2
  have hne := hh.ne'
  field_simp [hne]
  nlinarith only [hp]

def exterior (q0 : Plane) (R : ℝ) : Set Plane := {x | R^2 ≤ radiusSq q0 x}

theorem exterior_measurable (q0 : Plane) (R : ℝ) : MeasurableSet (exterior q0 R) := by
  have h : Continuous (radiusSq q0) := by unfold radiusSq; fun_prop
  exact (isClosed_le continuous_const h).measurableSet

theorem exterior_tail (q0 : Plane) (R : ℝ) (hR : 0 < R)
    (f : Field) (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ x in exterior q0 R,density f x) ≤ moment q0 f/R^2 := by
  have hd := density_integrable f hf hc
  have hm := moment_integrable q0 f hf hc
  apply (le_div_iff₀ (sq_pos_of_ne_zero hR.ne')).2
  have hi := (hd.const_mul (R^2)).integrableOn (s:=exterior q0 R)
  have hj := hm.integrableOn (s:=exterior q0 R)
  have hle : ∀ᵐ x ∂volume.restrict (exterior q0 R),
      R^2*density f x ≤ radiusSq q0 x*density f x := by
    filter_upwards [ae_restrict_mem (exterior_measurable q0 R)] with x hx
    exact mul_le_mul_of_nonneg_right hx (by unfold density; positivity)
  have h1 := integral_mono_ae hi hj hle
  rw [integral_const_mul] at h1
  have h2 : (∫ x in exterior q0 R,radiusSq q0 x*density f x) ≤ moment q0 f := by
    unfold moment
    exact integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun x=>mul_nonneg (radius_nonneg q0 x) (by unfold density; positivity))) hm
  exact (by simpa only [mul_comm] using h1.trans h2)

theorem exterior_energy_tail (h b k : ℝ) (a1 a2 : Plane → ℝ) (q0 : Plane)
    (hh : 0 < h) (hk : 0 < k) (R : ℝ) (hR : 0 < R)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (hb : ∀ x,b+k*radiusSq q0 x ≤ magneticField a1 a2 x)
    (f : Field) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ x in exterior q0 R,density f x) ≤
      (energy h a1 a2 f-h*b*mass f)/(h*k*R^2) := by
  have h1 := actual_core_confinement h b k a1 a2 q0 hh.le ha1 ha2 hb f hf hc
  have h2 := exterior_tail q0 R hR f hf.continuous hc
  have h3 := (le_div_iff₀ (sq_pos_of_ne_zero hR.ne')).mp h2
  apply (le_div_iff₀ (mul_pos (mul_pos hh hk) (sq_pos_of_ne_zero hR.ne'))).2
  have hm := mul_le_mul_of_nonneg_left h3 (mul_pos hh hk).le
  nlinarith only [hm,h1]

end Manuscript14.MagneticConfinementCore

#print axioms Manuscript14.MagneticConfinementCore.radius_nonneg
#print axioms Manuscript14.MagneticConfinementCore.density_integrable
#print axioms Manuscript14.MagneticConfinementCore.moment_integrable
#print axioms Manuscript14.MagneticConfinementCore.field_weight_integrable
#print axioms Manuscript14.MagneticConfinementCore.confinement_integral
#print axioms Manuscript14.MagneticConfinementCore.actual_core_confinement
#print axioms Manuscript14.MagneticConfinementCore.shifted_core_split
#print axioms Manuscript14.MagneticConfinementCore.exterior_measurable
#print axioms Manuscript14.MagneticConfinementCore.exterior_tail
#print axioms Manuscript14.MagneticConfinementCore.exterior_energy_tail
