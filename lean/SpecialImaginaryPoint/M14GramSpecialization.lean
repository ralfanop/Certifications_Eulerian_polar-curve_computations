import SpecialImaginaryPoint.GramCommutationTheorem52
import SpecialImaginaryPoint.BlochMeasureCertificate
import SpecialImaginaryPoint.EulerianLegendreOrigin
import SpecialImaginaryPoint.Section67ScalarCertificate
import GegenbauerFock.GramNuclearTrace

/-! Corollary gram-special. Identify the literal operator on the
constant vector, its continuous representative and the two special
Eulerian endpoint values. Identify the actual Hilbert basis trace
with the existing Kummer/nuclear energy certificate. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.GramSpecialization
open Manuscript14Gram.Theorem52 M14.EulerianLegendre
open MeasureTheory Set GegenbauerFock.GeneralUltrasphericalFock
open scoped InnerProductSpace ENNReal Topology

def constant : H := cLp (fun _=>1) continuous_const
def output (c : ℝ) (u : ℝ) : ℂ := (profile (c*u):ℂ)

theorem constant_ae : (constant : ℝ → ℂ)=ᵐ[ν] fun _=>1 :=
  cLp_ae_eq _ _

theorem constant_kernel (c u : ℝ) :
    SFun c (constant : ℝ → ℂ) u=∫ v : ℝ,(Real.exp (c*u*v):ℂ) ∂ν := by
  unfold SFun
  apply integral_congr_ae
  filter_upwards [constant_ae] with v hv
  rw [hv,mul_one]

theorem exponential_average (x : ℝ) :
    (∫ v : ℝ,(Real.exp (x*v):ℂ) ∂ν)=(profile x:ℂ) := by
  rw [integral_nu]
  by_cases hx : x=0
  · subst x
    norm_num [profile]
  · have he := Manuscript14BlochMeasure.integral_exp_mul x hx
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num)] at he
    rw [intervalIntegral.integral_ofReal,he,profile,if_neg hx]
    push_cast
    ring

theorem actual_constant_output (c u : ℝ) :
    SFun c (constant : ℝ → ℂ) u=output c u := by
  rw [constant_kernel,exponential_average]
  rfl

theorem output_continuous (c : ℝ) : Continuous (output c) := by
  have h : Continuous profile := continuous_iff_continuousAt.mpr
    (fun x=>(profile_analytic x).continuousAt)
  exact Complex.continuous_ofReal.comp (h.comp (continuous_const.mul continuous_id))

theorem output_ae (c : ℝ) (hc : 0<c) :
    (S c hc constant : ℝ → ℂ)=ᵐ[ν] output c :=
  (S_apply_ae c hc constant).trans (Filter.Eventually.of_forall (actual_constant_output c))

theorem output_Lp (c : ℝ) (hc : 0<c) :
    S c hc constant=cLp (output c) (output_continuous c) := by
  apply Lp.ext
  exact (output_ae c hc).trans (cLp_ae_eq _ _).symm

theorem profile_even (x : ℝ) : profile (-x)=profile x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [profile,profile,if_neg (neg_ne_zero.mpr hx),if_neg hx,Real.sinh_neg,neg_div_neg_eq]

theorem output_even (c u : ℝ) : output c (-u)=output c u := by
  unfold output
  rw [mul_neg,profile_even]

theorem output_origin (c : ℝ) : output c 0=1 := by simp [output,profile_zero]

theorem output_endpoint (c : ℝ) : output c 1=(profile c:ℂ) := by simp [output]

theorem output_endpoint_negative (c : ℝ) : output c (-1)=(profile c:ℂ) := by
  rw [output_even,output_endpoint]

theorem endpoint_eulerian (c : ℝ) (hc : c≠0) :
    output c 1=Manuscript14Section67.rE (2*((c:ℂ)*Complex.I)) := by
  rw [output_endpoint,Manuscript14Section67.rE_two_mul_I c hc,profile,if_neg hc]

theorem endpoint_special_a :
    SFun Manuscript14Section67.a (constant : ℝ → ℂ) 1=Manuscript14Section67.rE Manuscript14Section67.z0 := by
  rw [actual_constant_output,output_endpoint,Manuscript14Section67.rE_z0,profile,
    if_neg Manuscript14Section67.a_ne_zero]

theorem endpoint_special_a_negative :
    SFun Manuscript14Section67.a (constant : ℝ → ℂ) (-1)=Manuscript14Section67.rE Manuscript14Section67.z0 := by
  rw [actual_constant_output,output_even,← actual_constant_output,endpoint_special_a]

theorem endpoint_special_b :
    SFun Manuscript14Section67.b (constant : ℝ → ℂ) 1=Manuscript14Section67.rE Manuscript14Section67.z1 := by
  rw [actual_constant_output,output_endpoint,Manuscript14Section67.rE_z1,profile,
    if_neg Manuscript14Section67.b_ne_zero]

theorem endpoint_special_b_negative :
    SFun Manuscript14Section67.b (constant : ℝ → ℂ) (-1)=Manuscript14Section67.rE Manuscript14Section67.z1 := by
  rw [actual_constant_output,output_even,← actual_constant_output,endpoint_special_b]

theorem endpoint_strict (c : ℝ) (hc : 0<c) : 1<(output c 1).re := by
  rw [output_endpoint,Complex.ofReal_re,profile,if_neg hc.ne']
  exact (lt_div_iff₀ hc).2 (by simpa using sinh_gt_self_pos c hc)

theorem output_nonconstant (c : ℝ) (hc : 0<c) : ¬ ∃ w : ℂ, ∀ u∈Icc (-1:ℝ) 1, output c u=w := by
  rintro ⟨w,hw⟩
  have h0 := hw 0 (by norm_num)
  have h1 := hw 1 (by norm_num)
  rw [output_origin] at h0
  rw [← h0] at h1
  have he := congrArg Complex.re h1
  norm_num at he
  linarith [endpoint_strict c hc]

def alpha (c : ℝ) : ℝ := 1/(4*c)
theorem alpha_pos (c : ℝ) (hc : 0<c) : 0<alpha c := by unfold alpha; positivity
theorem alpha_normalization (c : ℝ) (hc : 0<c) : 1/(4*alpha c)=c := by
  unfold alpha
  field_simp [hc.ne']

def traceIntegral (c : ℝ) : ℝ := ∫ u : ℝ,Real.exp (c*u^2) ∂ν
def traceSeries (c : ℝ) : ℝ := GegenbauerFock.KummerCoefficients.kummerSeries (1/2) c

theorem trace_integral_series (c : ℝ) (hc : 0<c) : traceIntegral c=traceSeries c := by
  have he := exp_integral_eq_kummerSeries (1/2) (alpha c) hhalf (alpha_pos c hc)
  have hh : (fun u : ℝ=>Real.exp (u^2/(4*alpha c)))=fun u=>Real.exp (c*u^2) := by
    funext u
    congr 1
    rw [div_eq_mul_one_div,alpha_normalization c hc]
    ring
  rw [hh,alpha_normalization c hc] at he
  exact he

theorem trace_interval (c : ℝ) :
    traceIntegral c=(1/2:ℝ)*(∫ u in (-1:ℝ)..1,Real.exp (c*u^2)) := by
  have he := integral_nu (fun u=>(Real.exp (c*u^2):ℂ))
  rw [integral_complex_ofReal,intervalIntegral.integral_ofReal] at he
  have hh := congrArg Complex.re he
  simpa [traceIntegral,Complex.mul_re] using hh

def basisTrace {ι : Type*} (c : ℝ) (hc : 0<c) (B : HilbertBasis ι ℂ H) : ℝ :=
  ∑' i : ι,(⟪S c hc (B i),B i⟫_ℂ).re

theorem basis_trace_exact {ι : Type*} (c : ℝ) (hc : 0<c) (B : HilbertBasis ι ℂ H) :
    basisTrace c hc B=traceSeries c := by
  have he := gram_sourceBasis_trace_eq_kummer (1/2) (alpha c) hhalf (alpha_pos c hc) B
  rw [alpha_normalization c hc] at he
  exact he

theorem basis_trace_integral {ι : Type*} (c : ℝ) (hc : 0<c) (B : HilbertBasis ι ℂ H) :
    basisTrace c hc B=traceIntegral c := by
  rw [basis_trace_exact c hc B,trace_integral_series c hc]

theorem basis_trace_independent {ι κ : Type*} (c : ℝ) (hc : 0<c)
    (B : HilbertBasis ι ℂ H) (D : HilbertBasis κ ℂ H) :
    basisTrace c hc B=basisTrace c hc D := by
  rw [basis_trace_exact,basis_trace_exact]

def nuclearMass (c : ℝ) (hc : 0<c) : ℝ :=
  ∑' n : ℕ,‖gramNuclearTerm (1/2) (alpha c) hhalf (alpha_pos c hc) n‖

theorem nuclear_mass_exact (c : ℝ) (hc : 0<c) : nuclearMass c hc=traceSeries c := by
  have he := gramNuclearMass_eq_kummerSeries (1/2) (alpha c) hhalf (alpha_pos c hc)
  rw [alpha_normalization c hc] at he
  exact he

theorem trace_nuclear_mass {ι : Type*} (c : ℝ) (hc : 0<c) (B : HilbertBasis ι ℂ H) :
    basisTrace c hc B=nuclearMass c hc := by
  rw [basis_trace_exact,nuclear_mass_exact]

theorem actual_nuclear_expansion (c : ℝ) (hc : 0<c) :
    S c hc=∑' n : ℕ,gramNuclearTerm (1/2) (alpha c) hhalf (alpha_pos c hc) n :=
  gram_eq_nuclear_tsum _ _ _ _

theorem trace_special {ι : Type*} (B : HilbertBasis ι ℂ H) :
    basisTrace Manuscript14Section67.a Manuscript14Section67.a_pos B =
      (1/2:ℝ)*(∫ u in (-1:ℝ)..1, Real.exp (Manuscript14Section67.a*u^2)) := by
  rw [basis_trace_integral,trace_interval]

theorem trace_special_kummer {ι : Type*} (B : HilbertBasis ι ℂ H) :
    basisTrace Manuscript14Section67.a Manuscript14Section67.a_pos B =
      GegenbauerFock.KummerCoefficients.kummerSeries (1/2) Manuscript14Section67.a :=
  basis_trace_exact _ _ _

end Manuscript14.GramSpecialization

#print axioms Manuscript14.GramSpecialization.constant
#print axioms Manuscript14.GramSpecialization.output
#print axioms Manuscript14.GramSpecialization.constant_ae
#print axioms Manuscript14.GramSpecialization.constant_kernel
#print axioms Manuscript14.GramSpecialization.exponential_average
#print axioms Manuscript14.GramSpecialization.actual_constant_output
#print axioms Manuscript14.GramSpecialization.output_continuous
#print axioms Manuscript14.GramSpecialization.output_ae
#print axioms Manuscript14.GramSpecialization.output_Lp
#print axioms Manuscript14.GramSpecialization.profile_even
#print axioms Manuscript14.GramSpecialization.output_even
#print axioms Manuscript14.GramSpecialization.output_origin
#print axioms Manuscript14.GramSpecialization.output_endpoint
#print axioms Manuscript14.GramSpecialization.output_endpoint_negative
#print axioms Manuscript14.GramSpecialization.endpoint_eulerian
#print axioms Manuscript14.GramSpecialization.endpoint_special_a
#print axioms Manuscript14.GramSpecialization.endpoint_special_a_negative
#print axioms Manuscript14.GramSpecialization.endpoint_special_b
#print axioms Manuscript14.GramSpecialization.endpoint_special_b_negative
#print axioms Manuscript14.GramSpecialization.endpoint_strict
#print axioms Manuscript14.GramSpecialization.output_nonconstant
#print axioms Manuscript14.GramSpecialization.alpha
#print axioms Manuscript14.GramSpecialization.alpha_pos
#print axioms Manuscript14.GramSpecialization.alpha_normalization
#print axioms Manuscript14.GramSpecialization.traceIntegral
#print axioms Manuscript14.GramSpecialization.traceSeries
#print axioms Manuscript14.GramSpecialization.trace_integral_series
#print axioms Manuscript14.GramSpecialization.trace_interval
#print axioms Manuscript14.GramSpecialization.basisTrace
#print axioms Manuscript14.GramSpecialization.basis_trace_exact
#print axioms Manuscript14.GramSpecialization.basis_trace_integral
#print axioms Manuscript14.GramSpecialization.basis_trace_independent
#print axioms Manuscript14.GramSpecialization.nuclearMass
#print axioms Manuscript14.GramSpecialization.nuclear_mass_exact
#print axioms Manuscript14.GramSpecialization.trace_nuclear_mass
#print axioms Manuscript14.GramSpecialization.actual_nuclear_expansion
#print axioms Manuscript14.GramSpecialization.trace_special
#print axioms Manuscript14.GramSpecialization.trace_special_kummer
