import Mathlib
import SpecialImaginaryPoint.M14DifferentialGreen
import SpecialImaginaryPoint.M14RelativeZeta

/-! The genuine classical differential eigenmodes of the two interval
problems and the action of their actual Green inverses. No spectral
basis or closed Sobolev-domain equivalence is assumed. -/
noncomputable section
namespace Manuscript14.DifferentialModes
open Set
open Manuscript14.DifferentialGreen Manuscript14.RelativeZeta

def mode (k : ℝ) (x : ℝ) := Real.sin (k*x)

theorem mode_derivative (k x : ℝ) :
    HasDerivAt (mode k) (k*Real.cos (k*x)) x := by
  have h : HasDerivAt (fun t : ℝ => k*t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hh := (Real.hasDerivAt_sin (k*x)).comp x h
  convert hh using 1
  · rfl
  · ring

theorem mode_second (k x : ℝ) :
    -deriv (deriv (mode k)) x = k^2*mode k x := by
  have he : deriv (mode k) = fun t => k*Real.cos (k*t) :=
    funext fun t => (mode_derivative k t).deriv
  rw [he]
  have h : HasDerivAt (fun t : ℝ => k*t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hh := ((Real.hasDerivAt_cos (k*x)).comp x h).const_mul k
  change -deriv (fun t => k*(Real.cos ∘ (fun u => k*u)) t) x = _
  rw [hh.deriv]
  unfold mode
  ring

theorem mode_contDiff (k : ℝ) : ContDiff ℝ 2 (mode k) := by
  unfold mode
  fun_prop

theorem green_contDiff (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    ContDiff ℝ 2 (green f a) := by
  have hd : Differentiable ℝ (green f a) :=
    fun x => (green_hasDerivAt f hf a x).differentiableAt
  have hp : Differentiable ℝ (primitive f) :=
    fun x => (primitive_hasDerivAt f hf x).differentiableAt
  have hpc : ContDiff ℝ 1 (primitive f) := by
    rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨hp, ?_, ?_⟩
    · simp
    · have he : deriv (primitive f) = f :=
        funext fun x => (primitive_hasDerivAt f hf x).deriv
      rw [he]
      exact contDiff_zero.mpr hf
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv]
  refine ⟨hd, ?_, ?_⟩
  · simp
  · rw [green_deriv f hf]
    exact contDiff_const.sub hpc

def dFreq (n : ℕ) : ℝ := Real.pi*((n:ℝ)+1)
def dnFreq (n : ℕ) : ℝ := Real.pi*((n:ℝ)+1/2)

theorem dFreq_square (n : ℕ) : dFreq n^2 = dirichletLambda n := by
  unfold dFreq dirichletLambda
  ring

theorem dnFreq_square (n : ℕ) : dnFreq n^2 = mixedLambda n := by
  unfold dnFreq mixedLambda
  ring

theorem dMode_boundary (n : ℕ) :
    mode (dFreq n) 0=0 ∧ mode (dFreq n) 1=0 := by
  constructor
  · simp [mode]
  · unfold mode dFreq
    rw [mul_one, mul_comm Real.pi,← Nat.cast_one,← Nat.cast_add]
    exact Real.sin_nat_mul_pi (n+1)

theorem dnMode_boundary (n : ℕ) :
    mode (dnFreq n) 0=0 ∧ deriv (mode (dnFreq n)) 1=0 := by
  constructor
  · simp [mode]
  · rw [(mode_derivative _ _).deriv,mul_one]
    unfold dnFreq
    rw [mul_add,show Real.pi*(1/2)=Real.pi/2 by ring,Real.cos_add,
      Real.cos_pi_div_two,Real.sin_pi_div_two,mul_comm Real.pi (n:ℝ),
      Real.sin_nat_mul_pi]
    ring

theorem dMode_eigen (n : ℕ) (x : ℝ) :
    -deriv (deriv (mode (dFreq n))) x=dirichletLambda n*mode (dFreq n) x := by
  rw [mode_second,dFreq_square]

theorem dnMode_eigen (n : ℕ) (x : ℝ) :
    -deriv (deriv (mode (dnFreq n))) x=mixedLambda n*mode (dnFreq n) x := by
  rw [mode_second,dnFreq_square]

theorem dGreen_mode (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    dirichletGreen (mode (dFreq n)) x = mode (dFreq n) x/dirichletLambda n := by
  let f := mode (dFreq n)
  let l := dirichletLambda n
  have hl : l ≠ 0 := (dirichletLambda_pos n).ne'
  have hf : ContDiff ℝ 2 f := mode_contDiff _
  let u := dirichletGreen f
  have hu : ContDiff ℝ 2 u := green_contDiff f hf.continuous _
  let v : ℝ → ℝ := fun t => f t * l⁻¹
  have hv : ContDiff ℝ 2 v := hf.mul contDiff_const
  have hder (g : ℝ → ℝ) (hg : Differentiable ℝ g) :
      deriv (fun t => g t*l⁻¹) = fun t => deriv g t*l⁻¹ := by
    funext t
    exact ((hg t).hasDerivAt.mul_const _).deriv
  have hfd : ContDiff ℝ (1+1) f := by norm_num; exact hf
  have he : ∀ t ∈ Icc (0:ℝ) 1, deriv (deriv (u-v)) t=0 := by
    intro t _
    have hs : deriv (u-v) = deriv u-deriv v := by
      funext y
      exact ((hu.differentiable (by norm_num) y).hasDerivAt.sub
        (hv.differentiable (by norm_num) y).hasDerivAt).deriv
    have hu2 : ContDiff ℝ (1+1) u := by norm_num; exact hu
    have hv2 : ContDiff ℝ (1+1) v := by norm_num; exact hv
    rw [hs,((hu2.deriv'.differentiable one_ne_zero t).hasDerivAt.sub
      (hv2.deriv'.differentiable one_ne_zero t).hasDerivAt).deriv]
    have hG : -deriv (deriv u) t=f t := green_second f hf.continuous _ t
    have hE : -deriv (deriv f) t=l*f t := dMode_eigen n t
    have hV : deriv (deriv v) t=deriv (deriv f) t*l⁻¹ := by
      unfold v
      rw [hder f (hf.differentiable (by norm_num)),
        hder (deriv f) (hfd.deriv'.differentiable one_ne_zero)]
    rw [hV]
    field_simp [hl]
    linear_combination -l*hG+hE
  have hb := dirichlet_boundary f
  have hm := dMode_boundary n
  have h0 : (u-v) 0=0 := by simp [u,v,hb.1,show f 0=0 from hm.1]
  have h1 : (u-v) 1=0 := by simp [u,v,hb.2,show f 1=0 from hm.2]
  have h := homogeneous_dirichlet_unique (u-v) (hu.sub hv) he h0 h1 x hx
  change u x-f x*l⁻¹=0 at h
  change u x=f x/l
  rw [div_eq_mul_inv]
  linarith

theorem dnGreen_mode (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    mixedGreen (mode (dnFreq n)) x = mode (dnFreq n) x/mixedLambda n := by
  let f := mode (dnFreq n)
  let l := mixedLambda n
  have hl : l ≠ 0 := (mixedLambda_pos n).ne'
  have hf : ContDiff ℝ 2 f := mode_contDiff _
  let u := mixedGreen f
  have hu : ContDiff ℝ 2 u := green_contDiff f hf.continuous _
  let v : ℝ → ℝ := fun t => f t * l⁻¹
  have hv : ContDiff ℝ 2 v := hf.mul contDiff_const
  have hder (g : ℝ → ℝ) (hg : Differentiable ℝ g) :
      deriv (fun t => g t*l⁻¹) = fun t => deriv g t*l⁻¹ := by
    funext t
    exact ((hg t).hasDerivAt.mul_const _).deriv
  have hfd : ContDiff ℝ (1+1) f := by norm_num; exact hf
  have he : ∀ t ∈ Icc (0:ℝ) 1, deriv (deriv (u-v)) t=0 := by
    intro t _
    have hs : deriv (u-v) = deriv u-deriv v := by
      funext y
      exact ((hu.differentiable (by norm_num) y).hasDerivAt.sub
        (hv.differentiable (by norm_num) y).hasDerivAt).deriv
    have hu2 : ContDiff ℝ (1+1) u := by norm_num; exact hu
    have hv2 : ContDiff ℝ (1+1) v := by norm_num; exact hv
    rw [hs,((hu2.deriv'.differentiable one_ne_zero t).hasDerivAt.sub
      (hv2.deriv'.differentiable one_ne_zero t).hasDerivAt).deriv]
    have hG : -deriv (deriv u) t=f t := green_second f hf.continuous _ t
    have hE : -deriv (deriv f) t=l*f t := dnMode_eigen n t
    have hV : deriv (deriv v) t=deriv (deriv f) t*l⁻¹ := by
      unfold v
      rw [hder f (hf.differentiable (by norm_num)),
        hder (deriv f) (hfd.deriv'.differentiable one_ne_zero)]
    rw [hV]
    field_simp [hl]
    linear_combination -l*hG+hE
  have hb := mixed_boundary f hf.continuous
  have hm := dnMode_boundary n
  have h0 : (u-v) 0=0 := by simp [u,v,hb.1,show f 0=0 from hm.1]
  have h1 : deriv (u-v) 1=0 := by
    have hs := ((hu.differentiable (by norm_num) 1).hasDerivAt.sub
      (hv.differentiable (by norm_num) 1).hasDerivAt).deriv
    rw [hs]
    have hU : deriv u 1 = 0 := hb.2
    have hF : deriv f 1 = 0 := hm.2
    have hV : deriv v 1 = 0 := by
      change deriv (fun t => f t*l⁻¹) 1 = 0
      rw [hder f (hf.differentiable (by norm_num))]
      change deriv f 1*l⁻¹=0
      rw [hF,zero_mul]
    rw [hU,hV,sub_self]
  have h := homogeneous_mixed_unique (u-v) (hu.sub hv) he h0 h1 x hx
  change u x-f x*l⁻¹=0 at h
  change u x=f x/l
  rw [div_eq_mul_inv]
  linarith

#print axioms mode_derivative
#print axioms mode_second
#print axioms mode_contDiff
#print axioms green_contDiff
#print axioms dFreq_square
#print axioms dnFreq_square
#print axioms dMode_boundary
#print axioms dnMode_boundary
#print axioms dMode_eigen
#print axioms dnMode_eigen
#print axioms dGreen_mode
#print axioms dnGreen_mode
end Manuscript14.DifferentialModes
