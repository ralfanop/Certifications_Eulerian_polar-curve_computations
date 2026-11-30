import Mathlib

/-! M14 Proposition 5.4: intrinsic endpoint and Wronskian identities
for the angular oblate spheroidal equation. These results do not assume
OblateInput or any spectral enumeration. They are the ODE component of
simplicity, not yet the full DLMF eigenvalue numbering. -/
noncomputable section
namespace Manuscript14.DLMFWronskian
open Set MeasureTheory

def expr (c l : ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1-x^2:ℝ):ℂ)*deriv (deriv w) x-((2*x:ℝ):ℂ)*deriv w x+
    ((l-c^2*(1-x^2):ℝ):ℂ)*w x

def weightedWronskian (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1-x^2:ℝ):ℂ)*(u x*deriv v x-deriv u x*v x)

theorem endpoint_right (c l : ℝ) (w : ℝ → ℂ)
    (h : expr c l w 1=0) :
    (2:ℂ)*deriv w 1=(l:ℂ)*w 1 := by
  unfold expr at h
  norm_num at h
  linear_combination -h

theorem endpoint_left (c l : ℝ) (w : ℝ → ℂ)
    (h : expr c l w (-1)=0) :
    (2:ℂ)*deriv w (-1)=-(l:ℂ)*w (-1) := by
  unfold expr at h
  norm_num at h
  linear_combination h

theorem wronskian_derivative (c l : ℝ) (u v : ℝ → ℂ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : ℝ) :
    HasDerivAt (weightedWronskian u v)
      (u x*expr c l v x-expr c l u x*v x) x := by
  have hu2 : ContDiff ℝ (1+1) u := by norm_num; exact hu
  have hv2 : ContDiff ℝ (1+1) v := by norm_num; exact hv
  have hdu : HasDerivAt u (deriv u x) x :=
    (hu.differentiable (by norm_num) x).hasDerivAt
  have hdv : HasDerivAt v (deriv v x) x :=
    (hv.differentiable (by norm_num) x).hasDerivAt
  have hdu2 : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
    (hu2.deriv'.differentiable one_ne_zero x).hasDerivAt
  have hdv2 : HasDerivAt (deriv v) (deriv (deriv v) x) x :=
    (hv2.deriv'.differentiable one_ne_zero x).hasDerivAt
  have hp0 : HasDerivAt (fun t : ℝ => 1-t^2) (-(2*x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have hp := hp0.ofReal_comp
  have h := hp.mul ((hdu.mul hdv2).sub (hdu2.mul hdv))
  refine h.congr_deriv ?_
  unfold expr
  simp only [Pi.sub_apply,Pi.mul_apply]
  push_cast
  ring

theorem wronskian_endpoint (u v : ℝ → ℂ) :
    weightedWronskian u v (-1)=0 ∧ weightedWronskian u v 1=0 := by
  constructor <;> norm_num [weightedWronskian]

theorem wronskian_zero (c l : ℝ) (u v : ℝ → ℂ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (heu : ∀ x ∈ Icc (-1:ℝ) 1, expr c l u x=0)
    (hev : ∀ x ∈ Icc (-1:ℝ) 1, expr c l v x=0) :
    ∀ x ∈ Icc (-1:ℝ) 1, weightedWronskian u v x=0 := by
  intro x hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=x) (f:=weightedWronskian u v) (f':=fun _ => (0:ℂ))
    (fun t ht => by
      rw [Set.uIcc_of_le hx.1] at ht
      have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨ht.1,ht.2.trans hx.2⟩
      have hd := wronskian_derivative c l u v hu hv t
      rw [heu t ht',hev t ht'] at hd
      simpa using hd)
    (continuous_const.intervalIntegrable (-1) x)
  simpa [(wronskian_endpoint u v).1] using h.symm

theorem interior_wronskian_zero (c l : ℝ) (u v : ℝ → ℂ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (heu : ∀ x ∈ Icc (-1:ℝ) 1, expr c l u x=0)
    (hev : ∀ x ∈ Icc (-1:ℝ) 1, expr c l v x=0)
    (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    u x*deriv v x=deriv u x*v x := by
  have h := wronskian_zero c l u v hu hv heu hev x (Ioo_subset_Icc_self hx)
  have hp : (1-x^2:ℝ) ≠ 0 := by
    have h1 : 0 < 1-x := by linarith [hx.2]
    have h2 : 0 < 1+x := by linarith [hx.1]
    nlinarith [mul_pos h1 h2]
  have hc : ((1-x^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hp
  unfold weightedWronskian at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)

#print axioms endpoint_right
#print axioms endpoint_left
#print axioms wronskian_derivative
#print axioms wronskian_endpoint
#print axioms wronskian_zero
#print axioms interior_wronskian_zero
end Manuscript14.DLMFWronskian
