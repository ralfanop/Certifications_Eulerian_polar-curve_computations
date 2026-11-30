import Mathlib

/-! M14 §§6–7: concrete Green solutions for the unit interval, with classical
Dirichlet and mixed Dirichlet–Neumann boundary conditions. The right hand side
is an arbitrary continuous real function. This is the differential core, not
yet a claim of closed Sobolev-domain or spectral equivalence. -/
noncomputable section
namespace Manuscript14.DifferentialGreen
open MeasureTheory Set

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
def firstMoment (f : ℝ → ℝ) (x : ℝ) := primitive (fun t => t*f t) x
def green (f : ℝ → ℝ) (a x : ℝ) :=
  x*(a-primitive f x)+firstMoment f x
def dirichletSlope (f : ℝ → ℝ) := primitive f 1-firstMoment f 1
def mixedSlope (f : ℝ → ℝ) := primitive f 1
def dirichletGreen (f : ℝ → ℝ) := green f (dirichletSlope f)
def mixedGreen (f : ℝ → ℝ) := green f (mixedSlope f)

theorem primitive_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  (intervalIntegral.integral_hasStrictDerivAt_right
    (hf.intervalIntegrable 0 x) (hf.stronglyMeasurableAtFilter _ _)
    hf.continuousAt).hasDerivAt

theorem green_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (green f a) (a-primitive f x) x := by
  have h := ((hasDerivAt_id x).mul ((primitive_hasDerivAt f hf x).const_sub a)).add
    (primitive_hasDerivAt (fun t => t*f t) (continuous_id.mul hf) x)
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

theorem green_deriv (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    deriv (green f a) = fun x => a-primitive f x := by
  funext x
  exact (green_hasDerivAt f hf a x).deriv

theorem green_second (f : ℝ → ℝ) (hf : Continuous f) (a x : ℝ) :
    -deriv (deriv (green f a)) x = f x := by
  rw [green_deriv f hf a,((primitive_hasDerivAt f hf x).const_sub a).deriv]
  ring

theorem green_zero (f : ℝ → ℝ) (a : ℝ) : green f a 0 = 0 := by
  simp [green,firstMoment,primitive]

theorem dirichlet_boundary (f : ℝ → ℝ) :
    dirichletGreen f 0 = 0 ∧ dirichletGreen f 1 = 0 := by
  constructor
  · exact green_zero _ _
  · unfold dirichletGreen green dirichletSlope
    ring

theorem mixed_boundary (f : ℝ → ℝ) (hf : Continuous f) :
    mixedGreen f 0 = 0 ∧ deriv (mixedGreen f) 1 = 0 := by
  constructor
  · exact green_zero _ _
  · unfold mixedGreen mixedSlope
    rw [green_deriv f hf]
    simp

/-- A genuine Green formula on 0≤x≤1, split at the kernel's diagonal. -/
theorem dirichlet_kernel_split (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    dirichletGreen f x =
      (1-x)*(∫ t in (0:ℝ)..x, t*f t) +
      x*(∫ t in x..1, (1-t)*f t) := by
  have hi : Continuous (fun t : ℝ => (1-t)*f t) :=
    (continuous_const.sub continuous_id).mul hf
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hi.intervalIntegrable 0 x) (hi.intervalIntegrable x 1)
  have he (y : ℝ) : (∫ t in (0:ℝ)..y, (1-t)*f t) =
      primitive f y-firstMoment f y := by
    unfold firstMoment primitive
    have htf : Continuous (fun t : ℝ => t * f t) := continuous_id.mul hf
    have hsub := intervalIntegral.integral_sub (μ := volume)
      (hf.intervalIntegrable 0 y) (htf.intervalIntegrable 0 y)
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he 1,he x] at hsplit
  unfold dirichletGreen green dirichletSlope
  change _ = (1-x)*firstMoment f x+x*(∫ t in x..1,(1-t)*f t)
  linear_combination -x*hsplit

theorem mixed_kernel_split (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    mixedGreen f x =
      (∫ t in (0:ℝ)..x, t*f t) + x*(∫ t in x..1, f t) := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x 1)
  change primitive f x+(∫ t in x..1,f t)=primitive f 1 at h
  unfold mixedGreen green mixedSlope
  change _ = firstMoment f x+x*(∫ t in x..1,f t)
  linear_combination -x*h

/-- Classical homogeneous equation forces an affine function on [0,1]. -/
theorem homogeneous_affine (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u)
    (he : ∀ x ∈ Icc (0:ℝ) 1, deriv (deriv u) x = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, u x = u 0+x*deriv u 0 := by
  have h2 : ContDiff ℝ (1+1) u := by norm_num; exact hu
  have hd : ContDiff ℝ 1 (deriv u) := h2.deriv'
  have hconst (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : deriv u x = deriv u 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=x) (f:=deriv u) (f':=fun _ => (0:ℝ))
      (fun t ht => by
        rw [Set.uIcc_of_le hx.1] at ht
        have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hx.2⟩
        rw [← he t ht']
        exact (hd.differentiable one_ne_zero t).hasDerivAt)
      (continuous_const.intervalIntegrable 0 x)
    simp at h
    linarith
  intro x hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=x) (f:=u) (f':=fun _ => deriv u 0)
    (fun t ht => by
      rw [Set.uIcc_of_le hx.1] at ht
      rw [← hconst t ⟨ht.1,ht.2.trans hx.2⟩]
      exact (hu.differentiable (by norm_num) t).hasDerivAt)
    (continuous_const.intervalIntegrable 0 x)
  simp at h
  linarith

theorem homogeneous_dirichlet_unique (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u)
    (he : ∀ x ∈ Icc (0:ℝ) 1, deriv (deriv u) x = 0)
    (h0 : u 0 = 0) (h1 : u 1 = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, u x = 0 := by
  have h := homogeneous_affine u hu he 1 (by norm_num)
  have hd : deriv u 0 = 0 := by linarith
  intro x hx
  rw [homogeneous_affine u hu he x hx,h0,hd]
  ring

theorem homogeneous_mixed_unique (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u)
    (he : ∀ x ∈ Icc (0:ℝ) 1, deriv (deriv u) x = 0)
    (h0 : u 0 = 0) (h1 : deriv u 1 = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, u x = 0 := by
  have h2 : ContDiff ℝ (1+1) u := by norm_num; exact hu
  have hd : ContDiff ℝ 1 (deriv u) := h2.deriv'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (f:=deriv u) (f':=fun _ => (0:ℝ))
    (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      rw [← he t ht]
      exact (hd.differentiable one_ne_zero t).hasDerivAt)
    (continuous_const.intervalIntegrable 0 1)
  have hzero : deriv u 0 = 0 := by simp [h1] at h; linarith
  intro x hx
  rw [homogeneous_affine u hu he x hx,h0,hzero]
  ring

#print axioms primitive_hasDerivAt
#print axioms green_hasDerivAt
#print axioms green_deriv
#print axioms green_second
#print axioms green_zero
#print axioms dirichlet_boundary
#print axioms mixed_boundary
#print axioms dirichlet_kernel_split
#print axioms mixed_kernel_split
#print axioms homogeneous_affine
#print axioms homogeneous_dirichlet_unique
#print axioms homogeneous_mixed_unique
end Manuscript14.DifferentialGreen
