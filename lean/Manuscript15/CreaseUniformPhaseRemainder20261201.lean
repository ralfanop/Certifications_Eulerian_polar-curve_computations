import Manuscript15.CreaseAnalyticKernel20261127
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform analytic remainder for the actual reparametrized phase
kernel. The phase integral and cosh-cos sixth-order remainder still
require the integration and composition steps. -/

noncomputable section
open Set
namespace Manuscript15.CreaseUniformPhaseRemainder20261201
open Manuscript15.CreaseAnalyticKernel20261127

theorem cosh_uniform_bound (R x : ℝ) (hx : |x| ≤ R) :
    |Real.cosh x| ≤ Real.exp R := by
  have h1 : Real.exp x ≤ Real.exp R := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
  have h2 : Real.exp (-x) ≤ Real.exp R := Real.exp_le_exp.mpr ((neg_le_abs x).trans hx)
  rw [abs_of_nonneg (Real.cosh_pos x).le,Real.cosh_eq]
  linarith

theorem sinh_uniform_linear (R u : ℝ) (hu : |u| ≤ R) :
    |Real.sinh u| ≤ Real.exp R * |u| := by
  let s : Set ℝ := Icc (-R) R
  have hR : 0 ≤ R := (abs_nonneg u).trans hu
  have hz : (0:ℝ) ∈ s := ⟨by linarith,hR⟩
  have hx : u ∈ s := abs_le.mp hu
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sinh) (f' := Real.cosh) (s := s) (C := Real.exp R)
    (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt)
    (fun x hx => by simpa [Real.norm_eq_abs] using cosh_uniform_bound R x (abs_le.mpr hx))
    (convex_Icc (-R) R) hz hx
  simpa [Real.norm_eq_abs] using h

theorem cosh_uniform_quadratic (R u : ℝ) (hu : |u| ≤ R) :
    |Real.cosh u - 1| ≤ Real.exp R * |u|^2 := by
  let s : Set ℝ := Icc (-|u|) |u|
  have hz : (0:ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg u),abs_nonneg u⟩
  have hx : u ∈ s := ⟨neg_abs_le u,le_abs_self u⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cosh) (f' := Real.sinh) (s := s) (C := Real.exp R * |u|)
    (fun x _ => (Real.hasDerivAt_cosh x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      have hx' : |x| ≤ |u| := abs_le.mpr hx
      exact (sinh_uniform_linear R x (hx'.trans hu)).trans
        (mul_le_mul_of_nonneg_left hx' (Real.exp_pos R).le))
    (convex_Icc (-|u|) |u|) hz hx
  simpa [Real.norm_eq_abs,pow_two,mul_assoc] using h

theorem sinh_uniform_cubic (R u : ℝ) (hu : |u| ≤ R) :
    |Real.sinh u-u| ≤ Real.exp R * |u|^3 := by
  let s : Set ℝ := Icc (-|u|) |u|
  have hz : (0:ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg u),abs_nonneg u⟩
  have hx : u ∈ s := ⟨neg_abs_le u,le_abs_self u⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Real.sinh x-x) (f' := fun x => Real.cosh x-1)
    (s := s) (C := Real.exp R * |u|^2)
    (fun x _ => ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      have hx' : |x| ≤ |u| := abs_le.mpr hx
      exact (cosh_uniform_quadratic R x (hx'.trans hu)).trans
        (by gcongr))
    (convex_Icc (-|u|) |u|) hz hx
  simpa [Real.norm_eq_abs,pow_succ,mul_assoc] using h

theorem sinh_square_uniform_fourth (R u : ℝ) (hu : |u| ≤ R) :
    |(Real.sinh u)^2-u^2| ≤ Real.exp R*(Real.exp R+1)*|u|^4 := by
  rw [show (Real.sinh u)^2-u^2=(Real.sinh u-u)*(Real.sinh u+u) by ring,abs_mul]
  have hsum : |Real.sinh u+u| ≤ (Real.exp R+1)*|u| := by
    calc
      _ ≤ |Real.sinh u|+|u| := abs_add_le _ _
      _ ≤ _ := by linarith [sinh_uniform_linear R u hu]
  calc
    _ ≤ (Real.exp R*|u|^3)*((Real.exp R+1)*|u|) :=
      mul_le_mul (sinh_uniform_cubic R u hu) hsum (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem uniform_actual_kernel (K R k u : ℝ) (hk : 0 ≤ k) (hkK : k ≤ K) (hu : |u| ≤ R) :
    |k/Real.sqrt (1+(1+k^2)*(Real.sinh u)^2)-k+k*(1+k^2)*u^2/2| ≤
      ((3*K/8)*(1+K^2)^2*(Real.exp R)^4+
        (K*(1+K^2)/2)*Real.exp R*(Real.exp R+1))*|u|^4 := by
  have hK : 0 ≤ K := hk.trans hkK
  have h := actual_phase_kernel_bound k u hk
  have he : k/Real.sqrt (1+(1+k^2)*(Real.sinh u)^2)-k+k*(1+k^2)*u^2/2 =
      (k/Real.sqrt (1+(1+k^2)*(Real.sinh u)^2)-k+k*(1+k^2)*(Real.sinh u)^2/2)
      - (k*(1+k^2)/2)*((Real.sinh u)^2-u^2) := by ring
  rw [he]
  have hs4 : (Real.sinh u)^4 ≤ (Real.exp R)^4*|u|^4 := by
    calc
      _ = |Real.sinh u|^4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
      _ ≤ (Real.exp R*|u|)^4 := by gcongr; exact sinh_uniform_linear R u hu
      _ = _ := by ring
  have hA : (3*k/8)*(1+k^2)^2 ≤ (3*K/8)*(1+K^2)^2 := by gcongr
  have hB : k*(1+k^2)/2 ≤ K*(1+K^2)/2 := by gcongr
  calc
    _ ≤ |k/Real.sqrt (1+(1+k^2)*(Real.sinh u)^2)-k+
        k*(1+k^2)*(Real.sinh u)^2/2| +
        |(k*(1+k^2)/2)*((Real.sinh u)^2-u^2)| := abs_sub _ _
    _ ≤ (3*k/8)*(1+k^2)^2*(Real.sinh u)^4+
        (k*(1+k^2)/2)*(Real.exp R*(Real.exp R+1)*|u|^4) := by
      rw [abs_of_nonneg h.1,abs_mul,abs_of_nonneg (by positivity : 0 ≤ k*(1+k^2)/2)]
      exact add_le_add h.2 (mul_le_mul_of_nonneg_left (sinh_square_uniform_fourth R u hu) (by positivity))
    _ ≤ (3*K/8)*(1+K^2)^2*((Real.exp R)^4*|u|^4)+
        (K*(1+K^2)/2)*(Real.exp R*(Real.exp R+1)*|u|^4) := by
      exact add_le_add (mul_le_mul hA hs4 (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right hB (by positivity))
    _ = _ := by ring

end Manuscript15.CreaseUniformPhaseRemainder20261201

#print axioms Manuscript15.CreaseUniformPhaseRemainder20261201.cosh_uniform_bound
#print axioms Manuscript15.CreaseUniformPhaseRemainder20261201.sinh_uniform_linear
#print axioms Manuscript15.CreaseUniformPhaseRemainder20261201.cosh_uniform_quadratic
#print axioms Manuscript15.CreaseUniformPhaseRemainder20261201.sinh_uniform_cubic
#print axioms Manuscript15.CreaseUniformPhaseRemainder20261201.sinh_square_uniform_fourth
#print axioms Manuscript15.CreaseUniformPhaseRemainder20261201.uniform_actual_kernel
