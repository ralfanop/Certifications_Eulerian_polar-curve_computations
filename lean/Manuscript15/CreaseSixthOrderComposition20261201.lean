import Manuscript15.CreaseIntegratedPhase20261201
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Set MeasureTheory
namespace Manuscript15.CreaseSixthOrderComposition20261201
open Manuscript15.CreaseUniformPhaseRemainder20261201
open Manuscript15.CreaseIntegratedPhase20261201

theorem uniform_derivative_step (R C : ℝ) (n : ℕ)
    (f f' : ℝ → ℝ) (hC : 0 ≤ C) (hz : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x, |x| ≤ R → |f' x| ≤ C*|x|^n)
    (u : ℝ) (hu : |u| ≤ R) :
    |f u| ≤ C*|u|^(n+1) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := Icc (-|u|) |u|) (C := C*|u|^n)
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      have hx' : |x| ≤ |u| := abs_le.mpr hx
      exact (hb x (hx'.trans hu)).trans (by gcongr))
    (convex_Icc (-|u|) |u|)
    (show (0:ℝ) ∈ Icc (-|u|) |u| from
      ⟨neg_nonpos.mpr (abs_nonneg u),abs_nonneg u⟩)
    (show u ∈ Icc (-|u|) |u| from ⟨neg_abs_le u,le_abs_self u⟩)
  simpa only [Real.norm_eq_abs,hz,sub_zero,pow_succ,mul_assoc] using h

theorem cosh_quadratic_fourth (R u : ℝ) (hu : |u| ≤ R) :
    |Real.cosh u-(1+u^2/2)| ≤ Real.exp R*|u|^4 := by
  refine uniform_derivative_step R (Real.exp R) 3
    (fun x => Real.cosh x-(1+x^2/2)) (fun x => Real.sinh x-x)
    (Real.exp_pos R).le (by simp) ?_ (sinh_uniform_cubic R) u hu
  intro x
  convert (Real.hasDerivAt_cosh x).sub
    ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)) using 1 <;>
    norm_num <;> ring

theorem sinh_cubic_fifth (R u : ℝ) (hu : |u| ≤ R) :
    |Real.sinh u-(u+u^3/6)| ≤ Real.exp R*|u|^5 := by
  refine uniform_derivative_step R (Real.exp R) 4
    (fun x => Real.sinh x-(x+x^3/6)) (fun x => Real.cosh x-(1+x^2/2))
    (Real.exp_pos R).le (by simp) ?_ (cosh_quadratic_fourth R) u hu
  intro x
  convert (Real.hasDerivAt_sinh x).sub
    ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)) using 1 <;>
    (try funext y) <;> (try simp only [Pi.sub_apply, id_eq]) <;> norm_num <;> ring

theorem cosh_quartic_sixth (R u : ℝ) (hu : |u| ≤ R) :
    |Real.cosh u-(1+u^2/2+u^4/24)| ≤ Real.exp R*|u|^6 := by
  refine uniform_derivative_step R (Real.exp R) 5
    (fun x => Real.cosh x-(1+x^2/2+x^4/24))
    (fun x => Real.sinh x-(x+x^3/6))
    (Real.exp_pos R).le (by simp) ?_ (sinh_cubic_fifth R) u hu
  intro x
  convert (Real.hasDerivAt_cosh x).sub
    (((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)) using 1 <;> norm_num <;> ring

theorem cos_quartic_sixth (u : ℝ) (hu : |u| ≤ 1) :
    |Real.cos u-(1-u^2/2+u^4/24)| ≤ (1/100)*|u|^6 := by
  refine uniform_derivative_step 1 (1/100) 5
    (fun x => Real.cos x-(1-x^2/2+x^4/24))
    (fun x => -(Real.sin x-(x-x^3/6))) (by norm_num) (by simp) ?_ ?_ u hu
  · intro x
    convert (Real.hasDerivAt_cos x).sub
      (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)) using 1 <;> norm_num <;> ring
  · intro x hx
    rw [abs_neg]
    calc
      _ ≤ |x|^5/100 := Real.sin_bound hx
      _ = _ := by ring

theorem phase_linear_bound (k u : ℝ) (hk : 0 ≤ k) :
    |phase k u| ≤ k*|u| := by
  have hb : ∀ t ∈ uIoc (0:ℝ) u, ‖kernel k t‖ ≤ k := by
    intro t _
    unfold kernel
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hk (Real.sqrt_nonneg _))]
    have hs : 1 ≤ Real.sqrt (1+(1+k^2)*(Real.sinh t)^2) := by
      calc
        1 = Real.sqrt 1 := by simp
        _ ≤ _ := Real.sqrt_le_sqrt (by
          have h : 0 ≤ (1+k^2)*(Real.sinh t)^2 := by positivity
          linarith)
    exact div_le_self hk hs
  simpa only [phase,Real.norm_eq_abs,sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hb)

theorem cos_local_lipschitz (D x y : ℝ) (hx : |x| ≤ D) (hy : |y| ≤ D) :
    |Real.cos y-Real.cos x| ≤ D*|y-x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cos) (f' := fun t => -Real.sin t) (s := Icc (-D) D) (C := D)
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs,abs_neg]
      exact Real.abs_sin_le_abs.trans (abs_le.mpr ht))
    (convex_Icc (-D) D) (abs_le.mp hx) (abs_le.mp hy)
  simpa only [Real.norm_eq_abs] using h

theorem actual_phase_cos_comparison (K k u : ℝ)
    (hk : 0 ≤ k) (hkK : k ≤ K) (hu : |u| ≤ 1) :
    |Real.cos (phase k u)-Real.cos (k*u-k*(1+k^2)*u^3/6)| ≤
      (K+coeff K 1)*coeff K 1*|u|^6 := by
  let p := k*u-k*(1+k^2)*u^3/6
  let c := coeff K 1
  change |Real.cos (phase k u)-Real.cos p| ≤ (K+c)*c*|u|^6
  have hK : 0 ≤ K := hk.trans hkK
  have hc : 0 ≤ c := by dsimp [c,coeff]; positivity
  have hE : |phase k u-p| ≤ c*|u|^5 := integrated_uniform_fifth K 1 k u hk hkK hu
  have hq : |phase k u| ≤ K*|u| := (phase_linear_bound k u hk).trans
    (mul_le_mul_of_nonneg_right hkK (abs_nonneg u))
  have hp5 : |u|^5 ≤ |u| := by
    calc
      _ = |u| * |u|^4 := by ring
      _ ≤ |u| * (1:ℝ)^4 := by gcongr
      _ = _ := by ring
  have hp : |p| ≤ (K+c)*|u| := by
    calc
      |p| = |phase k u-(phase k u-p)| := by congr 1 <;> ring
      _ ≤ |phase k u| + |phase k u-p| := abs_sub _ _
      _ ≤ K*|u| + c*|u|^5 := add_le_add hq hE
      _ ≤ K*|u| + c*|u| := add_le_add (le_refl (K * |u|)) (mul_le_mul_of_nonneg_left hp5 hc)
      _ = _ := by ring
  have hq' : |phase k u| ≤ (K+c)*|u| :=
    hq.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u))
  calc
    _ ≤ ((K+c)*|u|)*|phase k u-p| :=
      cos_local_lipschitz ((K+c)*|u|) p (phase k u) hp hq'
    _ ≤ ((K+c)*|u|)*(c*|u|^5) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

def quarticTail (k a u : ℝ) : ℝ :=
  -a^2/2-k^3*a/6+k^2*a^2*u^2/4-k*a^3*u^4/6+a^4*u^6/24

theorem exact_composed_polynomial_tail (k u : ℝ) :
    let a := k*(1+k^2)/6
    let p := k*u-a*u^3
    let h := 1+u^2/2+u^4/24
    h*(1-p^2/2+p^4/24)-1-(1-k^2)*u^2/2-
      (1-2*k^2+5*k^4)*u^4/24 =
      u^6*((k*a+k^4/24)/2-k^2/48+
        (k*a+k^4/24)*u^2/24+h*quarticTail k a u) := by
  dsimp [quarticTail]
  ring

end Manuscript15.CreaseSixthOrderComposition20261201

#print axioms Manuscript15.CreaseSixthOrderComposition20261201.uniform_derivative_step
#print axioms Manuscript15.CreaseSixthOrderComposition20261201.cosh_quadratic_fourth
#print axioms Manuscript15.CreaseSixthOrderComposition20261201.sinh_cubic_fifth
#print axioms Manuscript15.CreaseSixthOrderComposition20261201.cosh_quartic_sixth
#print axioms Manuscript15.CreaseSixthOrderComposition20261201.cos_quartic_sixth
#print axioms Manuscript15.CreaseSixthOrderComposition20261201.phase_linear_bound
#print axioms Manuscript15.CreaseSixthOrderComposition20261201.cos_local_lipschitz
#print axioms Manuscript15.CreaseSixthOrderComposition20261201.actual_phase_cos_comparison
#print axioms Manuscript15.CreaseSixthOrderComposition20261201.exact_composed_polynomial_tail
