import Mathlib
noncomputable section
open Set
namespace Manuscript15.EWProfileStrict
theorem sinh_gt_id (x : ℝ) (hx : 0 < x) : x < Real.sinh x := by
  have hm : StrictMonoOn (fun t : ℝ => Real.sinh t-t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro t ht
    have ht' : 0 < t := by simpa [interior_Ici] using ht
    change 0 < deriv (Real.sinh - id) t
    rw [((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv]
    have h := Real.cosh_sq_sub_sinh_sq t
    have hp := Real.sinh_pos_iff.mpr ht'
    have hc := Real.cosh_pos t
    nlinarith
  have h := hm (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simpa using h
theorem sinh_log_numerator (x : ℝ) (hx : 0 < x) :
    0 < x*Real.cosh x-Real.sinh x := by
  have hm : StrictMonoOn (fun t : ℝ => t*Real.cosh t-Real.sinh t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro t ht
    have ht' : 0 < t := by simpa [interior_Ici] using ht
    change 0 < deriv (id * Real.cosh - Real.sinh) t
    rw [(((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).deriv]
    have hp := mul_pos ht' (Real.sinh_pos_iff.mpr ht')
    simpa using hp
  have h := hm (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simpa using h
def w (u : ℝ) := 2*Real.sinh (u/2)/u
theorem w_gt_one (u : ℝ) (hu : 0 < u) : 1 < w u := by
  unfold w
  apply (lt_div_iff₀ hu).2
  linarith [sinh_gt_id (u/2) (by positivity)]
theorem w_deriv (u : ℝ) (hu : u ≠ 0) :
    HasDerivAt w ((u*Real.cosh (u/2)-2*Real.sinh (u/2))/u^2) u := by
  have h := ((Real.hasDerivAt_sinh (u/2)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2
  unfold w
  convert h.div (hasDerivAt_id u) hu using 1
  · funext t
    rfl
  · simp [Function.comp_def]
    ring
theorem w_deriv_pos (u : ℝ) (hu : 0 < u) :
    0 < deriv w u := by
  rw [(w_deriv u hu.ne').deriv]
  apply div_pos _ (by positivity)
  linarith [sinh_log_numerator (u/2) (by positivity)]
def y (n : ℕ) (u : ℝ) := Real.sinh (u/2)*w u^n
theorem y_deriv (n : ℕ) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (y n)
      (Real.cosh (u/2)/2*w u^n+Real.sinh (u/2)*(n:ℝ)*w u^(n-1)*deriv w u) u := by
  have hs := (Real.hasDerivAt_sinh (u/2)).comp u ((hasDerivAt_id u).div_const 2)
  have hw := (w_deriv u hu.ne').differentiableAt.hasDerivAt
  unfold y
  convert hs.mul (hw.pow n) using 1
  · funext t
    rfl
  · simp [Function.comp_def]
    ring
theorem y_deriv_lower (n : ℕ) (u : ℝ) (hu : 0 < u) :
    Real.cosh (u/2)/2*w u^n ≤ deriv (y n) u := by
  rw [(y_deriv n u hu).deriv]
  have hw : 0 < w u := lt_trans zero_lt_one (w_gt_one u hu)
  have hs := Real.sinh_pos_iff.mpr (show 0 < u/2 by positivity)
  have hd := w_deriv_pos u hu
  have hn : 0 ≤ Real.sinh (u/2)*(n:ℝ)*w u^(n-1)*deriv w u := by positivity
  linarith
theorem slope_strict (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 < u) :
    4*(deriv (y n) u)^2 > 1+(y n u)^2 := by
  have hw := w_gt_one u hu
  have hp : 1 < w u^n := one_lt_pow₀ hw hn.ne'
  have hc := Real.cosh_pos (u/2)
  have hl := y_deriv_lower n u hu
  have hd : 0 < deriv (y n) u := lt_of_lt_of_le (by positivity) hl
  have hs : (Real.cosh (u/2)*w u^n)^2 ≤ (2*deriv (y n) u)^2 := by
    apply sq_le_sq₀ (by positivity) (by positivity) |>.2
    linarith
  have he := congrArg (fun v : ℝ => v*(w u^n)^2) (Real.cosh_sq_sub_sinh_sq (u/2))
  have hpow : 1 < (w u^n)^2 := by nlinarith [sq_nonneg (w u^n-1)]
  change 4*(deriv (y n) u)^2 > 1+(Real.sinh (u/2)*w u^n)^2
  nlinarith [hpow]
end Manuscript15.EWProfileStrict
#print axioms Manuscript15.EWProfileStrict.sinh_gt_id
#print axioms Manuscript15.EWProfileStrict.sinh_log_numerator
#print axioms Manuscript15.EWProfileStrict.w_gt_one
#print axioms Manuscript15.EWProfileStrict.w_deriv
#print axioms Manuscript15.EWProfileStrict.w_deriv_pos
#print axioms Manuscript15.EWProfileStrict.y_deriv
#print axioms Manuscript15.EWProfileStrict.y_deriv_lower
#print axioms Manuscript15.EWProfileStrict.slope_strict
