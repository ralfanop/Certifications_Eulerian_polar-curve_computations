import M15_Jost522_RadiusGeometry
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! A smooth, everywhere-defined form of the exact order-two Eulerian profile.
The integral representation eliminates the removable singularity at zero. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Interval
namespace M15.Jost522.Fredholm.Eulerian

abbrev s : ℝ := Real.sqrt 2

theorem s_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)
theorem s_sq : s^2 = 2 := Real.sq_sqrt (by norm_num)

def F (u t : ℝ) : ℝ := 2 * Real.sinh (u*t/s)
def F1 (u t : ℝ) : ℝ := 2*(t/s)*Real.cosh (u*t/s)
def F2 (u t : ℝ) : ℝ := 2*(t/s)^2*Real.sinh (u*t/s)

theorem F_deriv (u t : ℝ) : HasDerivAt (fun u => F u t) (F1 u t) u := by
  have h := (((hasDerivAt_id u).mul_const t).div_const s).sinh.const_mul 2
  convert h using 1
  simp [F,F1]
  ring

theorem F1_deriv (u t : ℝ) : HasDerivAt (fun u => F1 u t) (F2 u t) u := by
  have h := (((hasDerivAt_id u).mul_const t).div_const s).cosh.const_mul (2*(t/s))
  convert h using 1
  simp [F1,F2]
  ring

theorem F_cont : Continuous (fun a : ℝ × ℝ => F a.1 a.2) := by unfold F; fun_prop
theorem F1_cont : Continuous (fun a : ℝ × ℝ => F1 a.1 a.2) := by unfold F1; fun_prop
theorem F2_cont : Continuous (fun a : ℝ × ℝ => F2 a.1 a.2) := by unfold F2; fun_prop

-- Generic compact-parameter differentiation, with the uniform bound actually constructed.
theorem integral_param_deriv (G G' : ℝ → ℝ → ℝ)
    (hG : Continuous (fun a : ℝ × ℝ => G a.1 a.2))
    (hG' : Continuous (fun a : ℝ × ℝ => G' a.1 a.2))
    (hd : ∀ u t, HasDerivAt (fun u => G u t) (G' u t) u) (u : ℝ) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..1, G u t) (∫ t in (0 : ℝ)..1, G' u t) u := by
  let K := Icc (u-1) (u+1) ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.bddAbove_image hG'.norm.continuousOn
  have hc (g : ℝ → ℝ → ℝ) (hg : Continuous (fun a : ℝ × ℝ => g a.1 a.2)) (x : ℝ) :
      Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ε := 1) (bound := fun _ => C) (μ := volume) (by norm_num)
    (Eventually.of_forall fun x => (hc G hG x).aestronglyMeasurable)
    ((hc G hG u).intervalIntegrable 0 1)
    (hc G' hG' u).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2
  · exact ae_of_all _ fun t ht x hx => by
      apply hC
      refine ⟨(x,t),?_,rfl⟩
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨ht.1.le,ht.2⟩⟩
  · exact ae_of_all _ fun t _ x _ => hd x t

def f (u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, F u t
def f1 (u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, F1 u t
def f2 (u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, F2 u t

theorem f_deriv (u : ℝ) : HasDerivAt f (f1 u) u :=
  integral_param_deriv F F1 F_cont F1_cont F_deriv u
theorem f1_deriv (u : ℝ) : HasDerivAt f1 (f2 u) u :=
  integral_param_deriv F1 F2 F1_cont F2_cont F1_deriv u

theorem f_cont : Continuous f := continuous_iff_continuousAt.mpr fun u => (f_deriv u).continuousAt
theorem f1_cont : Continuous f1 := continuous_iff_continuousAt.mpr fun u => (f1_deriv u).continuousAt
theorem f2_cont : Continuous f2 := by
  have h3 : Continuous (fun a : ℝ × ℝ => 2*(a.2/s)^3*Real.cosh (a.1*a.2/s)) := by fun_prop
  have hd (u t : ℝ) : HasDerivAt (fun u => F2 u t) (2*(t/s)^3*Real.cosh (u*t/s)) u := by
    have h := (((hasDerivAt_id u).mul_const t).div_const s).sinh.const_mul (2*(t/s)^2)
    convert h using 1
    simp [F2]
    ring
  exact continuous_iff_continuousAt.mpr fun u => (integral_param_deriv F2 _ F2_cont h3 hd u).continuousAt

theorem f_zero : f 0 = 0 := by simp [f,F]

theorem f_odd (u : ℝ) : f (-u) = - f u := by
  unfold f
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  simp [F,neg_mul,neg_div,Real.sinh_neg]

theorem f1_even (u : ℝ) : f1 (-u) = f1 u := by
  unfold f1
  apply intervalIntegral.integral_congr
  intro t ht
  simp [F1,neg_mul,neg_div,Real.cosh_neg]

theorem f2_odd (u : ℝ) : f2 (-u) = -f2 u := by
  unfold f2
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  simp [F2,neg_mul,neg_div,Real.sinh_neg]

theorem f1_bound (u : ℝ) : 1/s ≤ f1 u := by
  have h : (∫ t in (0:ℝ)..1, 2*(t/s)) ≤ ∫ t in (0:ℝ)..1, F1 u t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by fun_prop : Continuous (fun t : ℝ => 2*(t/s))).intervalIntegrable _ _
    · exact (F1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · intro t ht
      unfold F1
      exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (div_nonneg ht.1 s_pos.le)) (Real.one_le_cosh _)
  have he : (∫ t in (0:ℝ)..1, 2*(t/s)) = 1/s := by
    have hd (t : ℝ) : HasDerivAt (fun t => t^2/s) (2*(t/s)) t := by
      convert ((hasDerivAt_id t).pow 2).div_const s using 1
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
    · norm_num
    · exact (by fun_prop : Continuous (fun t : ℝ => 2*(t/s))).intervalIntegrable _ _
  simpa only [f1,he] using h

theorem f1_pos (u : ℝ) : 0 < f1 u := (one_div_pos.mpr s_pos).trans_le (f1_bound u)

theorem f_strictMono : StrictMono f :=
  strictMono_of_deriv_pos (fun u => by rw [(f_deriv u).deriv]; exact f1_pos u)

theorem f_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  rw [← f_zero]
  exact f_strictMono.monotone hu

theorem f_pos {u : ℝ} (hu : 0 < u) : 0 < f u := by
  rw [← f_zero]
  exact f_strictMono hu

theorem f2_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f2 u := by
  unfold f2
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  unfold F2
  apply mul_nonneg (by positivity)
  exact Real.sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg hu ht.1) s_pos.le)

theorem f_f2_nonneg (u : ℝ) : 0 ≤ f u*f2 u := by
  rcases le_total 0 u with hu|hu
  · exact mul_nonneg (f_nonneg hu) (f2_nonneg hu)
  · have hn := mul_nonneg (f_nonneg (neg_nonneg.mpr hu)) (f2_nonneg (neg_nonneg.mpr hu))
    rwa [f_odd,f2_odd,neg_mul_neg] at hn

theorem f_formula (u : ℝ) (hu : u ≠ 0) :
    f u = 2*Real.sinh (u/(2*s))^2/(u/(2*s)) := by
  have hd (t : ℝ) : HasDerivAt (fun t => (2*s/u)*Real.cosh (u*t/s)) (F u t) t := by
    have hs := ((((hasDerivAt_id t).const_mul u).div_const s).cosh).const_mul (2*s/u)
    convert hs using 1
    unfold F
    field_simp [hu,s_pos.ne']
    ring
  unfold f
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · rw [mul_one,mul_zero,zero_div,Real.cosh_zero]
    rw [show u/s = 2*(u/(2*s)) by ring]
    rw [Real.cosh_two_mul]
    have hh := Real.cosh_sq_sub_sinh_sq (u/(2*s))
    rw [show Real.cosh (u / (2 * s)) ^ 2 + Real.sinh (u / (2 * s)) ^ 2 = 1 + 2*Real.sinh (u / (2 * s)) ^ 2 by linarith]
    field_simp [hu,s_pos.ne']
    ring
  · exact (F_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

def h (u : ℝ) := 1+(f u)^2
def hp (u : ℝ) := 2*f u*f1 u
def hpp (u : ℝ) := 2*(f1 u)^2+2*f u*f2 u

theorem h_formula (u : ℝ) (hu : u ≠ 0) :
    h u = 1+4*Real.sinh (u/(2*s))^4/(u/(2*s))^2 := by
  rw [h,f_formula u hu]
  ring

theorem h_zero : h 0 = 1 := by simp [h,f_zero]
theorem hp_zero : hp 0 = 0 := by simp [hp,f_zero]

theorem h_ge_one (u : ℝ) : 1 ≤ h u := by exact le_add_of_nonneg_right (sq_nonneg _)

theorem h_deriv (u : ℝ) : HasDerivAt h (hp u) u := by
  convert ((f_deriv u).pow 2).const_add 1 using 1
  simp [hp]

theorem hp_deriv (u : ℝ) : HasDerivAt hp (hpp u) u := by
  convert ((f_deriv u).mul (f1_deriv u)).const_mul 2 using 1
  · funext y
    unfold hp
    ring
  · unfold hpp
    ring

theorem hp_pos {u : ℝ} (hu : 0 < u) : 0 < hp u := by exact mul_pos (mul_pos (by norm_num) (f_pos hu)) (f1_pos u)

theorem hpp_ge_one (u : ℝ) : 1 ≤ hpp u := by
  have hs : (1/s)^2 = 1/2 := by rw [div_pow,s_sq]; norm_num
  have hf := pow_le_pow_left₀ (one_div_nonneg.mpr s_pos.le) (f1_bound u) 2
  rw [hs] at hf
  unfold hpp
  nlinarith [f_f2_nonneg u]

theorem h_even (u : ℝ) : h (-u) = h u := by simp [h,f_odd]
theorem hp_odd (u : ℝ) : hp (-u) = -hp u := by simp [hp,f_odd,f1_even]
theorem hpp_even (u : ℝ) : hpp (-u) = hpp u := by simp [hpp,f1_even,f_odd,f2_odd]

-- This weaker curvature inequality suffices for Proposition 21.5; it is not the
-- stronger coefficient bound N ≥ u⁴/192 of Lemma 21.1.
theorem curvature_lower (u : ℝ) : 1 ≤ 2*h u*hpp u-(1+hp u^2) := by
  have hf : (1/s)^2 = 1/2 := by rw [div_pow,s_sq]; norm_num
  have hf1 := pow_le_pow_left₀ (one_div_nonneg.mpr s_pos.le) (f1_bound u) 2
  rw [hf] at hf1
  have hc : 0 ≤ (1+(f u)^2)*(f u*f2 u) :=
    mul_nonneg (by positivity) (f_f2_nonneg u)
  unfold h hp hpp
  nlinarith [hc]

end M15.Jost522.Fredholm.Eulerian
