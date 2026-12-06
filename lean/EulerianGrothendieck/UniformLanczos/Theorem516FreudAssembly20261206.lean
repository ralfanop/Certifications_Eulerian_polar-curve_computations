import UniformLanczos.Theorem516SmoothFreud20261206
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Finset Metric Filter MeasureTheory
open scoped Topology ContDiff
open EulerianBridge.Saddle
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.Theorem515CanonicalParity20261206
open UniformLanczos.Theorem516SmoothFreud20261206
namespace UniformLanczos.Theorem516FreudAssembly20261206

theorem primitive_matches (η : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (x : ℝ) (hx : |x|≤η.rIn) :
    leadingPrimitive η x = UniformLanczos.Ip x := by
  have hr : η.rIn<1/2 := η.rIn_lt_rOut.trans hη
  have hd (y : ℝ) (hy : y ∈ Set.uIcc (0:ℝ) x) :
      HasDerivAt UniformLanczos.Ip (Theorem516SmoothFreud20261206.slope η y) y := by
    have hy' : |y|≤η.rIn := by
      apply abs_le.mpr
      rcases Set.mem_uIcc.mp hy with h|h
      · exact ⟨by linarith [η.rIn_pos],h.2.trans (abs_le.mp hx).2⟩
      · exact ⟨(abs_le.mp hx).1.trans h.1,by linarith [η.rIn_pos]⟩
    have hp : y ∈ Set.Ioo (-(1/2):ℝ) (1/2) := abs_lt.mp (hy'.trans_lt hr)
    have he : η y=1 := η.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]; exact hy')
    have hs : Theorem516SmoothFreud20261206.slope η y = deriv UniformLanczos.Ip y := by simp [Theorem516SmoothFreud20261206.slope,he]
    rw [hs]
    change HasDerivAt EulerianBridge.Saddle.UL.Ip (deriv EulerianBridge.Saddle.UL.Ip y) y
    exact (hasDerivAt_Ip hp).differentiableAt.hasDerivAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((slope_smooth η hη).continuous.intervalIntegrable 0 x)
  simpa only [leadingPrimitive,UniformLanczos.Ip_zero,sub_zero] using h

/-- Odd symmetrization of the primitive preserves its positive Theorem516SmoothFreud20261206.slope,
and the outer cutoff gives the compactly supported leading test term. -/
def oddPrimitive (η : ContDiffBump (0:ℝ)) (x : ℝ) : ℝ :=
  (leadingPrimitive η x-leadingPrimitive η (-x))/2

def extension (η χ : ContDiffBump (0:ℝ)) (q : ℕ) (x : ℝ) : ℝ :=
  if q=0 then χ x*oddPrimitive η x else η x*canonicalF q x

theorem extension_smooth (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (q : ℕ) : ContDiff ℝ ∞ (extension η χ q) := by
  unfold extension
  by_cases hq : q=0
  · simp only [if_pos hq]
    apply χ.contDiff.mul
    unfold oddPrimitive
    exact ((leading_primitive_smooth η hη).sub
      ((leading_primitive_smooth η hη).comp contDiff_id.neg)).div_const 2
  · simp only [if_neg hq]
    exact cutoff_canonical_smooth q η hη

theorem extension_odd (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (q : ℕ) (x : ℝ) : extension η χ q (-x) = -extension η χ q x := by
  by_cases hq : q=0
  · simp only [extension,if_pos hq,χ.neg,oddPrimitive,neg_neg]
    ring
  · simpa only [extension,if_neg hq] using cutoff_canonical_odd q η hη x

theorem extension_literal (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (hχ : 1<χ.rIn) (q : ℕ) (x : ℝ) (hx : |x|≤η.rIn) :
    extension η χ q x = canonicalF q x := by
  have hx' : |x|<1/2 := hx.trans_lt (η.rIn_lt_rOut.trans hη)
  have he : η x=1 := η.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]; exact hx)
  have heχ : χ x=1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact hx'.le.trans (by linarith : (1/2:ℝ)≤χ.rIn))
  by_cases hq : q=0
  · subst q
    have ho := canonical_coeff_odd 0 (abs_lt.mp hx')
    rw [canonical_f_zero,canonical_f_zero] at ho
    change UniformLanczos.Ip (-x) = -UniformLanczos.Ip x at ho
    rw [extension, if_pos rfl, heχ, one_mul, canonical_f_zero]
    change oddPrimitive η x = UniformLanczos.Ip x
    unfold oddPrimitive
    rw [primitive_matches η hη x hx,
      primitive_matches η hη (-x) (by simpa only [abs_neg] using hx), ho]
    ring
  · simp [extension,hq,he]

theorem extension_support (η χ : ContDiffBump (0:ℝ)) (q : ℕ) (x : ℝ)
    (hx : max η.rOut χ.rOut ≤ |x|) : extension η χ q x = 0 := by
  have h1 : η x=0 := η.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero]; exact (le_max_left _ _).trans hx)
  have h2 : χ x=0 := χ.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero]; exact (le_max_right _ _).trans hx)
  by_cases hq : q=0 <;> simp [extension,hq,h1,h2]

theorem leading_extension_positive (η χ : ContDiffBump (0:ℝ))
    (hη : η.rOut<1/2) (hχ : 1<χ.rIn)
    (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    0<deriv (extension η χ 0) x := by
  have hp := leading_primitive_derivative η hη x
  have hn := (leading_primitive_derivative η hη (-x)).comp x (hasDerivAt_neg x)
  have hd : HasDerivAt (oddPrimitive η) ((Theorem516SmoothFreud20261206.slope η x+Theorem516SmoothFreud20261206.slope η (-x))/2) x := by
    convert (hp.sub hn).div_const 2 using 1 <;> simp [oddPrimitive,Function.comp_def] <;> ring
  have hx' : x ∈ Metric.ball (0:ℝ) χ.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hx).trans_lt hχ
  have hEq : extension η χ 0 =ᶠ[𝓝 x] oddPrimitive η := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx'] with y hy
    change χ y=1 at hy
    simp [extension,hy]
  rw [(hd.congr_of_eventuallyEq hEq).deriv]
  exact div_pos (add_pos (slope_positive η hη x) (slope_positive η hη (-x))) (by norm_num)

def finiteFreud (η χ : ContDiffBump (0:ℝ)) (n : ℕ) (h x : ℝ) : ℝ :=
  extension η χ 0 x+∑ k ∈ range n,h^(k+1)*extension η χ (k+1) x

theorem finite_freud_literal (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (hχ : 1<χ.rIn) (n : ℕ) (h x : ℝ) (hx : |x|≤η.rIn) :
    finiteFreud η χ n h x = ∑ q ∈ range (n+1),h^q*canonicalF q x := by
  unfold finiteFreud
  simp_rw [extension_literal η χ hη hχ _ x hx]
  rw [Finset.sum_range_succ']
  simp <;> ring

/-- The finite exact Freud symbol is strictly monotone throughout the
whole spectral interval, for a common positive small-h threshold. -/
theorem finite_freud_monotone (η χ : ContDiffBump (0:ℝ))
    (hη : η.rOut<1/2) (hχ : 1<χ.rIn) (n : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : ℝ, 0≤h → h≤δ →
      StrictMonoOn (finiteFreud η χ n h) (Set.Icc (-1:ℝ) 1) := by
  let K := Set.Icc (-1:ℝ) 1
  have hc (q : ℕ) : Continuous (deriv (extension η χ q)) :=
    (contDiff_infty_iff_deriv.mp (extension_smooth η χ hη q)).2.continuous
  have hdiff (q : ℕ) : Differentiable ℝ (extension η χ q) :=
    (contDiff_infty_iff_deriv.mp (extension_smooth η χ hη q)).1
  obtain ⟨a,ha,hmin⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_isMinOn
    (show K.Nonempty from ⟨0,by norm_num [K]⟩) (hc 0).continuousOn
  let l := deriv (extension η χ 0) a
  have hl : 0<l := leading_extension_positive η χ hη hχ a ha
  let G : ℝ → ℝ := fun x => ∑ k ∈ range n,|deriv (extension η χ (k+1)) x|
  have hG : Continuous G := continuous_finset_sum _ (fun k _ => (hc (k+1)).abs)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hG.continuousOn
  let δ := min 1 (l/(2*(|D|+1)))
  refine ⟨δ,lt_min zero_lt_one (div_pos hl (by positivity)),?_⟩
  intro h hh hhδ
  have hh1 : h≤1 := hhδ.trans (min_le_left _ _)
  have hh2 : h≤l/(2*(|D|+1)) := hhδ.trans (min_le_right _ _)
  have hcF : Continuous (finiteFreud η χ n h) :=
    ((extension_smooth η χ hη 0).continuous).add
      (continuous_finset_sum _ (fun k _ => continuous_const.mul (extension_smooth η χ hη (k+1)).continuous))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcF.continuousOn
  intro x hx
  have hx' : x ∈ K := interior_subset hx
  have hder : HasDerivAt (finiteFreud η χ n h)
      (deriv (extension η χ 0) x+∑ k ∈ range n,h^(k+1)*deriv (extension η χ (k+1)) x) x :=
    ((hdiff 0 x).hasDerivAt).add (HasDerivAt.fun_sum (fun k _ => ((hdiff (k+1) x).hasDerivAt).const_mul _))
  rw [hder.deriv]
  let R := ∑ k ∈ range n,h^(k+1)*deriv (extension η χ (k+1)) x
  have hG0 : 0≤G x := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hB := hD x hx'
  rw [Real.norm_eq_abs,abs_of_nonneg hG0] at hB
  have hR : |R|≤l/2 := by
    calc
      _ ≤ ∑ k ∈ range n,|h^(k+1)*deriv (extension η χ (k+1)) x| := by
        simpa only [R,Real.norm_eq_abs] using (norm_sum_le (range n)
          (fun k => h^(k+1)*deriv (extension η χ (k+1)) x))
      _ ≤ ∑ k ∈ range n,h*|deriv (extension η χ (k+1)) x| := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_pow,abs_of_nonneg hh]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using (pow_le_pow_of_le_one hh hh1 (show 1≤k+1 by omega)))
          (abs_nonneg _)
      _ = h*G x := by unfold G; rw [Finset.mul_sum]
      _ ≤ h*|D| := mul_le_mul_of_nonneg_left (hB.trans (le_abs_self _)) hh
      _ ≤ h*(|D|+1) := mul_le_mul_of_nonneg_left (by linarith) hh
      _ ≤ l/2 := by
        have ht := (le_div_iff₀ (by positivity : 0 < 2*(|D|+1))).mp hh2
        linarith
  have hL : l≤deriv (extension η χ 0) x := hmin hx'
  change 0<deriv (extension η χ 0) x+R
  linarith [(abs_le.mp hR).1]

end UniformLanczos.Theorem516FreudAssembly20261206
#print axioms UniformLanczos.Theorem516FreudAssembly20261206.primitive_matches
#print axioms UniformLanczos.Theorem516FreudAssembly20261206.extension_smooth
#print axioms UniformLanczos.Theorem516FreudAssembly20261206.extension_odd
#print axioms UniformLanczos.Theorem516FreudAssembly20261206.extension_literal
#print axioms UniformLanczos.Theorem516FreudAssembly20261206.extension_support
#print axioms UniformLanczos.Theorem516FreudAssembly20261206.leading_extension_positive
#print axioms UniformLanczos.Theorem516FreudAssembly20261206.finite_freud_literal
#print axioms UniformLanczos.Theorem516FreudAssembly20261206.finite_freud_monotone
