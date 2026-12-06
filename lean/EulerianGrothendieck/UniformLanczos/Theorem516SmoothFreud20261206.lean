import UniformLanczos.Theorem515CanonicalParity20261206
import UniformLanczos.Theorem515HolomorphicCoefficients20261206
import UniformLanczos.Theorem516SmoothProfiles20261206
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Finset Metric Filter MeasureTheory
open scoped Topology ContDiff
open EulerianBridge.Saddle
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.Theorem516AnalyticProfiles20261205
open UniformLanczos.Theorem515CanonicalParity20261206
open UniformLanczos.Theorem515HolomorphicCoefficients20261206
namespace UniformLanczos.Theorem516SmoothFreud20261206

/-- Smooth cut-off of the literal potential coefficient. The support
stays strictly inside the analytic interval; no global analyticity of
the totalized canonical function is used. -/
theorem cutoff_canonical_smooth (q : ℕ) (η : ContDiffBump (0:ℝ))
    (hη : η.rOut < 1/2) :
    ContDiff ℝ ∞ (fun x => η x*canonicalF q x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)
  · exact η.contDiffAt.mul ((canonical_real_analytic q x hx).contDiffAt)
  · have hx' : η.rOut < dist x (0:ℝ) := by
      rw [Real.dist_eq,sub_zero]
      have h := not_lt.mp (fun h : |x| < 1/2 => hx (abs_lt.mp h))
      exact hη.trans_le h
    have he : (fun y : ℝ => (0:ℝ)) =ᶠ[𝓝 x] fun y => η y*canonicalF q y := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx'] with y hy
      change η.rOut < dist y (0:ℝ) at hy
      rw [η.zero_of_le_dist (le_of_lt hy),zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he.symm

theorem cutoff_canonical_odd (q : ℕ) (η : ContDiffBump (0:ℝ))
    (hη : η.rOut < 1/2) (x : ℝ) :
    η (-x)*canonicalF q (-x) = -(η x*canonicalF q x) := by
  rw [η.neg]
  by_cases hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)
  · rw [canonical_coeff_odd q hx,mul_neg]
  · have hn : η.rOut ≤ dist x (0:ℝ) := by
      rw [Real.dist_eq,sub_zero]
      exact hη.le.trans (not_lt.mp (fun h : |x| < 1/2 => hx (abs_lt.mp h)))
    rw [η.zero_of_le_dist hn,zero_mul,zero_mul,neg_zero]

/-- The positive smooth extension of I'' is constructed by mixing
the exact derivative on the compact inner interval with the constant
one outside. Positivity is preserved globally by convexity. -/
def slope (η : ContDiffBump (0:ℝ)) (x : ℝ) : ℝ :=
  η x*deriv UniformLanczos.Ip x+(1-η x)

theorem slope_positive (η : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2) (x : ℝ) :
    0<slope η x := by
  by_cases hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)
  · have hp : 0<deriv UniformLanczos.Ip x := by
      change 0 < deriv EulerianBridge.Saddle.UL.Ip x
      rw [(hasDerivAt_Ip hx).deriv]
      exact inv_pos.mpr (κ_two_pos _)
    have h0 : 0≤η x := η.nonneg
    have h1 : η x≤1 := η.le_one
    unfold slope
    rcases eq_or_lt_of_le h0 with he|he
    · rw [← he]; norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos he hp) (sub_nonneg.mpr h1)
  · have hn : η.rOut≤dist x (0:ℝ) := by
      rw [Real.dist_eq,sub_zero]
      exact hη.le.trans (not_lt.mp (fun h : |x| < 1/2 => hx (abs_lt.mp h)))
    simp [slope,η.zero_of_le_dist hn]

theorem slope_smooth (η : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2) :
    ContDiff ℝ ∞ (slope η) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Set.Ioo (-(1/2):ℝ) (1/2)
  · unfold slope
    exact (η.contDiffAt.mul ((AnalyticOnNhd.deriv actual_saddle_analytic x hx).contDiffAt)).add
      (contDiffAt_const.sub η.contDiffAt)
  · have hx' : η.rOut < dist x (0:ℝ) := by
      rw [Real.dist_eq,sub_zero]
      exact hη.trans_le (not_lt.mp (fun h : |x| < 1/2 => hx (abs_lt.mp h)))
    have he : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 x] slope η := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx'] with y hy
      change η.rOut < dist y (0:ℝ) at hy
      simp [slope,η.zero_of_le_dist (le_of_lt hy)]
    exact contDiffAt_const.congr_of_eventuallyEq he.symm

def leadingPrimitive (η : ContDiffBump (0:ℝ)) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..x,slope η y

theorem leading_primitive_derivative (η : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (x : ℝ) : HasDerivAt (leadingPrimitive η) (slope η x) x := by
  have hc := (slope_smooth η hη).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem leading_primitive_smooth (η : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2) :
    ContDiff ℝ ∞ (leadingPrimitive η) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (leading_primitive_derivative η hη x).differentiableAt,?_⟩
  have he : deriv (leadingPrimitive η) = slope η :=
    funext (fun x => (leading_primitive_derivative η hη x).deriv)
  rw [he]
  exact slope_smooth η hη

/-- After an outer cutoff equal to one on a neighborhood of [-1,1],
the leading coefficient still has positive derivative on that whole
spectral interval, with compact support. -/
theorem leading_cutoff_positive (η χ : ContDiffBump (0:ℝ))
    (hη : η.rOut<1/2) (hχ : 1<χ.rIn)
    (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    0<deriv (fun y => χ y*leadingPrimitive η y) x := by
  have hx' : x ∈ Metric.ball (0:ℝ) χ.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hx).trans_lt hχ
  have hEq : (leadingPrimitive η) =ᶠ[𝓝 x] fun y => χ y*leadingPrimitive η y := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx'] with y hy
    change χ y=1 at hy
    rw [hy,one_mul]
  have h := (leading_primitive_derivative η hη x).congr_of_eventuallyEq hEq.symm
  rw [h.deriv]
  exact slope_positive η hη x

end UniformLanczos.Theorem516SmoothFreud20261206
#print axioms UniformLanczos.Theorem516SmoothFreud20261206.cutoff_canonical_smooth
#print axioms UniformLanczos.Theorem516SmoothFreud20261206.cutoff_canonical_odd
#print axioms UniformLanczos.Theorem516SmoothFreud20261206.slope_positive
#print axioms UniformLanczos.Theorem516SmoothFreud20261206.slope_smooth
#print axioms UniformLanczos.Theorem516SmoothFreud20261206.leading_primitive_derivative
#print axioms UniformLanczos.Theorem516SmoothFreud20261206.leading_primitive_smooth
#print axioms UniformLanczos.Theorem516SmoothFreud20261206.leading_cutoff_positive
