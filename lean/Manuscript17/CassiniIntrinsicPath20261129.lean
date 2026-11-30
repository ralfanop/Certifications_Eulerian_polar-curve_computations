import Mathlib
import Manuscript17.CassiniCompactLobe20261128

noncomputable section
namespace Manuscript17.CassiniIntrinsicPath
open Set Real intervalIntegral MeasureTheory
open Manuscript17.CassiniPolynomialLift Manuscript17.CassiniMeridian

abbrev Point := Fin 3 → ℝ

def Regular (x : Point) : Prop := sphereDot x x = 1 ∧ 0 < x 2

/-- The genuine pullback speed, not ambient chord length. -/
def speed (x v : Point) : ℝ := t x * Real.sqrt (sphereDot v v)

/-- An admissible smooth segment with endpoint orientation arbitrary.
Finitely many such segments give piecewise differentiable paths. -/
inductive ArcCost : Point → Point → ℝ → Prop
  | curve (γ v : ℝ → Point) (a b : ℝ)
      (hreg : ∀ u ∈ uIcc a b, Regular (γ u))
      (hder : ∀ u ∈ uIcc a b, ∀ i : Fin 3,
        HasDerivAt (fun s => γ s i) (v u i) u)
      (hint : IntervalIntegrable (fun u => speed (γ u) (v u)) volume a b) :
      ArcCost (γ a) (γ b) |∫ u in a..b, speed (γ u) (v u)|

inductive PathCost : Point → Point → ℝ → Prop
  | nil (x : Point) : PathCost x x 0
  | cons {x y z : Point} {a b : ℝ} :
      ArcCost x y a → PathCost y z b → PathCost x z (a+b)

def intrinsicDistance (x y : Point) : ℝ := sInf {l | PathCost x y l}

theorem arc_nonneg {x y : Point} {l : ℝ} (h : ArcCost x y l) : 0 ≤ l := by
  cases h
  exact abs_nonneg _

theorem path_nonneg {x y : Point} {l : ℝ} (h : PathCost x y l) : 0 ≤ l := by
  induction h with
  | nil => exact le_rfl
  | cons ha hb ih => exact add_nonneg (arc_nonneg ha) ih

theorem distance_le_path {x y : Point} {l : ℝ} (h : PathCost x y l) :
    intrinsicDistance x y ≤ l := by
  apply csInf_le
  · exact ⟨0, fun a ha => path_nonneg ha⟩
  · exact h

theorem latitude_regular (s p : ℝ) (hs : 0 < s) (ht : s ≤ π/2) :
    Regular (latitude s p) := by
  refine ⟨latitude_unit s p, ?_⟩
  change 0 < sin s
  exact sin_pos_of_pos_of_lt_pi hs (by linarith [pi_pos])

theorem meridian_arc (s q p : ℝ) (hs : 0 < s) (hq : 0 < q)
    (hs' : s ≤ π/2) (hq' : q ≤ π/2) :
    ArcCost (latitude s p) (latitude q p)
      |arctan (cos s)-arctan (cos q)| := by
  have he : (fun u => speed (latitude u p) (meridianTangent u p)) =
      meridianSpeed := by
    funext u
    simp [speed,meridian_unit,scale_latitude]
  have hc : Continuous meridianSpeed := by
    unfold meridianSpeed
    exact continuous_sin.div (by fun_prop) (fun u => by positivity)
  have hI : (∫ u in s..q, meridianSpeed u) =
      arctan (cos s)-arctan (cos q) := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => primitive_derivative x)
      (hc.intervalIntegrable (μ := (volume : Measure ℝ)) _ _)]
    ring
  have h := ArcCost.curve (fun u => latitude u p) (fun u => meridianTangent u p) s q
    (by
      intro u hu
      change min s q ≤ u ∧ u ≤ max s q at hu
      exact latitude_regular u p
        (lt_of_lt_of_le (lt_min hs hq) hu.1)
        (hu.2.trans (max_le hs' hq')))
    (fun u _ i => latitude_derivative u p i)
    (by rw [he]; exact hc.intervalIntegrable (μ := (volume : Measure ℝ)) _ _)
  rw [he,hI] at h
  exact h

theorem parallel_arc (s p q : ℝ) (hs : 0 < s) (ht : s ≤ π/2) :
    ArcCost (latitude s p) (latitude s q)
      (|q-p| * |parallelSpeed s|) := by
  have hc : 0 ≤ cos s := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos],ht⟩
  have he : (fun u => speed (latitude s u) (parallelTangent s u)) =
      fun _ => parallelSpeed s := by
    funext u
    simp [speed,parallel_square,scale_latitude,parallelSpeed,
      Real.sqrt_sq_eq_abs,abs_of_nonneg hc]
  have h := ArcCost.curve (fun u => latitude s u) (fun u => parallelTangent s u) p q
    (fun u _ => latitude_regular s u hs ht)
    (fun u _ i => longitude_derivative s u i)
    (by rw [he]; exact continuous_const.intervalIntegrable (μ := (volume : Measure ℝ)) _ _)
  rw [he,intervalIntegral.integral_const,smul_eq_mul,abs_mul] at h
  exact h

/-- Explicit two-segment path in the actual pullback metric. -/
theorem distance_le_meridian_parallel (s q p r : ℝ)
    (hs : 0 < s) (hq : 0 < q) (hs' : s ≤ π/2) (hq' : q ≤ π/2) :
    intrinsicDistance (latitude s p) (latitude q r) ≤
      |arctan (cos s)-arctan (cos q)| + |r-p| * |parallelSpeed q| := by
  apply distance_le_path
  have h := PathCost.cons (meridian_arc s q p hs hq hs' hq')
    (PathCost.cons (parallel_arc q p r hq hq') (PathCost.nil (latitude q r)))
  simpa only [add_zero] using h

/-- Uniform bound for bounded longitude differences. At the equator this
upper bound vanishes independently of the chosen longitude. -/
theorem boundary_bound (s q p r : ℝ)
    (hs : 0 < s) (hq : 0 < q) (hs' : s ≤ π/2) (hq' : q ≤ π/2)
    (hangle : |r-p| ≤ 2*π) :
    intrinsicDistance (latitude s p) (latitude q r) ≤
      |arctan (cos s)-arctan (cos q)| + 2*π*|parallelSpeed q| := by
  exact (distance_le_meridian_parallel s q p r hs hq hs' hq').trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hangle (abs_nonneg (parallelSpeed q))) _)

theorem boundary_bound_tendsto :
    Filter.Tendsto (fun a : ℝ × ℝ =>
      |arctan (cos a.1)-arctan (cos a.2)| + 2*π*|parallelSpeed a.2|)
      (nhds (0,0)) (nhds 0) := by
  have hm : Continuous meridianSpeed := by
    unfold meridianSpeed
    exact continuous_sin.div (by fun_prop) (fun u => by positivity)
  have hp : Continuous parallelSpeed := hm.mul continuous_cos
  have hc : Continuous (fun a : ℝ × ℝ =>
      |arctan (cos a.1)-arctan (cos a.2)| + 2*π*|parallelSpeed a.2|) := by
    exact ((continuous_arctan.comp (continuous_cos.comp continuous_fst)).sub
      (continuous_arctan.comp (continuous_cos.comp continuous_snd))).abs.add
      (continuous_const.mul (hp.comp continuous_snd).abs)
  simpa [parallelSpeed,meridianSpeed] using hc.continuousAt (x := ((0,0) : ℝ × ℝ)).tendsto

#print axioms arc_nonneg
#print axioms path_nonneg
#print axioms distance_le_path
#print axioms latitude_regular
#print axioms meridian_arc
#print axioms parallel_arc
#print axioms distance_le_meridian_parallel
#print axioms boundary_bound
#print axioms boundary_bound_tendsto
end Manuscript17.CassiniIntrinsicPath
