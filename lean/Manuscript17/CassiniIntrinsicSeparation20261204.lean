import Mathlib
import Manuscript17.CassiniIntrinsicMetric20261203

noncomputable section
namespace Manuscript17.CassiniIntrinsicSeparation
open Set Real MeasureTheory intervalIntegral
open Manuscript17.CassiniPolynomialLift Manuscript17.CassiniIntrinsicPath
open Manuscript17.CassiniIntrinsicMetric

/-- A polynomial coordinate which vanishes at the equator but retains
all information on the regular northern hemisphere. -/
def embedCoord (x : Point) (i : Fin 3) : ℝ := (x 2)^2 * x i

theorem coordinate_le_round_norm (v : Point) (i : Fin 3) :
    |v i| ≤ Real.sqrt (sphereDot v v) := by
  have h : (v i)^2 ≤ sphereDot v v := by
    unfold sphereDot
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h

theorem regular_coordinate_bound (x : Point) (hx : Regular x) (i : Fin 3) :
    |x i| ≤ 1 := by
  simpa only [hx.1,Real.sqrt_one] using coordinate_le_round_norm x i

theorem altitude_le_twice_scale (x : Point) (hx : Regular x) :
    x 2 ≤ 2 * t x := by
  have h := denominator_pos x hx.1
  unfold t
  rw [← mul_div_assoc,le_div_iff₀ h]
  nlinarith [mul_nonneg hx.2.le (sq_nonneg (x 2))]

/-- Specific quantitative comparison for the degenerating Cassini metric:
the derivative of the polynomial embedding is bounded by six times
the intrinsic speed, uniformly all the way to the equator. -/
theorem coordinate_derivative_bound (x v : Point) (hx : Regular x) (i : Fin 3) :
    |2*x 2*v 2*x i+(x 2)^2*v i| ≤ 6*speed x v := by
  have hxpos : 0 < x 2 := hx.2
  let N := Real.sqrt (sphereDot v v)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have h2 := coordinate_le_round_norm v 2
  have hi := coordinate_le_round_norm v i
  have hx2 : x 2 ≤ 1 := by
    simpa [abs_of_pos hx.2] using regular_coordinate_bound x hx 2
  have hxi := regular_coordinate_bound x hx i
  have hq : (x 2)^2 ≤ x 2 := by
    nlinarith [mul_nonneg hx.2.le (sub_nonneg.mpr hx2)]
  have hfirst : 2*x 2* |v 2| * |x i| ≤ 2*x 2*N := by
    calc
      _ ≤ 2*x 2* |v 2| *1 := mul_le_mul_of_nonneg_left hxi (by positivity)
      _ = 2*x 2* |v 2| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsecond : (x 2)^2* |v i| ≤ x 2*N :=
    (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hq hN)
  calc
    _ ≤ |2*x 2*v 2*x i| + |(x 2)^2*v i| := abs_add_le _ _
    _ = 2*x 2* |v 2| * |x i| +(x 2)^2* |v i| := by
      simp only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
        abs_of_pos hx.2,abs_of_nonneg (sq_nonneg (x 2))]
    _ ≤ 3*x 2*N := by linarith
    _ ≤ 6*speed x v := by
      have h := mul_le_mul_of_nonneg_right (altitude_le_twice_scale x hx) hN
      change x 2 * N ≤ 2 * t x * N at h
      unfold speed
      change 3*x 2*N ≤ 6*(t x*N)
      linarith

theorem coordinate_arc_bound {x y : Point} {l : ℝ}
    (h : ArcCost x y l) (i : Fin 3) :
    |embedCoord y i-embedCoord x i| ≤ 6*l := by
  cases h with
  | curve γ v a b hreg hder hint =>
    let F : ℝ → ℝ := fun u => embedCoord (γ u) i
    have hd (u : ℝ) (hu : u ∈ uIcc a b) :
        HasDerivAt F (2*γ u 2*v u 2*γ u i+(γ u 2)^2*v u i) u := by
      convert ((hder u hu 2).pow 2).mul (hder u hu i) using 1
      · rfl
      · simp only [Pi.pow_apply]
        ring
    have hdom : ∀ᵐ u ∂(volume.restrict (uIoc a b)),
        ‖deriv F u‖ ≤ 6*speed (γ u) (v u) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hu' := uIoc_subset_uIcc hu
      rw [(hd u hu').deriv,Real.norm_eq_abs]
      exact coordinate_derivative_bound _ _ (hreg u hu') i
    have h6 : IntervalIntegrable (fun u => 6*speed (γ u) (v u)) volume a b :=
      hint.const_mul 6
    have hI : IntervalIntegrable (deriv F) volume a b :=
      h6.mono_fun' (aestronglyMeasurable_deriv F _) hdom
    have hFTC : (∫ u in a..b, deriv F u) = F b-F a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => (hd u hu).deriv ▸ hd u hu) hI
    have hbound := intervalIntegral.norm_integral_le_abs_of_norm_le hdom h6
    rw [hFTC,Real.norm_eq_abs,intervalIntegral.integral_const_mul,abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ 6 by norm_num)] at hbound
    exact hbound

theorem coordinate_path_bound {x y : Point} {l : ℝ}
    (h : PathCost x y l) (i : Fin 3) :
    |embedCoord y i-embedCoord x i| ≤ 6*l := by
  induction h with
  | nil => simp
  | @cons x y z a b ha hb ih =>
    calc
      _ ≤ |embedCoord z i-embedCoord y i| + |embedCoord y i-embedCoord x i| :=
        abs_sub_le _ _ _
      _ ≤ 6*b+6*a := add_le_add ih (coordinate_arc_bound ha i)
      _ = _ := by ring

theorem coordinate_distance_bound {x y : Point} (h : ∃ l, PathCost x y l)
    (i : Fin 3) :
    |embedCoord y i-embedCoord x i| ≤ 6*intrinsicDistance x y := by
  have hd : |embedCoord y i-embedCoord x i| / 6 ≤ intrinsicDistance x y := by
    unfold intrinsicDistance
    apply le_csInf h
    intro l hl
    have hh := coordinate_path_bound hl i
    linarith
  linarith

theorem embedding_injective_regular {x y : Point} (hx : Regular x) (hy : Regular y)
    (h : ∀ i, embedCoord x i = embedCoord y i) : x = y := by
  have hxpos : 0 < x 2 := hx.2
  have hypos : 0 < y 2 := hy.2
  have hc : (x 2)^3 = (y 2)^3 := by
    have hh := h 2
    unfold embedCoord at hh
    nlinarith
  have he : x 2 = y 2 := by
    rcases lt_trichotomy (x 2) (y 2) with hlt | he | hgt
    · have hp := mul_pos (sub_pos.mpr hlt)
        (show 0 < (y 2)^2+y 2*x 2+(x 2)^2 by positivity)
      nlinarith
    · exact he
    · have hp := mul_pos (sub_pos.mpr hgt)
        (show 0 < (x 2)^2+x 2*y 2+(y 2)^2 by positivity)
      nlinarith
  funext i
  have hh := h i
  unfold embedCoord at hh
  rw [← he] at hh
  exact mul_left_cancel₀ (pow_ne_zero 2 hx.2.ne') hh

theorem distance_separates_regular {x y : Point} (hx : Regular x) (hy : Regular y)
    (hpath : ∃ l, PathCost x y l) (hd : intrinsicDistance x y = 0) :
    x = y := by
  apply embedding_injective_regular hx hy
  intro i
  have h := coordinate_distance_bound hpath i
  rw [hd,mul_zero] at h
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))).symm

#print axioms coordinate_le_round_norm
#print axioms regular_coordinate_bound
#print axioms altitude_le_twice_scale
#print axioms coordinate_derivative_bound
#print axioms coordinate_arc_bound
#print axioms coordinate_path_bound
#print axioms coordinate_distance_bound
#print axioms embedding_injective_regular
#print axioms distance_separates_regular
end Manuscript17.CassiniIntrinsicSeparation
