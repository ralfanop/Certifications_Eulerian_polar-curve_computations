import Mathlib
import Manuscript17.CassiniIntrinsicSeparation20261204

noncomputable section
namespace Manuscript17.Dec16CassiniGlobalMetric
open Real Set Filter
open Manuscript17.CassiniPolynomialLift Manuscript17.CassiniMeridian
open Manuscript17.CassiniIntrinsicPath Manuscript17.CassiniIntrinsicMetric
open Manuscript17.CassiniIntrinsicSeparation

/-! §10.4–10.6, genuine regular hemisphere length metric. This module
uses the already-certified paths and separation, not a replacement
ambient chord distance. The metric completion is not yet identified. -/
def lat (x : Point) := Real.arcsin (x 2)
def lon (x : Point) := if 0 ≤ x 1 then Real.arccos (x 0 / Real.cos (lat x))
                      else -Real.arccos (x 0 / Real.cos (lat x))
def pole : Point := ![0,0,1]

theorem altitude_le_one (x : Point) (hx : Regular x) : x 2 ≤ 1 := by
  simpa [abs_of_pos hx.2] using regular_coordinate_bound x hx 2

theorem lat_positive (x : Point) (hx : Regular x) : 0 < lat x := by
  unfold lat
  exact Real.arcsin_pos.mpr hx.2

theorem lat_upper (x : Point) : lat x ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
theorem lat_sin (x : Point) (hx : Regular x) : Real.sin (lat x) = x 2 := by
  exact Real.sin_arcsin (by linarith [hx.2]) (altitude_le_one x hx)

theorem horizontal_square (x : Point) (hx : Regular x) :
    x 0^2+x 1^2=Real.cos (lat x)^2 := by
  have h := hx.1
  unfold sphereDot at h
  have ht := Real.sin_sq_add_cos_sq (lat x)
  rw [lat_sin x hx] at ht
  nlinarith

theorem lat_cos_nonneg (x : Point) (hx : Regular x) : 0 ≤ Real.cos (lat x) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [lat_positive x hx,Real.pi_pos],lat_upper x⟩

theorem latitude_pole (p : ℝ) : latitude (Real.pi/2) p=pole := by
  funext i
  fin_cases i <;> simp [latitude,pole]

theorem pole_regular : Regular pole := by
  rw [← latitude_pole 0]
  exact latitude_regular _ _ (by positivity) le_rfl

theorem cos_zero_pole (x : Point) (hx : Regular x) (h : Real.cos (lat x)=0) : x=pole := by
  have hsq := horizontal_square x hx
  rw [h] at hsq
  have h0 : x 0=0 := by nlinarith [sq_nonneg (x 1)]
  have h1 : x 1=0 := by nlinarith [sq_nonneg (x 0)]
  have hh := hx.1
  unfold sphereDot at hh
  have h2 : x 2=1 := by rw [h0,h1] at hh; nlinarith [hx.2]
  funext i
  fin_cases i <;> simp [pole,h0,h1,h2]

theorem longitude_ratio_bound (x : Point) (hx : Regular x) (hc : 0 < Real.cos (lat x)) :
    -1 ≤ x 0/Real.cos (lat x) ∧ x 0/Real.cos (lat x) ≤ 1 := by
  have h := horizontal_square x hx
  have h0 : |x 0| ≤ Real.cos (lat x) := by
    have hs : (x 0)^2 ≤ Real.cos (lat x)^2 := by nlinarith [sq_nonneg (x 1)]
    have ht := Real.sqrt_le_sqrt hs
    simpa [Real.sqrt_sq_eq_abs,abs_of_pos hc] using ht
  constructor
  · apply (le_div_iff₀ hc).2
    linarith [(abs_le.mp h0).1]
  · apply (div_le_iff₀ hc).2
    linarith [(abs_le.mp h0).2]

theorem longitude_range (x : Point) : -Real.pi ≤ lon x ∧ lon x ≤ Real.pi := by
  unfold lon
  split
  · constructor
    · linarith [Real.arccos_nonneg (x 0/Real.cos (lat x)),Real.pi_pos]
    · exact Real.arccos_le_pi _
  · constructor
    · linarith [Real.arccos_le_pi (x 0/Real.cos (lat x))]
    · linarith [Real.arccos_nonneg (x 0/Real.cos (lat x)),Real.pi_pos]

theorem longitude_cos (x : Point) (hx : Regular x) (hc : 0 < Real.cos (lat x)) :
    Real.cos (lat x)*Real.cos (lon x)=x 0 := by
  have hr := longitude_ratio_bound x hx hc
  unfold lon
  split
  · rw [Real.cos_arccos hr.1 hr.2]
    field_simp [hc.ne']
  · rw [Real.cos_neg,Real.cos_arccos hr.1 hr.2]
    field_simp [hc.ne']

theorem longitude_sin_square (x : Point) (hx : Regular x) (hc : 0 < Real.cos (lat x)) :
    (Real.cos (lat x)*Real.sin (lon x))^2=(x 1)^2 := by
  have h := horizontal_square x hx
  have hcos := longitude_cos x hx hc
  have ht := Real.sin_sq_add_cos_sq (lon x)
  have he := congrArg (fun t : ℝ => t*Real.cos (lat x)^2) ht
  have hs := congrArg (fun t : ℝ => t^2) hcos
  nlinarith only [h,he,hs]

theorem longitude_sin (x : Point) (hx : Regular x) (hc : 0 < Real.cos (lat x)) :
    Real.cos (lat x)*Real.sin (lon x)=x 1 := by
  have hs := longitude_sin_square x hx hc
  by_cases h1 : 0 ≤ x 1
  · have hn : 0 ≤ Real.cos (lat x)*Real.sin (lon x) := by
      unfold lon
      rw [if_pos h1]
      exact mul_nonneg hc.le (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
    nlinarith
  · have hn : Real.cos (lat x)*Real.sin (lon x) ≤ 0 := by
      unfold lon
      rw [if_neg h1,Real.sin_neg]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)))
    push_neg at h1
    nlinarith

theorem latitude_inverse (x : Point) (hx : Regular x) : latitude (lat x) (lon x)=x := by
  by_cases h : Real.cos (lat x)=0
  · have he := cos_zero_pole x hx h
    funext i
    have h0 : x 0 = 0 := by rw [he]; rfl
    have h1 : x 1 = 0 := by rw [he]; rfl
    fin_cases i <;> simp [latitude,h,lat_sin x hx,h0,h1]
  · have hp := lt_of_le_of_ne (lat_cos_nonneg x hx) (Ne.symm h)
    funext i
    fin_cases i
    · simpa [latitude] using longitude_cos x hx hp
    · simpa [latitude] using longitude_sin x hx hp
    · simpa [latitude] using lat_sin x hx

theorem global_path_exists (x y : Point) (hx : Regular x) (hy : Regular y) :
    ∃ l, PathCost x y l := by
  have h := latitude_path_exists (lat x) (lat y) (lon x) (lon y)
    (lat_positive x hx) (lat_positive y hy) (lat_upper x) (lat_upper y)
  rw [latitude_inverse x hx,latitude_inverse y hy] at h
  exact h

theorem global_distance_nonneg (x y : Point) (hx : Regular x) (hy : Regular y) :
    0 ≤ intrinsicDistance x y := distance_nonneg (global_path_exists x y hx hy)

theorem global_distance_triangle (x y w : Point) (hx : Regular x) (hy : Regular y) (hw : Regular w) :
    intrinsicDistance x w ≤ intrinsicDistance x y+intrinsicDistance y w :=
  distance_triangle (global_path_exists x y hx hy) (global_path_exists y w hy hw)

theorem global_distance_eq_zero (x y : Point) (hx : Regular x) (hy : Regular y) :
    intrinsicDistance x y=0 ↔ x=y := by
  constructor
  · exact distance_separates_regular hx hy (global_path_exists x y hx hy)
  · rintro rfl
    exact distance_self x

theorem global_distance_positive (x y : Point) (hx : Regular x) (hy : Regular y) (hne : x ≠ y) :
    0 < intrinsicDistance x y := by
  apply lt_of_le_of_ne (global_distance_nonneg x y hx hy)
  intro h
  exact hne ((global_distance_eq_zero x y hx hy).mp h.symm)

theorem global_boundary_bound (x y : Point) (hx : Regular x) (hy : Regular y) :
    intrinsicDistance x y ≤
    |Real.arctan (Real.cos (lat x))-Real.arctan (Real.cos (lat y))|+
      2*Real.pi*|parallelSpeed (lat y)| := by
  have hp := longitude_range x
  have hq := longitude_range y
  have ha : |lon y-lon x| ≤ 2*Real.pi := abs_le.mpr ⟨by linarith [hp.2,hq.1],by linarith [hp.1,hq.2]⟩
  have h := boundary_bound (lat x) (lat y) (lon x) (lon y)
    (lat_positive x hx) (lat_positive y hy) (lat_upper x) (lat_upper y) ha
  rwa [latitude_inverse x hx,latitude_inverse y hy] at h

theorem distance_to_pole_bound (x : Point) (hx : Regular x) :
    intrinsicDistance x pole ≤ Real.arctan (Real.cos (lat x)) := by
  have h := distance_le_meridian_parallel (lat x) (Real.pi/2) (lon x) (lon x)
    (lat_positive x hx) (by positivity) (lat_upper x) le_rfl
  rw [latitude_inverse x hx,latitude_pole] at h
  simpa [abs_of_nonneg (Real.arctan_nonneg.mpr (lat_cos_nonneg x hx))] using h

theorem diameter_bound (x y : Point) (hx : Regular x) (hy : Regular y) :
    intrinsicDistance x y ≤ Real.pi/2 := by
  have h := global_distance_triangle x pole y hx pole_regular hy
  rw [distance_symm pole y] at h
  have hx' := distance_to_pole_bound x hx
  have hy' := distance_to_pole_bound y hy
  have hcx := Real.cos_le_one (lat x)
  have hcy := Real.cos_le_one (lat y)
  have ha := (by first | exact Real.arctan_monotone | exact Real.arctan_strictMono.monotone | exact Real.strictMono_arctan.monotone : Monotone Real.arctan) hcx
  have hb := (by first | exact Real.arctan_monotone | exact Real.arctan_strictMono.monotone | exact Real.strictMono_arctan.monotone : Monotone Real.arctan) hcy
  rw [Real.arctan_one] at ha hb
  linarith

theorem global_coordinate_bound (x y : Point) (hx : Regular x) (hy : Regular y) (i : Fin 3) :
    |embedCoord y i-embedCoord x i| ≤ 6*intrinsicDistance x y :=
  coordinate_distance_bound (global_path_exists x y hx hy) i

theorem equator_sequence_same_end (X Y : ℕ → Point)
    (hX : ∀ n, Regular (X n)) (hY : ∀ n, Regular (Y n))
    (hX0 : Tendsto (fun n => X n 2) atTop (nhds 0))
    (hY0 : Tendsto (fun n => Y n 2) atTop (nhds 0)) :
    Tendsto (fun n => intrinsicDistance (X n) (Y n)) atTop (nhds 0) := by
  have hx : Tendsto (fun n => lat (X n)) atTop (nhds 0) := by
    simpa [lat,Function.comp_def] using (Real.continuous_arcsin.continuousAt (x:=0)).tendsto.comp hX0
  have hy : Tendsto (fun n => lat (Y n)) atTop (nhds 0) := by
    simpa [lat,Function.comp_def] using (Real.continuous_arcsin.continuousAt (x:=0)).tendsto.comp hY0
  have hb := boundary_bound_tendsto.comp (hx.prodMk_nhds hy)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => global_distance_nonneg _ _ (hX n) (hY n))
    (fun n => global_boundary_bound _ _ (hX n) (hY n))

#print axioms altitude_le_one
#print axioms lat_positive
#print axioms lat_upper
#print axioms lat_sin
#print axioms horizontal_square
#print axioms lat_cos_nonneg
#print axioms latitude_pole
#print axioms pole_regular
#print axioms cos_zero_pole
#print axioms longitude_ratio_bound
#print axioms longitude_range
#print axioms longitude_cos
#print axioms longitude_sin_square
#print axioms longitude_sin
#print axioms latitude_inverse
#print axioms global_path_exists
#print axioms global_distance_nonneg
#print axioms global_distance_triangle
#print axioms global_distance_eq_zero
#print axioms global_distance_positive
#print axioms global_boundary_bound
#print axioms distance_to_pole_bound
#print axioms diameter_bound
#print axioms global_coordinate_bound
#print axioms equator_sequence_same_end
end Manuscript17.Dec16CassiniGlobalMetric
