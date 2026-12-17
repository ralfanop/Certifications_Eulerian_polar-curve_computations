import Manuscript13.EllisBronnikov20261124
import Manuscript13.EllisComplexResolvent20261127

/-! Quantitative geometry of the actual Ellis throat: normalized radial
slope, flare, potential, dilation and level sets. These are specializations
to the radius already used in M13, not general differential geometry. -/
open Set
namespace Manuscript13.EllisThroatGeometry20261216
noncomputable section
open Manuscript13.EllisBronnikov20261124 (radius radius_pos radius_sq radius_derivative radius_slope_derivative potential potential_pos radial_potential_identity)

def radialSlope (a u : ℝ) : ℝ := u / radius a u

def flare (a u : ℝ) : ℝ := a^2 / radius a u^3

theorem radius_origin (a : ℝ) (ha : 0 < a) : radius a 0 = a := by
  simp [radius,Real.sqrt_sq_eq_abs,abs_of_pos ha]

theorem radius_even (a u : ℝ) : radius a (-u) = radius a u := by
  simp [radius]

theorem radius_scale (a u c : ℝ) (hc : 0 < c) :
    radius (c*a) (c*u) = c*radius a u := by
  unfold radius
  rw [show (c*u)^2+(c*a)^2 = c^2*(u^2+a^2) by ring,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs,abs_of_pos hc]

theorem radius_minimum (a u : ℝ) (ha : 0 < a) : a ≤ radius a u := by
  have h := radius_sq a u
  nlinarith [radius_pos a u ha, sq_nonneg u]

theorem radius_minimum_unique (a u : ℝ) (ha : 0 < a) :
    radius a u = a ↔ u = 0 := by
  constructor
  · intro h
    have hs := radius_sq a u
    rw [h] at hs
    nlinarith
  · rintro rfl
    exact radius_origin a ha

theorem radius_radial_strict (a u v : ℝ) (ha : 0 < a) (h : |u| < |v|) :
    radius a u < radius a v := by
  have hs := mul_pos (sub_pos.mpr h) (show 0 < |v|+|u| by linarith [abs_nonneg u])
  nlinarith [radius_sq a u,radius_sq a v,radius_pos a u ha,radius_pos a v ha,sq_abs u,sq_abs v]

theorem slope_odd (a u : ℝ) : radialSlope a (-u) = -radialSlope a u := by
  simp [radialSlope,radius_even,neg_div]

theorem slope_scale (a u c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    radialSlope (c*a) (c*u) = radialSlope a u := by
  unfold radialSlope
  rw [radius_scale a u c hc]
  field_simp [hc.ne', (radius_pos a u ha).ne']

theorem slope_norm_lt_one (a u : ℝ) (ha : 0 < a) : |radialSlope a u| < 1 := by
  have hr := radius_pos a u ha
  rw [radialSlope,abs_div,abs_of_pos hr,div_lt_iff₀ hr,one_mul]
  nlinarith [radius_sq a u,sq_abs u,abs_nonneg u,sq_pos_of_pos ha]

theorem slope_sign (a u : ℝ) (ha : 0 < a) : 0 ≤ radialSlope a u ↔ 0 ≤ u := by
  unfold radialSlope
  constructor
  · intro h
    simpa only [zero_mul] using (le_div_iff₀ (radius_pos a u ha)).mp h
  · intro h
    exact div_nonneg h (radius_pos a u ha).le

theorem slope_zero_iff (a u : ℝ) (ha : 0 < a) : radialSlope a u = 0 ↔ u = 0 := by
  simp [radialSlope,(radius_pos a u ha).ne']

theorem slope_complement (a u : ℝ) (ha : 0 < a) :
    1-radialSlope a u^2 = a^2/radius a u^2 := by
  unfold radialSlope
  field_simp [(radius_pos a u ha).ne']
  nlinarith [radius_sq a u]

theorem flare_positive (a u : ℝ) (ha : 0 < a) : 0 < flare a u := by
  unfold flare
  exact div_pos (sq_pos_of_pos ha) (pow_pos (radius_pos a u ha) _)

theorem flare_origin (a : ℝ) (ha : 0 < a) : flare a 0 = 1/a := by
  rw [flare,radius_origin a ha]
  field_simp [ha.ne']

theorem flare_even (a u : ℝ) : flare a (-u) = flare a u := by
  simp [flare,radius_even]

theorem flare_scale (a u c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    c*flare (c*a) (c*u) = flare a u := by
  unfold flare
  rw [radius_scale a u c hc]
  field_simp [hc.ne',(radius_pos a u ha).ne'] <;> ring

theorem flare_strict_radial (a u v : ℝ) (ha : 0 < a) (h : |u| < |v|) :
    flare a v < flare a u := by
  unfold flare
  apply div_lt_div_of_pos_left (sq_pos_of_pos ha) (pow_pos (radius_pos a u ha) _)
  exact pow_lt_pow_left₀ (radius_radial_strict a u v ha h) (radius_pos a u ha).le (by norm_num)

theorem flare_potential_product (a u : ℝ) (ha : 0 < a) :
    flare a u = radius a u * potential a u := by
  have h := radial_potential_identity a u ha
  change flare a u / radius a u = potential a u at h
  rw [← h]
  field_simp [(radius_pos a u ha).ne']

theorem flare_slope_identity (a u : ℝ) (ha : 0 < a) :
    radius a u * flare a u + radialSlope a u^2 = 1 := by
  have h := slope_complement a u ha
  unfold flare
  have he : radius a u*(a^2/radius a u^3) = a^2/radius a u^2 := by
    field_simp [(radius_pos a u ha).ne']
  rw [he]
  linarith

theorem potential_slope_identity (a u : ℝ) (ha : 0 < a) :
    a^2 * potential a u = (1-radialSlope a u^2)^2 := by
  rw [slope_complement a u ha]
  unfold potential
  rw [radius_sq]
  field_simp [show u^2+a^2 ≠ 0 by positivity] <;> ring

theorem radius_convex_slope (a : ℝ) (ha : 0 < a) :
    StrictMono (radialSlope a) := by
  apply strictMono_of_deriv_pos
  · intro x
    change 0 < deriv (fun u => u / radius a u) x
    rw [(radius_slope_derivative a x ha).deriv]
    exact flare_positive a x ha

theorem potential_radial_strict (a u v : ℝ) (ha : 0 < a) (h : |u| < |v|) :
    potential a v < potential a u := by
  unfold potential
  apply div_lt_div_of_pos_left (sq_pos_of_pos ha) (by positivity)
  have hsq : u^2 < v^2 := by
    nlinarith [sq_abs u,sq_abs v,mul_pos (sub_pos.mpr h)
      (show 0 < |v|+|u| by linarith [abs_nonneg u])]
  exact pow_lt_pow_left₀ (by linarith : u^2+a^2 < v^2+a^2) (by positivity) (by norm_num)

theorem potential_half_height (a u : ℝ) (ha : 0 < a) :
    potential a u = 1/(2*a^2) ↔ u^2 = a^2*(Real.sqrt 2-1) := by
  have hp : 0 < u^2+a^2 := by positivity
  have hrt : 0 < Real.sqrt 2 := by positivity
  have hrs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold potential
  constructor
  · intro h
    have hh : (u^2+a^2)^2 = 2*a^4 := by
      field_simp [ha.ne',hp.ne'] at h
      nlinarith
    have he : (u^2+a^2)^2 = (a^2*Real.sqrt 2)^2 := by
      rw [mul_pow,hrs]
      nlinarith [hh]
    have hpos : 0 < a^2*Real.sqrt 2 := by positivity
    have hval : u^2+a^2 = a^2*Real.sqrt 2 := by
      nlinarith [he,mul_nonneg (sq_nonneg (u^2+a^2-a^2*Real.sqrt 2)) (show 0 ≤ u^2+a^2+a^2*Real.sqrt 2 by positivity)]
    nlinarith
  · intro h
    have he : u^2+a^2 = a^2*Real.sqrt 2 := by linarith
    rw [he,mul_pow,hrs]
    field_simp [ha.ne'] <;> ring

end
end Manuscript13.EllisThroatGeometry20261216
#print axioms Manuscript13.EllisThroatGeometry20261216.radialSlope
#print axioms Manuscript13.EllisThroatGeometry20261216.flare
#print axioms Manuscript13.EllisThroatGeometry20261216.radius_origin
#print axioms Manuscript13.EllisThroatGeometry20261216.radius_even
#print axioms Manuscript13.EllisThroatGeometry20261216.radius_scale
#print axioms Manuscript13.EllisThroatGeometry20261216.radius_minimum
#print axioms Manuscript13.EllisThroatGeometry20261216.radius_minimum_unique
#print axioms Manuscript13.EllisThroatGeometry20261216.radius_radial_strict
#print axioms Manuscript13.EllisThroatGeometry20261216.slope_odd
#print axioms Manuscript13.EllisThroatGeometry20261216.slope_scale
#print axioms Manuscript13.EllisThroatGeometry20261216.slope_norm_lt_one
#print axioms Manuscript13.EllisThroatGeometry20261216.slope_sign
#print axioms Manuscript13.EllisThroatGeometry20261216.slope_zero_iff
#print axioms Manuscript13.EllisThroatGeometry20261216.slope_complement
#print axioms Manuscript13.EllisThroatGeometry20261216.flare_positive
#print axioms Manuscript13.EllisThroatGeometry20261216.flare_origin
#print axioms Manuscript13.EllisThroatGeometry20261216.flare_even
#print axioms Manuscript13.EllisThroatGeometry20261216.flare_scale
#print axioms Manuscript13.EllisThroatGeometry20261216.flare_strict_radial
#print axioms Manuscript13.EllisThroatGeometry20261216.flare_potential_product
#print axioms Manuscript13.EllisThroatGeometry20261216.flare_slope_identity
#print axioms Manuscript13.EllisThroatGeometry20261216.potential_slope_identity
#print axioms Manuscript13.EllisThroatGeometry20261216.radius_convex_slope
#print axioms Manuscript13.EllisThroatGeometry20261216.potential_radial_strict
#print axioms Manuscript13.EllisThroatGeometry20261216.potential_half_height
