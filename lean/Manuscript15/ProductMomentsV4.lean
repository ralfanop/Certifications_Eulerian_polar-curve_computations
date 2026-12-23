import Manuscript15.PeriodicIntegralV4
open MeasureTheory Manuscript15.PeriodicIntegralV4
set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
namespace Manuscript15.ProductMomentsV4

/- Product basis for the Riccati square. The two endpoint identities below
follow from periodicity, the background differential system and FTC. -/
private theorem meanZero (o : Orbit) (f g : ℝ → ℝ) (hc : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (hp : f o.T = f 0) :
    (∫ t in (0:ℝ)..o.T, g t) = 0 := by
  have h : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt f (g t) t := fun t _ => hd t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _), hp, sub_self]

private theorem cx (o : Orbit) : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
private theorem cz (o : Orbit) : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
private theorem ch (o : Orbit) : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt

-- independent-proof oddmean-x0-z11
-- prerequisite none
theorem m15_oddmean_x0_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-44:ℝ))*(o.x t ^ 0 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 11)) ((-44:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-44:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z11
-- end-independent-proof

-- independent-proof oddmean-x1-z10
-- prerequisite none
theorem m15_oddmean_x1_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-38:ℝ))*(o.x t ^ 1 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 10)) ((-38:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-38:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z10
-- end-independent-proof

-- independent-proof mixed-x1-z10
-- prerequisite none
theorem m15_mixed_x1_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-39:ℝ)*o.x t ^ 1*o.z t ^ 10 - (-40:ℝ)*(o.x t ^ 0 * o.z t ^ 10) - (42:ℝ)*o.x t ^ 0*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 10))) (fun t => (-39:ℝ)*o.x t ^ 1*o.z t ^ 10 - (-40:ℝ)*(o.x t ^ 0 * o.z t ^ 10) - (42:ℝ)*o.x t ^ 0*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 10)) ((-40:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 10)) ((((-40:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z10
-- end-independent-proof

-- independent-proof oddmean-x2-z9
-- prerequisite none
theorem m15_oddmean_x2_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-32:ℝ))*(o.x t ^ 2 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 9)) ((-32:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-32:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z9
-- end-independent-proof

-- independent-proof mixed-x2-z9
-- prerequisite none
theorem m15_mixed_x2_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-33:ℝ)*o.x t ^ 2*o.z t ^ 9 - (-34:ℝ)*(o.x t ^ 1 * o.z t ^ 9) - (36:ℝ)*o.x t ^ 1*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 9))) (fun t => (-33:ℝ)*o.x t ^ 2*o.z t ^ 9 - (-34:ℝ)*(o.x t ^ 1 * o.z t ^ 9) - (36:ℝ)*o.x t ^ 1*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 9)) ((-34:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 9)) ((((-34:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z9
-- end-independent-proof

-- independent-proof oddmean-x3-z8
-- prerequisite none
theorem m15_oddmean_x3_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-26:ℝ))*(o.x t ^ 3 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 8)) ((-26:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-26:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z8
-- end-independent-proof

-- independent-proof mixed-x3-z8
-- prerequisite none
theorem m15_mixed_x3_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-27:ℝ)*o.x t ^ 3*o.z t ^ 8 - (-28:ℝ)*(o.x t ^ 2 * o.z t ^ 8) - (30:ℝ)*o.x t ^ 2*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 8))) (fun t => (-27:ℝ)*o.x t ^ 3*o.z t ^ 8 - (-28:ℝ)*(o.x t ^ 2 * o.z t ^ 8) - (30:ℝ)*o.x t ^ 2*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 8)) ((-28:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 8)) ((((-28:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z8
-- end-independent-proof

-- independent-proof oddmean-x4-z7
-- prerequisite none
theorem m15_oddmean_x4_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-20:ℝ))*(o.x t ^ 4 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 7)) ((-20:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-20:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z7
-- end-independent-proof

-- independent-proof mixed-x4-z7
-- prerequisite none
theorem m15_mixed_x4_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-21:ℝ)*o.x t ^ 4*o.z t ^ 7 - (-22:ℝ)*(o.x t ^ 3 * o.z t ^ 7) - (24:ℝ)*o.x t ^ 3*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 7))) (fun t => (-21:ℝ)*o.x t ^ 4*o.z t ^ 7 - (-22:ℝ)*(o.x t ^ 3 * o.z t ^ 7) - (24:ℝ)*o.x t ^ 3*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 7)) ((-22:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 7)) ((((-22:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z7
-- end-independent-proof

-- independent-proof oddmean-x5-z6
-- prerequisite none
theorem m15_oddmean_x5_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 6)) = 0 := by
  refine meanZero o (fun t => (1/(-14:ℝ))*(o.x t ^ 5 * o.z t ^ 6)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 6)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 6)) ((-14:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-14:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z6
-- end-independent-proof

-- independent-proof mixed-x5-z6
-- prerequisite none
theorem m15_mixed_x5_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-15:ℝ)*o.x t ^ 5*o.z t ^ 6 - (-16:ℝ)*(o.x t ^ 4 * o.z t ^ 6) - (18:ℝ)*o.x t ^ 4*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 6))) (fun t => (-15:ℝ)*o.x t ^ 5*o.z t ^ 6 - (-16:ℝ)*(o.x t ^ 4 * o.z t ^ 6) - (18:ℝ)*o.x t ^ 4*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 6)) ((-16:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 6)) ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z6
-- end-independent-proof

-- independent-proof oddmean-x6-z5
-- prerequisite none
theorem m15_oddmean_x6_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 5)) = 0 := by
  refine meanZero o (fun t => (1/(-8:ℝ))*(o.x t ^ 6 * o.z t ^ 5)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 5)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 5)) ((-8:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-8:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z5
-- end-independent-proof

-- independent-proof mixed-x6-z5
-- prerequisite none
theorem m15_mixed_x6_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-9:ℝ)*o.x t ^ 6*o.z t ^ 5 - (-10:ℝ)*(o.x t ^ 5 * o.z t ^ 5) - (12:ℝ)*o.x t ^ 5*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 5))) (fun t => (-9:ℝ)*o.x t ^ 6*o.z t ^ 5 - (-10:ℝ)*(o.x t ^ 5 * o.z t ^ 5) - (12:ℝ)*o.x t ^ 5*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 5)) ((-10:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 5)) ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z5
-- end-independent-proof

-- independent-proof oddmean-x7-z4
-- prerequisite none
theorem m15_oddmean_x7_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 4)) = 0 := by
  refine meanZero o (fun t => (1/(-2:ℝ))*(o.x t ^ 7 * o.z t ^ 4)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 4)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 4)) ((-2:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-2:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z4
-- end-independent-proof

-- independent-proof mixed-x7-z4
-- prerequisite none
theorem m15_mixed_x7_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-3:ℝ)*o.x t ^ 7*o.z t ^ 4 - (-4:ℝ)*(o.x t ^ 6 * o.z t ^ 4) - (6:ℝ)*o.x t ^ 6*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 4))) (fun t => (-3:ℝ)*o.x t ^ 7*o.z t ^ 4 - (-4:ℝ)*(o.x t ^ 6 * o.z t ^ 4) - (6:ℝ)*o.x t ^ 6*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 4)) ((-4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 4)) ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z4
-- end-independent-proof

-- independent-proof oddmean-x8-z3
-- prerequisite none
theorem m15_oddmean_x8_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 8 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(4:ℝ))*(o.x t ^ 8 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 8 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 3)) ((4:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(4:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x8_z3
-- end-independent-proof

-- independent-proof mixed-x8-z3
-- prerequisite none
theorem m15_mixed_x8_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (3:ℝ)*o.x t ^ 8*o.z t ^ 3 - (2:ℝ)*(o.x t ^ 7 * o.z t ^ 3) - (0:ℝ)*o.x t ^ 7*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 3))) (fun t => (3:ℝ)*o.x t ^ 8*o.z t ^ 3 - (2:ℝ)*(o.x t ^ 7 * o.z t ^ 3) - (0:ℝ)*o.x t ^ 7*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 3)) ((2:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 3)) ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z3
-- end-independent-proof

-- independent-proof oddmean-x9-z2
-- prerequisite none
theorem m15_oddmean_x9_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(10:ℝ))*(o.x t ^ 9 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 2)) ((10:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(10:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z2
-- end-independent-proof

-- independent-proof mixed-x9-z2
-- prerequisite none
theorem m15_mixed_x9_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (9:ℝ)*o.x t ^ 9*o.z t ^ 2 - (8:ℝ)*(o.x t ^ 8 * o.z t ^ 2) - (-6:ℝ)*o.x t ^ 8*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 2))) (fun t => (9:ℝ)*o.x t ^ 9*o.z t ^ 2 - (8:ℝ)*(o.x t ^ 8 * o.z t ^ 2) - (-6:ℝ)*o.x t ^ 8*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 2)) ((8:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 2)) ((((8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z2
-- end-independent-proof

-- independent-proof oddmean-x0-z12
-- prerequisite none
theorem m15_oddmean_x0_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 12)) = 0 := by
  refine meanZero o (fun t => (1/(-48:ℝ))*(o.x t ^ 0 * o.z t ^ 12)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 12)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 12)) ((-48:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-48:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z12
-- end-independent-proof

-- independent-proof oddmean-x1-z11
-- prerequisite none
theorem m15_oddmean_x1_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-42:ℝ))*(o.x t ^ 1 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 11)) ((-42:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-42:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z11
-- end-independent-proof

-- independent-proof mixed-x1-z11
-- prerequisite none
theorem m15_mixed_x1_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-43:ℝ)*o.x t ^ 1*o.z t ^ 11 - (-44:ℝ)*(o.x t ^ 0 * o.z t ^ 11) - (46:ℝ)*o.x t ^ 0*o.z t ^ 12) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 11))) (fun t => (-43:ℝ)*o.x t ^ 1*o.z t ^ 11 - (-44:ℝ)*(o.x t ^ 0 * o.z t ^ 11) - (46:ℝ)*o.x t ^ 0*o.z t ^ 12) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 11)) ((-44:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 11)) ((((-44:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 11)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z11
-- end-independent-proof

-- independent-proof oddmean-x2-z10
-- prerequisite none
theorem m15_oddmean_x2_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-36:ℝ))*(o.x t ^ 2 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 10)) ((-36:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-36:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z10
-- end-independent-proof

-- independent-proof mixed-x2-z10
-- prerequisite none
theorem m15_mixed_x2_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-37:ℝ)*o.x t ^ 2*o.z t ^ 10 - (-38:ℝ)*(o.x t ^ 1 * o.z t ^ 10) - (40:ℝ)*o.x t ^ 1*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 10))) (fun t => (-37:ℝ)*o.x t ^ 2*o.z t ^ 10 - (-38:ℝ)*(o.x t ^ 1 * o.z t ^ 10) - (40:ℝ)*o.x t ^ 1*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 10)) ((-38:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 10)) ((((-38:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z10
-- end-independent-proof

-- independent-proof oddmean-x3-z9
-- prerequisite none
theorem m15_oddmean_x3_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-30:ℝ))*(o.x t ^ 3 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 9)) ((-30:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-30:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z9
-- end-independent-proof

-- independent-proof mixed-x3-z9
-- prerequisite none
theorem m15_mixed_x3_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-31:ℝ)*o.x t ^ 3*o.z t ^ 9 - (-32:ℝ)*(o.x t ^ 2 * o.z t ^ 9) - (34:ℝ)*o.x t ^ 2*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 9))) (fun t => (-31:ℝ)*o.x t ^ 3*o.z t ^ 9 - (-32:ℝ)*(o.x t ^ 2 * o.z t ^ 9) - (34:ℝ)*o.x t ^ 2*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 9)) ((-32:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 9)) ((((-32:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z9
-- end-independent-proof

-- independent-proof oddmean-x4-z8
-- prerequisite none
theorem m15_oddmean_x4_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-24:ℝ))*(o.x t ^ 4 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 8)) ((-24:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-24:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z8
-- end-independent-proof

-- independent-proof mixed-x4-z8
-- prerequisite none
theorem m15_mixed_x4_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-25:ℝ)*o.x t ^ 4*o.z t ^ 8 - (-26:ℝ)*(o.x t ^ 3 * o.z t ^ 8) - (28:ℝ)*o.x t ^ 3*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 8))) (fun t => (-25:ℝ)*o.x t ^ 4*o.z t ^ 8 - (-26:ℝ)*(o.x t ^ 3 * o.z t ^ 8) - (28:ℝ)*o.x t ^ 3*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 8)) ((-26:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 8)) ((((-26:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z8
-- end-independent-proof

-- independent-proof oddmean-x5-z7
-- prerequisite none
theorem m15_oddmean_x5_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-18:ℝ))*(o.x t ^ 5 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 7)) ((-18:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-18:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z7
-- end-independent-proof

-- independent-proof mixed-x5-z7
-- prerequisite none
theorem m15_mixed_x5_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-19:ℝ)*o.x t ^ 5*o.z t ^ 7 - (-20:ℝ)*(o.x t ^ 4 * o.z t ^ 7) - (22:ℝ)*o.x t ^ 4*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 7))) (fun t => (-19:ℝ)*o.x t ^ 5*o.z t ^ 7 - (-20:ℝ)*(o.x t ^ 4 * o.z t ^ 7) - (22:ℝ)*o.x t ^ 4*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 7)) ((-20:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 7)) ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z7
-- end-independent-proof

-- independent-proof oddmean-x6-z6
-- prerequisite none
theorem m15_oddmean_x6_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 6)) = 0 := by
  refine meanZero o (fun t => (1/(-12:ℝ))*(o.x t ^ 6 * o.z t ^ 6)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 6)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 6)) ((-12:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-12:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z6
-- end-independent-proof

-- independent-proof mixed-x6-z6
-- prerequisite none
theorem m15_mixed_x6_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-13:ℝ)*o.x t ^ 6*o.z t ^ 6 - (-14:ℝ)*(o.x t ^ 5 * o.z t ^ 6) - (16:ℝ)*o.x t ^ 5*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 6))) (fun t => (-13:ℝ)*o.x t ^ 6*o.z t ^ 6 - (-14:ℝ)*(o.x t ^ 5 * o.z t ^ 6) - (16:ℝ)*o.x t ^ 5*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 6)) ((-14:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 6)) ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z6
-- end-independent-proof

-- independent-proof oddmean-x7-z5
-- prerequisite none
theorem m15_oddmean_x7_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 5)) = 0 := by
  refine meanZero o (fun t => (1/(-6:ℝ))*(o.x t ^ 7 * o.z t ^ 5)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 5)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 5)) ((-6:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-6:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z5
-- end-independent-proof

-- independent-proof mixed-x7-z5
-- prerequisite none
theorem m15_mixed_x7_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-7:ℝ)*o.x t ^ 7*o.z t ^ 5 - (-8:ℝ)*(o.x t ^ 6 * o.z t ^ 5) - (10:ℝ)*o.x t ^ 6*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 5))) (fun t => (-7:ℝ)*o.x t ^ 7*o.z t ^ 5 - (-8:ℝ)*(o.x t ^ 6 * o.z t ^ 5) - (10:ℝ)*o.x t ^ 6*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 5)) ((-8:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 5)) ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z5
-- end-independent-proof

-- independent-proof mixed-x8-z4
-- prerequisite none
theorem m15_mixed_x8_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-1:ℝ)*o.x t ^ 8*o.z t ^ 4 - (-2:ℝ)*(o.x t ^ 7 * o.z t ^ 4) - (4:ℝ)*o.x t ^ 7*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 4))) (fun t => (-1:ℝ)*o.x t ^ 8*o.z t ^ 4 - (-2:ℝ)*(o.x t ^ 7 * o.z t ^ 4) - (4:ℝ)*o.x t ^ 7*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 4)) ((-2:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 4)) ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z4
-- end-independent-proof

-- independent-proof oddmean-x9-z3
-- prerequisite none
theorem m15_oddmean_x9_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(6:ℝ))*(o.x t ^ 9 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 3)) ((6:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(6:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z3
-- end-independent-proof

-- independent-proof mixed-x9-z3
-- prerequisite none
theorem m15_mixed_x9_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (5:ℝ)*o.x t ^ 9*o.z t ^ 3 - (4:ℝ)*(o.x t ^ 8 * o.z t ^ 3) - (-2:ℝ)*o.x t ^ 8*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 3))) (fun t => (5:ℝ)*o.x t ^ 9*o.z t ^ 3 - (4:ℝ)*(o.x t ^ 8 * o.z t ^ 3) - (-2:ℝ)*o.x t ^ 8*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 3)) ((4:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 3)) ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z3
-- end-independent-proof

-- independent-proof oddmean-x10-z2
-- prerequisite none
theorem m15_oddmean_x10_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 10 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(12:ℝ))*(o.x t ^ 10 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 10 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 2)) ((12:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(12:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x10_z2
-- end-independent-proof

-- independent-proof mixed-x10-z2
-- prerequisite none
theorem m15_mixed_x10_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (11:ℝ)*o.x t ^ 10*o.z t ^ 2 - (10:ℝ)*(o.x t ^ 9 * o.z t ^ 2) - (-8:ℝ)*o.x t ^ 9*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 9 * o.z t ^ 2))) (fun t => (11:ℝ)*o.x t ^ 10*o.z t ^ 2 - (10:ℝ)*(o.x t ^ 9 * o.z t ^ 2) - (-8:ℝ)*o.x t ^ 9*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 2)) ((10:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 9 * o.z t ^ 2)) ((((10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 9 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x10_z2
-- end-independent-proof

-- independent-proof oddmean-x0-z13
-- prerequisite none
theorem m15_oddmean_x0_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 13)) = 0 := by
  refine meanZero o (fun t => (1/(-52:ℝ))*(o.x t ^ 0 * o.z t ^ 13)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 13)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 13)) ((-52:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-52:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z13
-- end-independent-proof

-- independent-proof oddmean-x1-z12
-- prerequisite none
theorem m15_oddmean_x1_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 12)) = 0 := by
  refine meanZero o (fun t => (1/(-46:ℝ))*(o.x t ^ 1 * o.z t ^ 12)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 12)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 12)) ((-46:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-46:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z12
-- end-independent-proof

-- independent-proof mixed-x1-z12
-- prerequisite none
theorem m15_mixed_x1_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-47:ℝ)*o.x t ^ 1*o.z t ^ 12 - (-48:ℝ)*(o.x t ^ 0 * o.z t ^ 12) - (50:ℝ)*o.x t ^ 0*o.z t ^ 13) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 12))) (fun t => (-47:ℝ)*o.x t ^ 1*o.z t ^ 12 - (-48:ℝ)*(o.x t ^ 0 * o.z t ^ 12) - (50:ℝ)*o.x t ^ 0*o.z t ^ 13) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 12)) ((-48:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 12)) ((((-48:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 12)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z12
-- end-independent-proof

-- independent-proof oddmean-x2-z11
-- prerequisite none
theorem m15_oddmean_x2_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-40:ℝ))*(o.x t ^ 2 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 11)) ((-40:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-40:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z11
-- end-independent-proof

-- independent-proof mixed-x2-z11
-- prerequisite none
theorem m15_mixed_x2_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-41:ℝ)*o.x t ^ 2*o.z t ^ 11 - (-42:ℝ)*(o.x t ^ 1 * o.z t ^ 11) - (44:ℝ)*o.x t ^ 1*o.z t ^ 12) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 11))) (fun t => (-41:ℝ)*o.x t ^ 2*o.z t ^ 11 - (-42:ℝ)*(o.x t ^ 1 * o.z t ^ 11) - (44:ℝ)*o.x t ^ 1*o.z t ^ 12) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 11)) ((-42:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 11)) ((((-42:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 11)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z11
-- end-independent-proof

-- independent-proof oddmean-x3-z10
-- prerequisite none
theorem m15_oddmean_x3_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-34:ℝ))*(o.x t ^ 3 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 10)) ((-34:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-34:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z10
-- end-independent-proof

-- independent-proof mixed-x3-z10
-- prerequisite none
theorem m15_mixed_x3_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-35:ℝ)*o.x t ^ 3*o.z t ^ 10 - (-36:ℝ)*(o.x t ^ 2 * o.z t ^ 10) - (38:ℝ)*o.x t ^ 2*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 10))) (fun t => (-35:ℝ)*o.x t ^ 3*o.z t ^ 10 - (-36:ℝ)*(o.x t ^ 2 * o.z t ^ 10) - (38:ℝ)*o.x t ^ 2*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 10)) ((-36:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 10)) ((((-36:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z10
-- end-independent-proof

-- independent-proof oddmean-x4-z9
-- prerequisite none
theorem m15_oddmean_x4_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-28:ℝ))*(o.x t ^ 4 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 9)) ((-28:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-28:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z9
-- end-independent-proof

-- independent-proof mixed-x4-z9
-- prerequisite none
theorem m15_mixed_x4_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-29:ℝ)*o.x t ^ 4*o.z t ^ 9 - (-30:ℝ)*(o.x t ^ 3 * o.z t ^ 9) - (32:ℝ)*o.x t ^ 3*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 9))) (fun t => (-29:ℝ)*o.x t ^ 4*o.z t ^ 9 - (-30:ℝ)*(o.x t ^ 3 * o.z t ^ 9) - (32:ℝ)*o.x t ^ 3*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 9)) ((-30:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 9)) ((((-30:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z9
-- end-independent-proof

-- independent-proof oddmean-x5-z8
-- prerequisite none
theorem m15_oddmean_x5_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-22:ℝ))*(o.x t ^ 5 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 8)) ((-22:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-22:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z8
-- end-independent-proof

-- independent-proof mixed-x5-z8
-- prerequisite none
theorem m15_mixed_x5_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-23:ℝ)*o.x t ^ 5*o.z t ^ 8 - (-24:ℝ)*(o.x t ^ 4 * o.z t ^ 8) - (26:ℝ)*o.x t ^ 4*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 8))) (fun t => (-23:ℝ)*o.x t ^ 5*o.z t ^ 8 - (-24:ℝ)*(o.x t ^ 4 * o.z t ^ 8) - (26:ℝ)*o.x t ^ 4*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 8)) ((-24:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 8)) ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z8
-- end-independent-proof

-- independent-proof oddmean-x6-z7
-- prerequisite none
theorem m15_oddmean_x6_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-16:ℝ))*(o.x t ^ 6 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 7)) ((-16:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-16:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z7
-- end-independent-proof

-- independent-proof mixed-x6-z7
-- prerequisite none
theorem m15_mixed_x6_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-17:ℝ)*o.x t ^ 6*o.z t ^ 7 - (-18:ℝ)*(o.x t ^ 5 * o.z t ^ 7) - (20:ℝ)*o.x t ^ 5*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 7))) (fun t => (-17:ℝ)*o.x t ^ 6*o.z t ^ 7 - (-18:ℝ)*(o.x t ^ 5 * o.z t ^ 7) - (20:ℝ)*o.x t ^ 5*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 7)) ((-18:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 7)) ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z7
-- end-independent-proof

-- independent-proof oddmean-x7-z6
-- prerequisite none
theorem m15_oddmean_x7_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 6)) = 0 := by
  refine meanZero o (fun t => (1/(-10:ℝ))*(o.x t ^ 7 * o.z t ^ 6)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 6)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 6)) ((-10:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-10:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z6
-- end-independent-proof

-- independent-proof mixed-x7-z6
-- prerequisite none
theorem m15_mixed_x7_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-11:ℝ)*o.x t ^ 7*o.z t ^ 6 - (-12:ℝ)*(o.x t ^ 6 * o.z t ^ 6) - (14:ℝ)*o.x t ^ 6*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 6))) (fun t => (-11:ℝ)*o.x t ^ 7*o.z t ^ 6 - (-12:ℝ)*(o.x t ^ 6 * o.z t ^ 6) - (14:ℝ)*o.x t ^ 6*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 6)) ((-12:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 6)) ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z6
-- end-independent-proof

-- independent-proof oddmean-x8-z5
-- prerequisite none
theorem m15_oddmean_x8_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 8 * o.z t ^ 5)) = 0 := by
  refine meanZero o (fun t => (1/(-4:ℝ))*(o.x t ^ 8 * o.z t ^ 5)) (fun t => o.H t * (o.x t ^ 8 * o.z t ^ 5)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 5)) ((-4:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-4:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x8_z5
-- end-independent-proof

-- independent-proof mixed-x8-z5
-- prerequisite none
theorem m15_mixed_x8_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-5:ℝ)*o.x t ^ 8*o.z t ^ 5 - (-6:ℝ)*(o.x t ^ 7 * o.z t ^ 5) - (8:ℝ)*o.x t ^ 7*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 5))) (fun t => (-5:ℝ)*o.x t ^ 8*o.z t ^ 5 - (-6:ℝ)*(o.x t ^ 7 * o.z t ^ 5) - (8:ℝ)*o.x t ^ 7*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 5)) ((-6:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 5)) ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z5
-- end-independent-proof

-- independent-proof oddmean-x9-z4
-- prerequisite none
theorem m15_oddmean_x9_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 4)) = 0 := by
  refine meanZero o (fun t => (1/(2:ℝ))*(o.x t ^ 9 * o.z t ^ 4)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 4)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 4)) ((2:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(2:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z4
-- end-independent-proof

-- independent-proof mixed-x9-z4
-- prerequisite none
theorem m15_mixed_x9_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (1:ℝ)*o.x t ^ 9*o.z t ^ 4 - (0:ℝ)*(o.x t ^ 8 * o.z t ^ 4) - (2:ℝ)*o.x t ^ 8*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 4))) (fun t => (1:ℝ)*o.x t ^ 9*o.z t ^ 4 - (0:ℝ)*(o.x t ^ 8 * o.z t ^ 4) - (2:ℝ)*o.x t ^ 8*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 4)) ((0:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 4)) ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z4
-- end-independent-proof

-- independent-proof oddmean-x10-z3
-- prerequisite none
theorem m15_oddmean_x10_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 10 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(8:ℝ))*(o.x t ^ 10 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 10 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 3)) ((8:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(8:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x10_z3
-- end-independent-proof

-- independent-proof mixed-x10-z3
-- prerequisite none
theorem m15_mixed_x10_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (7:ℝ)*o.x t ^ 10*o.z t ^ 3 - (6:ℝ)*(o.x t ^ 9 * o.z t ^ 3) - (-4:ℝ)*o.x t ^ 9*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 9 * o.z t ^ 3))) (fun t => (7:ℝ)*o.x t ^ 10*o.z t ^ 3 - (6:ℝ)*(o.x t ^ 9 * o.z t ^ 3) - (-4:ℝ)*o.x t ^ 9*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 3)) ((6:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 9 * o.z t ^ 3)) ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 9 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x10_z3
-- end-independent-proof

-- independent-proof oddmean-x11-z2
-- prerequisite none
theorem m15_oddmean_x11_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 11 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(14:ℝ))*(o.x t ^ 11 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 11 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 2)) ((14:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(14:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x11_z2
-- end-independent-proof

-- independent-proof mixed-x11-z2
-- prerequisite none
theorem m15_mixed_x11_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (13:ℝ)*o.x t ^ 11*o.z t ^ 2 - (12:ℝ)*(o.x t ^ 10 * o.z t ^ 2) - (-10:ℝ)*o.x t ^ 10*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 10 * o.z t ^ 2))) (fun t => (13:ℝ)*o.x t ^ 11*o.z t ^ 2 - (12:ℝ)*(o.x t ^ 10 * o.z t ^ 2) - (-10:ℝ)*o.x t ^ 10*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 2)) ((12:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 10 * o.z t ^ 2)) ((((12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 10 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x11_z2
-- end-independent-proof

-- independent-proof oddmean-x0-z14
-- prerequisite none
theorem m15_oddmean_x0_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 14)) = 0 := by
  refine meanZero o (fun t => (1/(-56:ℝ))*(o.x t ^ 0 * o.z t ^ 14)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 14)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 14)) ((-56:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-56:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z14
-- end-independent-proof

-- independent-proof oddmean-x1-z13
-- prerequisite none
theorem m15_oddmean_x1_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 13)) = 0 := by
  refine meanZero o (fun t => (1/(-50:ℝ))*(o.x t ^ 1 * o.z t ^ 13)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 13)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 13)) ((-50:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-50:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z13
-- end-independent-proof

-- independent-proof mixed-x1-z13
-- prerequisite none
theorem m15_mixed_x1_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-51:ℝ)*o.x t ^ 1*o.z t ^ 13 - (-52:ℝ)*(o.x t ^ 0 * o.z t ^ 13) - (54:ℝ)*o.x t ^ 0*o.z t ^ 14) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 13))) (fun t => (-51:ℝ)*o.x t ^ 1*o.z t ^ 13 - (-52:ℝ)*(o.x t ^ 0 * o.z t ^ 13) - (54:ℝ)*o.x t ^ 0*o.z t ^ 14) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 13)) ((-52:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 13)) ((((-52:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 13)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z13
-- end-independent-proof

-- independent-proof oddmean-x2-z12
-- prerequisite none
theorem m15_oddmean_x2_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 12)) = 0 := by
  refine meanZero o (fun t => (1/(-44:ℝ))*(o.x t ^ 2 * o.z t ^ 12)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 12)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 12)) ((-44:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-44:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z12
-- end-independent-proof

-- independent-proof mixed-x2-z12
-- prerequisite none
theorem m15_mixed_x2_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-45:ℝ)*o.x t ^ 2*o.z t ^ 12 - (-46:ℝ)*(o.x t ^ 1 * o.z t ^ 12) - (48:ℝ)*o.x t ^ 1*o.z t ^ 13) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 12))) (fun t => (-45:ℝ)*o.x t ^ 2*o.z t ^ 12 - (-46:ℝ)*(o.x t ^ 1 * o.z t ^ 12) - (48:ℝ)*o.x t ^ 1*o.z t ^ 13) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 12)) ((-46:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 12)) ((((-46:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 12)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z12
-- end-independent-proof

-- independent-proof oddmean-x3-z11
-- prerequisite none
theorem m15_oddmean_x3_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-38:ℝ))*(o.x t ^ 3 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 11)) ((-38:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-38:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z11
-- end-independent-proof

-- independent-proof mixed-x3-z11
-- prerequisite none
theorem m15_mixed_x3_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-39:ℝ)*o.x t ^ 3*o.z t ^ 11 - (-40:ℝ)*(o.x t ^ 2 * o.z t ^ 11) - (42:ℝ)*o.x t ^ 2*o.z t ^ 12) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 11))) (fun t => (-39:ℝ)*o.x t ^ 3*o.z t ^ 11 - (-40:ℝ)*(o.x t ^ 2 * o.z t ^ 11) - (42:ℝ)*o.x t ^ 2*o.z t ^ 12) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 11)) ((-40:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 11)) ((((-40:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 11)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z11
-- end-independent-proof

-- independent-proof oddmean-x4-z10
-- prerequisite none
theorem m15_oddmean_x4_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-32:ℝ))*(o.x t ^ 4 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 10)) ((-32:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-32:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z10
-- end-independent-proof

-- independent-proof mixed-x4-z10
-- prerequisite none
theorem m15_mixed_x4_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-33:ℝ)*o.x t ^ 4*o.z t ^ 10 - (-34:ℝ)*(o.x t ^ 3 * o.z t ^ 10) - (36:ℝ)*o.x t ^ 3*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 10))) (fun t => (-33:ℝ)*o.x t ^ 4*o.z t ^ 10 - (-34:ℝ)*(o.x t ^ 3 * o.z t ^ 10) - (36:ℝ)*o.x t ^ 3*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 10)) ((-34:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 10)) ((((-34:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z10
-- end-independent-proof

-- independent-proof oddmean-x5-z9
-- prerequisite none
theorem m15_oddmean_x5_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-26:ℝ))*(o.x t ^ 5 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 9)) ((-26:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-26:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z9
-- end-independent-proof

-- independent-proof mixed-x5-z9
-- prerequisite none
theorem m15_mixed_x5_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-27:ℝ)*o.x t ^ 5*o.z t ^ 9 - (-28:ℝ)*(o.x t ^ 4 * o.z t ^ 9) - (30:ℝ)*o.x t ^ 4*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 9))) (fun t => (-27:ℝ)*o.x t ^ 5*o.z t ^ 9 - (-28:ℝ)*(o.x t ^ 4 * o.z t ^ 9) - (30:ℝ)*o.x t ^ 4*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 9)) ((-28:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 9)) ((((-28:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z9
-- end-independent-proof

-- independent-proof oddmean-x6-z8
-- prerequisite none
theorem m15_oddmean_x6_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-20:ℝ))*(o.x t ^ 6 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 8)) ((-20:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-20:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z8
-- end-independent-proof

-- independent-proof mixed-x6-z8
-- prerequisite none
theorem m15_mixed_x6_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-21:ℝ)*o.x t ^ 6*o.z t ^ 8 - (-22:ℝ)*(o.x t ^ 5 * o.z t ^ 8) - (24:ℝ)*o.x t ^ 5*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 8))) (fun t => (-21:ℝ)*o.x t ^ 6*o.z t ^ 8 - (-22:ℝ)*(o.x t ^ 5 * o.z t ^ 8) - (24:ℝ)*o.x t ^ 5*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 8)) ((-22:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 8)) ((((-22:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z8
-- end-independent-proof

-- independent-proof oddmean-x7-z7
-- prerequisite none
theorem m15_oddmean_x7_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-14:ℝ))*(o.x t ^ 7 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 7)) ((-14:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-14:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z7
-- end-independent-proof

-- independent-proof mixed-x7-z7
-- prerequisite none
theorem m15_mixed_x7_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-15:ℝ)*o.x t ^ 7*o.z t ^ 7 - (-16:ℝ)*(o.x t ^ 6 * o.z t ^ 7) - (18:ℝ)*o.x t ^ 6*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 7))) (fun t => (-15:ℝ)*o.x t ^ 7*o.z t ^ 7 - (-16:ℝ)*(o.x t ^ 6 * o.z t ^ 7) - (18:ℝ)*o.x t ^ 6*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 7)) ((-16:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 7)) ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z7
-- end-independent-proof

-- independent-proof oddmean-x8-z6
-- prerequisite none
theorem m15_oddmean_x8_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 8 * o.z t ^ 6)) = 0 := by
  refine meanZero o (fun t => (1/(-8:ℝ))*(o.x t ^ 8 * o.z t ^ 6)) (fun t => o.H t * (o.x t ^ 8 * o.z t ^ 6)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 6)) ((-8:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-8:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x8_z6
-- end-independent-proof

-- independent-proof mixed-x8-z6
-- prerequisite none
theorem m15_mixed_x8_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-9:ℝ)*o.x t ^ 8*o.z t ^ 6 - (-10:ℝ)*(o.x t ^ 7 * o.z t ^ 6) - (12:ℝ)*o.x t ^ 7*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 6))) (fun t => (-9:ℝ)*o.x t ^ 8*o.z t ^ 6 - (-10:ℝ)*(o.x t ^ 7 * o.z t ^ 6) - (12:ℝ)*o.x t ^ 7*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 6)) ((-10:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 6)) ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z6
-- end-independent-proof

-- independent-proof oddmean-x9-z5
-- prerequisite none
theorem m15_oddmean_x9_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 5)) = 0 := by
  refine meanZero o (fun t => (1/(-2:ℝ))*(o.x t ^ 9 * o.z t ^ 5)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 5)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 5)) ((-2:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-2:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z5
-- end-independent-proof

-- independent-proof mixed-x9-z5
-- prerequisite none
theorem m15_mixed_x9_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-3:ℝ)*o.x t ^ 9*o.z t ^ 5 - (-4:ℝ)*(o.x t ^ 8 * o.z t ^ 5) - (6:ℝ)*o.x t ^ 8*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 5))) (fun t => (-3:ℝ)*o.x t ^ 9*o.z t ^ 5 - (-4:ℝ)*(o.x t ^ 8 * o.z t ^ 5) - (6:ℝ)*o.x t ^ 8*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 5)) ((-4:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 5)) ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z5
-- end-independent-proof

-- independent-proof oddmean-x10-z4
-- prerequisite none
theorem m15_oddmean_x10_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 10 * o.z t ^ 4)) = 0 := by
  refine meanZero o (fun t => (1/(4:ℝ))*(o.x t ^ 10 * o.z t ^ 4)) (fun t => o.H t * (o.x t ^ 10 * o.z t ^ 4)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 4)) ((4:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(4:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x10_z4
-- end-independent-proof

-- independent-proof mixed-x10-z4
-- prerequisite none
theorem m15_mixed_x10_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (3:ℝ)*o.x t ^ 10*o.z t ^ 4 - (2:ℝ)*(o.x t ^ 9 * o.z t ^ 4) - (0:ℝ)*o.x t ^ 9*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 9 * o.z t ^ 4))) (fun t => (3:ℝ)*o.x t ^ 10*o.z t ^ 4 - (2:ℝ)*(o.x t ^ 9 * o.z t ^ 4) - (0:ℝ)*o.x t ^ 9*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 4)) ((2:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 9 * o.z t ^ 4)) ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 9 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x10_z4
-- end-independent-proof

-- independent-proof oddmean-x11-z3
-- prerequisite none
theorem m15_oddmean_x11_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 11 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(10:ℝ))*(o.x t ^ 11 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 11 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 3)) ((10:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(10:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x11_z3
-- end-independent-proof

-- independent-proof mixed-x11-z3
-- prerequisite none
theorem m15_mixed_x11_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (9:ℝ)*o.x t ^ 11*o.z t ^ 3 - (8:ℝ)*(o.x t ^ 10 * o.z t ^ 3) - (-6:ℝ)*o.x t ^ 10*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 10 * o.z t ^ 3))) (fun t => (9:ℝ)*o.x t ^ 11*o.z t ^ 3 - (8:ℝ)*(o.x t ^ 10 * o.z t ^ 3) - (-6:ℝ)*o.x t ^ 10*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 3)) ((8:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 10 * o.z t ^ 3)) ((((8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 10 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x11_z3
-- end-independent-proof

-- independent-proof oddmean-x12-z2
-- prerequisite none
theorem m15_oddmean_x12_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 12 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(16:ℝ))*(o.x t ^ 12 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 12 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 2)) ((16:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(16:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x12_z2
-- end-independent-proof

-- independent-proof mixed-x12-z2
-- prerequisite none
theorem m15_mixed_x12_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (15:ℝ)*o.x t ^ 12*o.z t ^ 2 - (14:ℝ)*(o.x t ^ 11 * o.z t ^ 2) - (-12:ℝ)*o.x t ^ 11*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 11 * o.z t ^ 2))) (fun t => (15:ℝ)*o.x t ^ 12*o.z t ^ 2 - (14:ℝ)*(o.x t ^ 11 * o.z t ^ 2) - (-12:ℝ)*o.x t ^ 11*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 2)) ((14:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 11 * o.z t ^ 2)) ((((14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 11 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x12_z2
-- end-independent-proof

-- independent-proof oddmean-x0-z15
-- prerequisite none
theorem m15_oddmean_x0_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 15)) = 0 := by
  refine meanZero o (fun t => (1/(-60:ℝ))*(o.x t ^ 0 * o.z t ^ 15)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 15)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 15)) ((-60:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-60:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z15
-- end-independent-proof

-- independent-proof oddmean-x1-z14
-- prerequisite none
theorem m15_oddmean_x1_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 14)) = 0 := by
  refine meanZero o (fun t => (1/(-54:ℝ))*(o.x t ^ 1 * o.z t ^ 14)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 14)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 14)) ((-54:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-54:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z14
-- end-independent-proof

-- independent-proof mixed-x1-z14
-- prerequisite none
theorem m15_mixed_x1_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-55:ℝ)*o.x t ^ 1*o.z t ^ 14 - (-56:ℝ)*(o.x t ^ 0 * o.z t ^ 14) - (58:ℝ)*o.x t ^ 0*o.z t ^ 15) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 14))) (fun t => (-55:ℝ)*o.x t ^ 1*o.z t ^ 14 - (-56:ℝ)*(o.x t ^ 0 * o.z t ^ 14) - (58:ℝ)*o.x t ^ 0*o.z t ^ 15) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 14)) ((-56:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 14)) ((((-56:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 14)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z14
-- end-independent-proof

-- independent-proof oddmean-x2-z13
-- prerequisite none
theorem m15_oddmean_x2_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 13)) = 0 := by
  refine meanZero o (fun t => (1/(-48:ℝ))*(o.x t ^ 2 * o.z t ^ 13)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 13)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 13)) ((-48:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-48:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z13
-- end-independent-proof

-- independent-proof mixed-x2-z13
-- prerequisite none
theorem m15_mixed_x2_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-49:ℝ)*o.x t ^ 2*o.z t ^ 13 - (-50:ℝ)*(o.x t ^ 1 * o.z t ^ 13) - (52:ℝ)*o.x t ^ 1*o.z t ^ 14) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 13))) (fun t => (-49:ℝ)*o.x t ^ 2*o.z t ^ 13 - (-50:ℝ)*(o.x t ^ 1 * o.z t ^ 13) - (52:ℝ)*o.x t ^ 1*o.z t ^ 14) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 13)) ((-50:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 13)) ((((-50:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 13)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z13
-- end-independent-proof

-- independent-proof oddmean-x3-z12
-- prerequisite none
theorem m15_oddmean_x3_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 12)) = 0 := by
  refine meanZero o (fun t => (1/(-42:ℝ))*(o.x t ^ 3 * o.z t ^ 12)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 12)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 12)) ((-42:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-42:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z12
-- end-independent-proof

-- independent-proof mixed-x3-z12
-- prerequisite none
theorem m15_mixed_x3_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-43:ℝ)*o.x t ^ 3*o.z t ^ 12 - (-44:ℝ)*(o.x t ^ 2 * o.z t ^ 12) - (46:ℝ)*o.x t ^ 2*o.z t ^ 13) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 12))) (fun t => (-43:ℝ)*o.x t ^ 3*o.z t ^ 12 - (-44:ℝ)*(o.x t ^ 2 * o.z t ^ 12) - (46:ℝ)*o.x t ^ 2*o.z t ^ 13) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 12)) ((-44:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 12)) ((((-44:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 12)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z12
-- end-independent-proof

-- independent-proof oddmean-x4-z11
-- prerequisite none
theorem m15_oddmean_x4_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-36:ℝ))*(o.x t ^ 4 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 11)) ((-36:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-36:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z11
-- end-independent-proof

-- independent-proof mixed-x4-z11
-- prerequisite none
theorem m15_mixed_x4_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-37:ℝ)*o.x t ^ 4*o.z t ^ 11 - (-38:ℝ)*(o.x t ^ 3 * o.z t ^ 11) - (40:ℝ)*o.x t ^ 3*o.z t ^ 12) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 11))) (fun t => (-37:ℝ)*o.x t ^ 4*o.z t ^ 11 - (-38:ℝ)*(o.x t ^ 3 * o.z t ^ 11) - (40:ℝ)*o.x t ^ 3*o.z t ^ 12) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 11)) ((-38:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 11)) ((((-38:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 11)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z11
-- end-independent-proof

-- independent-proof oddmean-x5-z10
-- prerequisite none
theorem m15_oddmean_x5_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-30:ℝ))*(o.x t ^ 5 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 10)) ((-30:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-30:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z10
-- end-independent-proof

-- independent-proof mixed-x5-z10
-- prerequisite none
theorem m15_mixed_x5_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-31:ℝ)*o.x t ^ 5*o.z t ^ 10 - (-32:ℝ)*(o.x t ^ 4 * o.z t ^ 10) - (34:ℝ)*o.x t ^ 4*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 10))) (fun t => (-31:ℝ)*o.x t ^ 5*o.z t ^ 10 - (-32:ℝ)*(o.x t ^ 4 * o.z t ^ 10) - (34:ℝ)*o.x t ^ 4*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 10)) ((-32:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 10)) ((((-32:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z10
-- end-independent-proof

-- independent-proof oddmean-x6-z9
-- prerequisite none
theorem m15_oddmean_x6_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-24:ℝ))*(o.x t ^ 6 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 9)) ((-24:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-24:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z9
-- end-independent-proof

-- independent-proof mixed-x6-z9
-- prerequisite none
theorem m15_mixed_x6_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-25:ℝ)*o.x t ^ 6*o.z t ^ 9 - (-26:ℝ)*(o.x t ^ 5 * o.z t ^ 9) - (28:ℝ)*o.x t ^ 5*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 9))) (fun t => (-25:ℝ)*o.x t ^ 6*o.z t ^ 9 - (-26:ℝ)*(o.x t ^ 5 * o.z t ^ 9) - (28:ℝ)*o.x t ^ 5*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 9)) ((-26:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 9)) ((((-26:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z9
-- end-independent-proof

-- independent-proof oddmean-x7-z8
-- prerequisite none
theorem m15_oddmean_x7_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-18:ℝ))*(o.x t ^ 7 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 8)) ((-18:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-18:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z8
-- end-independent-proof

-- independent-proof mixed-x7-z8
-- prerequisite none
theorem m15_mixed_x7_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-19:ℝ)*o.x t ^ 7*o.z t ^ 8 - (-20:ℝ)*(o.x t ^ 6 * o.z t ^ 8) - (22:ℝ)*o.x t ^ 6*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 8))) (fun t => (-19:ℝ)*o.x t ^ 7*o.z t ^ 8 - (-20:ℝ)*(o.x t ^ 6 * o.z t ^ 8) - (22:ℝ)*o.x t ^ 6*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 8)) ((-20:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 8)) ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z8
-- end-independent-proof

-- independent-proof oddmean-x8-z7
-- prerequisite none
theorem m15_oddmean_x8_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 8 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-12:ℝ))*(o.x t ^ 8 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 8 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 7)) ((-12:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-12:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x8_z7
-- end-independent-proof

-- independent-proof mixed-x8-z7
-- prerequisite none
theorem m15_mixed_x8_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-13:ℝ)*o.x t ^ 8*o.z t ^ 7 - (-14:ℝ)*(o.x t ^ 7 * o.z t ^ 7) - (16:ℝ)*o.x t ^ 7*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 7))) (fun t => (-13:ℝ)*o.x t ^ 8*o.z t ^ 7 - (-14:ℝ)*(o.x t ^ 7 * o.z t ^ 7) - (16:ℝ)*o.x t ^ 7*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 7)) ((-14:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 7)) ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z7
-- end-independent-proof

-- independent-proof oddmean-x9-z6
-- prerequisite none
theorem m15_oddmean_x9_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 6)) = 0 := by
  refine meanZero o (fun t => (1/(-6:ℝ))*(o.x t ^ 9 * o.z t ^ 6)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 6)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 6)) ((-6:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-6:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z6
-- end-independent-proof

-- independent-proof mixed-x9-z6
-- prerequisite none
theorem m15_mixed_x9_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-7:ℝ)*o.x t ^ 9*o.z t ^ 6 - (-8:ℝ)*(o.x t ^ 8 * o.z t ^ 6) - (10:ℝ)*o.x t ^ 8*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 6))) (fun t => (-7:ℝ)*o.x t ^ 9*o.z t ^ 6 - (-8:ℝ)*(o.x t ^ 8 * o.z t ^ 6) - (10:ℝ)*o.x t ^ 8*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 6)) ((-8:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 6)) ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z6
-- end-independent-proof

-- independent-proof mixed-x10-z5
-- prerequisite none
theorem m15_mixed_x10_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-1:ℝ)*o.x t ^ 10*o.z t ^ 5 - (-2:ℝ)*(o.x t ^ 9 * o.z t ^ 5) - (4:ℝ)*o.x t ^ 9*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 9 * o.z t ^ 5))) (fun t => (-1:ℝ)*o.x t ^ 10*o.z t ^ 5 - (-2:ℝ)*(o.x t ^ 9 * o.z t ^ 5) - (4:ℝ)*o.x t ^ 9*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 5)) ((-2:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 9 * o.z t ^ 5)) ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 9 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x10_z5
-- end-independent-proof

-- independent-proof oddmean-x11-z4
-- prerequisite none
theorem m15_oddmean_x11_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 11 * o.z t ^ 4)) = 0 := by
  refine meanZero o (fun t => (1/(6:ℝ))*(o.x t ^ 11 * o.z t ^ 4)) (fun t => o.H t * (o.x t ^ 11 * o.z t ^ 4)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 4)) ((6:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(6:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x11_z4
-- end-independent-proof

-- independent-proof mixed-x11-z4
-- prerequisite none
theorem m15_mixed_x11_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (5:ℝ)*o.x t ^ 11*o.z t ^ 4 - (4:ℝ)*(o.x t ^ 10 * o.z t ^ 4) - (-2:ℝ)*o.x t ^ 10*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 10 * o.z t ^ 4))) (fun t => (5:ℝ)*o.x t ^ 11*o.z t ^ 4 - (4:ℝ)*(o.x t ^ 10 * o.z t ^ 4) - (-2:ℝ)*o.x t ^ 10*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 4)) ((4:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 10 * o.z t ^ 4)) ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 10 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x11_z4
-- end-independent-proof

-- independent-proof oddmean-x12-z3
-- prerequisite none
theorem m15_oddmean_x12_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 12 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(12:ℝ))*(o.x t ^ 12 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 12 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 3)) ((12:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(12:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x12_z3
-- end-independent-proof

-- independent-proof mixed-x12-z3
-- prerequisite none
theorem m15_mixed_x12_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (11:ℝ)*o.x t ^ 12*o.z t ^ 3 - (10:ℝ)*(o.x t ^ 11 * o.z t ^ 3) - (-8:ℝ)*o.x t ^ 11*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 11 * o.z t ^ 3))) (fun t => (11:ℝ)*o.x t ^ 12*o.z t ^ 3 - (10:ℝ)*(o.x t ^ 11 * o.z t ^ 3) - (-8:ℝ)*o.x t ^ 11*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 3)) ((10:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 11 * o.z t ^ 3)) ((((10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 11 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x12_z3
-- end-independent-proof

-- independent-proof oddmean-x13-z2
-- prerequisite none
theorem m15_oddmean_x13_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 13 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(18:ℝ))*(o.x t ^ 13 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 13 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 2)) ((18:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(18:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x13_z2
-- end-independent-proof

-- independent-proof mixed-x13-z2
-- prerequisite none
theorem m15_mixed_x13_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (17:ℝ)*o.x t ^ 13*o.z t ^ 2 - (16:ℝ)*(o.x t ^ 12 * o.z t ^ 2) - (-14:ℝ)*o.x t ^ 12*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 12 * o.z t ^ 2))) (fun t => (17:ℝ)*o.x t ^ 13*o.z t ^ 2 - (16:ℝ)*(o.x t ^ 12 * o.z t ^ 2) - (-14:ℝ)*o.x t ^ 12*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 2)) ((16:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 12 * o.z t ^ 2)) ((((16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 12 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x13_z2
-- end-independent-proof

-- independent-proof oddmean-x0-z16
-- prerequisite none
theorem m15_oddmean_x0_z16 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 16)) = 0 := by
  refine meanZero o (fun t => (1/(-64:ℝ))*(o.x t ^ 0 * o.z t ^ 16)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 16)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 16)) ((-64:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 16)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 16) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-64:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z16
-- end-independent-proof

-- independent-proof oddmean-x1-z15
-- prerequisite none
theorem m15_oddmean_x1_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 15)) = 0 := by
  refine meanZero o (fun t => (1/(-58:ℝ))*(o.x t ^ 1 * o.z t ^ 15)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 15)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 15)) ((-58:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-58:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z15
-- end-independent-proof

-- independent-proof mixed-x1-z15
-- prerequisite none
theorem m15_mixed_x1_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-59:ℝ)*o.x t ^ 1*o.z t ^ 15 - (-60:ℝ)*(o.x t ^ 0 * o.z t ^ 15) - (62:ℝ)*o.x t ^ 0*o.z t ^ 16) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 15))) (fun t => (-59:ℝ)*o.x t ^ 1*o.z t ^ 15 - (-60:ℝ)*(o.x t ^ 0 * o.z t ^ 15) - (62:ℝ)*o.x t ^ 0*o.z t ^ 16) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 15)) ((-60:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 15)) ((((-60:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 15)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z15
-- end-independent-proof

-- independent-proof oddmean-x2-z14
-- prerequisite none
theorem m15_oddmean_x2_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 14)) = 0 := by
  refine meanZero o (fun t => (1/(-52:ℝ))*(o.x t ^ 2 * o.z t ^ 14)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 14)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 14)) ((-52:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-52:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z14
-- end-independent-proof

-- independent-proof mixed-x2-z14
-- prerequisite none
theorem m15_mixed_x2_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-53:ℝ)*o.x t ^ 2*o.z t ^ 14 - (-54:ℝ)*(o.x t ^ 1 * o.z t ^ 14) - (56:ℝ)*o.x t ^ 1*o.z t ^ 15) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 14))) (fun t => (-53:ℝ)*o.x t ^ 2*o.z t ^ 14 - (-54:ℝ)*(o.x t ^ 1 * o.z t ^ 14) - (56:ℝ)*o.x t ^ 1*o.z t ^ 15) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 14)) ((-54:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 14)) ((((-54:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 14)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z14
-- end-independent-proof

-- independent-proof oddmean-x3-z13
-- prerequisite none
theorem m15_oddmean_x3_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 13)) = 0 := by
  refine meanZero o (fun t => (1/(-46:ℝ))*(o.x t ^ 3 * o.z t ^ 13)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 13)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 13)) ((-46:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-46:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z13
-- end-independent-proof

-- independent-proof mixed-x3-z13
-- prerequisite none
theorem m15_mixed_x3_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-47:ℝ)*o.x t ^ 3*o.z t ^ 13 - (-48:ℝ)*(o.x t ^ 2 * o.z t ^ 13) - (50:ℝ)*o.x t ^ 2*o.z t ^ 14) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 13))) (fun t => (-47:ℝ)*o.x t ^ 3*o.z t ^ 13 - (-48:ℝ)*(o.x t ^ 2 * o.z t ^ 13) - (50:ℝ)*o.x t ^ 2*o.z t ^ 14) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 13)) ((-48:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 13)) ((((-48:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 13)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z13
-- end-independent-proof

-- independent-proof oddmean-x4-z12
-- prerequisite none
theorem m15_oddmean_x4_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 12)) = 0 := by
  refine meanZero o (fun t => (1/(-40:ℝ))*(o.x t ^ 4 * o.z t ^ 12)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 12)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 12)) ((-40:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-40:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z12
-- end-independent-proof

-- independent-proof mixed-x4-z12
-- prerequisite none
theorem m15_mixed_x4_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-41:ℝ)*o.x t ^ 4*o.z t ^ 12 - (-42:ℝ)*(o.x t ^ 3 * o.z t ^ 12) - (44:ℝ)*o.x t ^ 3*o.z t ^ 13) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 12))) (fun t => (-41:ℝ)*o.x t ^ 4*o.z t ^ 12 - (-42:ℝ)*(o.x t ^ 3 * o.z t ^ 12) - (44:ℝ)*o.x t ^ 3*o.z t ^ 13) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 12)) ((-42:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 12)) ((((-42:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 12)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z12
-- end-independent-proof

-- independent-proof oddmean-x5-z11
-- prerequisite none
theorem m15_oddmean_x5_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-34:ℝ))*(o.x t ^ 5 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 11)) ((-34:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-34:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z11
-- end-independent-proof

-- independent-proof mixed-x5-z11
-- prerequisite none
theorem m15_mixed_x5_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-35:ℝ)*o.x t ^ 5*o.z t ^ 11 - (-36:ℝ)*(o.x t ^ 4 * o.z t ^ 11) - (38:ℝ)*o.x t ^ 4*o.z t ^ 12) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 11))) (fun t => (-35:ℝ)*o.x t ^ 5*o.z t ^ 11 - (-36:ℝ)*(o.x t ^ 4 * o.z t ^ 11) - (38:ℝ)*o.x t ^ 4*o.z t ^ 12) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 11)) ((-36:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 11)) ((((-36:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 11)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z11
-- end-independent-proof

-- independent-proof oddmean-x6-z10
-- prerequisite none
theorem m15_oddmean_x6_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-28:ℝ))*(o.x t ^ 6 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 10)) ((-28:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-28:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z10
-- end-independent-proof

-- independent-proof mixed-x6-z10
-- prerequisite none
theorem m15_mixed_x6_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-29:ℝ)*o.x t ^ 6*o.z t ^ 10 - (-30:ℝ)*(o.x t ^ 5 * o.z t ^ 10) - (32:ℝ)*o.x t ^ 5*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 10))) (fun t => (-29:ℝ)*o.x t ^ 6*o.z t ^ 10 - (-30:ℝ)*(o.x t ^ 5 * o.z t ^ 10) - (32:ℝ)*o.x t ^ 5*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 10)) ((-30:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 10)) ((((-30:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z10
-- end-independent-proof

-- independent-proof oddmean-x7-z9
-- prerequisite none
theorem m15_oddmean_x7_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-22:ℝ))*(o.x t ^ 7 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 9)) ((-22:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-22:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z9
-- end-independent-proof

-- independent-proof mixed-x7-z9
-- prerequisite none
theorem m15_mixed_x7_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-23:ℝ)*o.x t ^ 7*o.z t ^ 9 - (-24:ℝ)*(o.x t ^ 6 * o.z t ^ 9) - (26:ℝ)*o.x t ^ 6*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 9))) (fun t => (-23:ℝ)*o.x t ^ 7*o.z t ^ 9 - (-24:ℝ)*(o.x t ^ 6 * o.z t ^ 9) - (26:ℝ)*o.x t ^ 6*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 9)) ((-24:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 9)) ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z9
-- end-independent-proof

-- independent-proof oddmean-x8-z8
-- prerequisite none
theorem m15_oddmean_x8_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 8 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-16:ℝ))*(o.x t ^ 8 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 8 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 8)) ((-16:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-16:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x8_z8
-- end-independent-proof

-- independent-proof mixed-x8-z8
-- prerequisite none
theorem m15_mixed_x8_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-17:ℝ)*o.x t ^ 8*o.z t ^ 8 - (-18:ℝ)*(o.x t ^ 7 * o.z t ^ 8) - (20:ℝ)*o.x t ^ 7*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 8))) (fun t => (-17:ℝ)*o.x t ^ 8*o.z t ^ 8 - (-18:ℝ)*(o.x t ^ 7 * o.z t ^ 8) - (20:ℝ)*o.x t ^ 7*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 8)) ((-18:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 8)) ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z8
-- end-independent-proof

-- independent-proof oddmean-x9-z7
-- prerequisite none
theorem m15_oddmean_x9_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-10:ℝ))*(o.x t ^ 9 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 7)) ((-10:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-10:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z7
-- end-independent-proof

-- independent-proof mixed-x9-z7
-- prerequisite none
theorem m15_mixed_x9_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-11:ℝ)*o.x t ^ 9*o.z t ^ 7 - (-12:ℝ)*(o.x t ^ 8 * o.z t ^ 7) - (14:ℝ)*o.x t ^ 8*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 7))) (fun t => (-11:ℝ)*o.x t ^ 9*o.z t ^ 7 - (-12:ℝ)*(o.x t ^ 8 * o.z t ^ 7) - (14:ℝ)*o.x t ^ 8*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 7)) ((-12:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 7)) ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z7
-- end-independent-proof

-- independent-proof oddmean-x10-z6
-- prerequisite none
theorem m15_oddmean_x10_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 10 * o.z t ^ 6)) = 0 := by
  refine meanZero o (fun t => (1/(-4:ℝ))*(o.x t ^ 10 * o.z t ^ 6)) (fun t => o.H t * (o.x t ^ 10 * o.z t ^ 6)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 6)) ((-4:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-4:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x10_z6
-- end-independent-proof

-- independent-proof mixed-x10-z6
-- prerequisite none
theorem m15_mixed_x10_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-5:ℝ)*o.x t ^ 10*o.z t ^ 6 - (-6:ℝ)*(o.x t ^ 9 * o.z t ^ 6) - (8:ℝ)*o.x t ^ 9*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 9 * o.z t ^ 6))) (fun t => (-5:ℝ)*o.x t ^ 10*o.z t ^ 6 - (-6:ℝ)*(o.x t ^ 9 * o.z t ^ 6) - (8:ℝ)*o.x t ^ 9*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 6)) ((-6:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 9 * o.z t ^ 6)) ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 9 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x10_z6
-- end-independent-proof

-- independent-proof oddmean-x11-z5
-- prerequisite none
theorem m15_oddmean_x11_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 11 * o.z t ^ 5)) = 0 := by
  refine meanZero o (fun t => (1/(2:ℝ))*(o.x t ^ 11 * o.z t ^ 5)) (fun t => o.H t * (o.x t ^ 11 * o.z t ^ 5)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 5)) ((2:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(2:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x11_z5
-- end-independent-proof

-- independent-proof mixed-x11-z5
-- prerequisite none
theorem m15_mixed_x11_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (1:ℝ)*o.x t ^ 11*o.z t ^ 5 - (0:ℝ)*(o.x t ^ 10 * o.z t ^ 5) - (2:ℝ)*o.x t ^ 10*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 10 * o.z t ^ 5))) (fun t => (1:ℝ)*o.x t ^ 11*o.z t ^ 5 - (0:ℝ)*(o.x t ^ 10 * o.z t ^ 5) - (2:ℝ)*o.x t ^ 10*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 5)) ((0:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 10 * o.z t ^ 5)) ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 10 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x11_z5
-- end-independent-proof

-- independent-proof oddmean-x12-z4
-- prerequisite none
theorem m15_oddmean_x12_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 12 * o.z t ^ 4)) = 0 := by
  refine meanZero o (fun t => (1/(8:ℝ))*(o.x t ^ 12 * o.z t ^ 4)) (fun t => o.H t * (o.x t ^ 12 * o.z t ^ 4)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 4)) ((8:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(8:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x12_z4
-- end-independent-proof

-- independent-proof mixed-x12-z4
-- prerequisite none
theorem m15_mixed_x12_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (7:ℝ)*o.x t ^ 12*o.z t ^ 4 - (6:ℝ)*(o.x t ^ 11 * o.z t ^ 4) - (-4:ℝ)*o.x t ^ 11*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 11 * o.z t ^ 4))) (fun t => (7:ℝ)*o.x t ^ 12*o.z t ^ 4 - (6:ℝ)*(o.x t ^ 11 * o.z t ^ 4) - (-4:ℝ)*o.x t ^ 11*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 4)) ((6:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 11 * o.z t ^ 4)) ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 11 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x12_z4
-- end-independent-proof

-- independent-proof oddmean-x13-z3
-- prerequisite none
theorem m15_oddmean_x13_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 13 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(14:ℝ))*(o.x t ^ 13 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 13 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 3)) ((14:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(14:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x13_z3
-- end-independent-proof

-- independent-proof mixed-x13-z3
-- prerequisite none
theorem m15_mixed_x13_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (13:ℝ)*o.x t ^ 13*o.z t ^ 3 - (12:ℝ)*(o.x t ^ 12 * o.z t ^ 3) - (-10:ℝ)*o.x t ^ 12*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 12 * o.z t ^ 3))) (fun t => (13:ℝ)*o.x t ^ 13*o.z t ^ 3 - (12:ℝ)*(o.x t ^ 12 * o.z t ^ 3) - (-10:ℝ)*o.x t ^ 12*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 3)) ((12:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 12 * o.z t ^ 3)) ((((12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 12 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x13_z3
-- end-independent-proof

-- independent-proof oddmean-x14-z2
-- prerequisite none
theorem m15_oddmean_x14_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 14 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(20:ℝ))*(o.x t ^ 14 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 14 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 14 * o.z t ^ 2)) ((20:ℝ)*o.H t*(o.x t ^ 14 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 14).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(20:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x14_z2
-- end-independent-proof

-- independent-proof mixed-x14-z2
-- prerequisite none
theorem m15_mixed_x14_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (19:ℝ)*o.x t ^ 14*o.z t ^ 2 - (18:ℝ)*(o.x t ^ 13 * o.z t ^ 2) - (-16:ℝ)*o.x t ^ 13*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 13 * o.z t ^ 2))) (fun t => (19:ℝ)*o.x t ^ 14*o.z t ^ 2 - (18:ℝ)*(o.x t ^ 13 * o.z t ^ 2) - (-16:ℝ)*o.x t ^ 13*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 2)) ((18:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 13 * o.z t ^ 2)) ((((18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 13 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x14_z2
-- end-independent-proof

-- independent-proof oddmean-x0-z17
-- prerequisite none
theorem m15_oddmean_x0_z17 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 17)) = 0 := by
  refine meanZero o (fun t => (1/(-68:ℝ))*(o.x t ^ 0 * o.z t ^ 17)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 17)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 17)) ((-68:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 17)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 17) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-68:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z17
-- end-independent-proof

-- independent-proof oddmean-x1-z16
-- prerequisite none
theorem m15_oddmean_x1_z16 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 16)) = 0 := by
  refine meanZero o (fun t => (1/(-62:ℝ))*(o.x t ^ 1 * o.z t ^ 16)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 16)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 16)) ((-62:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 16)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 16) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-62:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z16
-- end-independent-proof

-- independent-proof mixed-x1-z16
-- prerequisite none
theorem m15_mixed_x1_z16 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-63:ℝ)*o.x t ^ 1*o.z t ^ 16 - (-64:ℝ)*(o.x t ^ 0 * o.z t ^ 16) - (66:ℝ)*o.x t ^ 0*o.z t ^ 17) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 16))) (fun t => (-63:ℝ)*o.x t ^ 1*o.z t ^ 16 - (-64:ℝ)*(o.x t ^ 0 * o.z t ^ 16) - (66:ℝ)*o.x t ^ 0*o.z t ^ 17) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 16)) ((-64:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 16)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 16) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 16)) ((((-64:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 16)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z16
-- end-independent-proof

-- independent-proof oddmean-x2-z15
-- prerequisite none
theorem m15_oddmean_x2_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 15)) = 0 := by
  refine meanZero o (fun t => (1/(-56:ℝ))*(o.x t ^ 2 * o.z t ^ 15)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 15)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 15)) ((-56:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-56:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z15
-- end-independent-proof

-- independent-proof mixed-x2-z15
-- prerequisite none
theorem m15_mixed_x2_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-57:ℝ)*o.x t ^ 2*o.z t ^ 15 - (-58:ℝ)*(o.x t ^ 1 * o.z t ^ 15) - (60:ℝ)*o.x t ^ 1*o.z t ^ 16) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 15))) (fun t => (-57:ℝ)*o.x t ^ 2*o.z t ^ 15 - (-58:ℝ)*(o.x t ^ 1 * o.z t ^ 15) - (60:ℝ)*o.x t ^ 1*o.z t ^ 16) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 15)) ((-58:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 15)) ((((-58:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 15)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z15
-- end-independent-proof

-- independent-proof oddmean-x3-z14
-- prerequisite none
theorem m15_oddmean_x3_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 14)) = 0 := by
  refine meanZero o (fun t => (1/(-50:ℝ))*(o.x t ^ 3 * o.z t ^ 14)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 14)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 14)) ((-50:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-50:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z14
-- end-independent-proof

-- independent-proof mixed-x3-z14
-- prerequisite none
theorem m15_mixed_x3_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-51:ℝ)*o.x t ^ 3*o.z t ^ 14 - (-52:ℝ)*(o.x t ^ 2 * o.z t ^ 14) - (54:ℝ)*o.x t ^ 2*o.z t ^ 15) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 14))) (fun t => (-51:ℝ)*o.x t ^ 3*o.z t ^ 14 - (-52:ℝ)*(o.x t ^ 2 * o.z t ^ 14) - (54:ℝ)*o.x t ^ 2*o.z t ^ 15) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 14)) ((-52:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 14)) ((((-52:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 14)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z14
-- end-independent-proof

-- independent-proof oddmean-x4-z13
-- prerequisite none
theorem m15_oddmean_x4_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 13)) = 0 := by
  refine meanZero o (fun t => (1/(-44:ℝ))*(o.x t ^ 4 * o.z t ^ 13)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 13)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 13)) ((-44:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-44:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z13
-- end-independent-proof

-- independent-proof mixed-x4-z13
-- prerequisite none
theorem m15_mixed_x4_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-45:ℝ)*o.x t ^ 4*o.z t ^ 13 - (-46:ℝ)*(o.x t ^ 3 * o.z t ^ 13) - (48:ℝ)*o.x t ^ 3*o.z t ^ 14) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 13))) (fun t => (-45:ℝ)*o.x t ^ 4*o.z t ^ 13 - (-46:ℝ)*(o.x t ^ 3 * o.z t ^ 13) - (48:ℝ)*o.x t ^ 3*o.z t ^ 14) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 13)) ((-46:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 13)) ((((-46:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 13)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z13
-- end-independent-proof

-- independent-proof oddmean-x5-z12
-- prerequisite none
theorem m15_oddmean_x5_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 12)) = 0 := by
  refine meanZero o (fun t => (1/(-38:ℝ))*(o.x t ^ 5 * o.z t ^ 12)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 12)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 12)) ((-38:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-38:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z12
-- end-independent-proof

-- independent-proof mixed-x5-z12
-- prerequisite none
theorem m15_mixed_x5_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-39:ℝ)*o.x t ^ 5*o.z t ^ 12 - (-40:ℝ)*(o.x t ^ 4 * o.z t ^ 12) - (42:ℝ)*o.x t ^ 4*o.z t ^ 13) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 12))) (fun t => (-39:ℝ)*o.x t ^ 5*o.z t ^ 12 - (-40:ℝ)*(o.x t ^ 4 * o.z t ^ 12) - (42:ℝ)*o.x t ^ 4*o.z t ^ 13) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 12)) ((-40:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 12)) ((((-40:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 12)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z12
-- end-independent-proof

-- independent-proof oddmean-x6-z11
-- prerequisite none
theorem m15_oddmean_x6_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-32:ℝ))*(o.x t ^ 6 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 11)) ((-32:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-32:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z11
-- end-independent-proof

-- independent-proof mixed-x6-z11
-- prerequisite none
theorem m15_mixed_x6_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-33:ℝ)*o.x t ^ 6*o.z t ^ 11 - (-34:ℝ)*(o.x t ^ 5 * o.z t ^ 11) - (36:ℝ)*o.x t ^ 5*o.z t ^ 12) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 11))) (fun t => (-33:ℝ)*o.x t ^ 6*o.z t ^ 11 - (-34:ℝ)*(o.x t ^ 5 * o.z t ^ 11) - (36:ℝ)*o.x t ^ 5*o.z t ^ 12) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 11)) ((-34:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 11)) ((((-34:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 11)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z11
-- end-independent-proof

-- independent-proof oddmean-x7-z10
-- prerequisite none
theorem m15_oddmean_x7_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-26:ℝ))*(o.x t ^ 7 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 10)) ((-26:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-26:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z10
-- end-independent-proof

-- independent-proof mixed-x7-z10
-- prerequisite none
theorem m15_mixed_x7_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-27:ℝ)*o.x t ^ 7*o.z t ^ 10 - (-28:ℝ)*(o.x t ^ 6 * o.z t ^ 10) - (30:ℝ)*o.x t ^ 6*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 10))) (fun t => (-27:ℝ)*o.x t ^ 7*o.z t ^ 10 - (-28:ℝ)*(o.x t ^ 6 * o.z t ^ 10) - (30:ℝ)*o.x t ^ 6*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 10)) ((-28:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 10)) ((((-28:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z10
-- end-independent-proof

-- independent-proof oddmean-x8-z9
-- prerequisite none
theorem m15_oddmean_x8_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 8 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-20:ℝ))*(o.x t ^ 8 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 8 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 9)) ((-20:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-20:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x8_z9
-- end-independent-proof

-- independent-proof mixed-x8-z9
-- prerequisite none
theorem m15_mixed_x8_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-21:ℝ)*o.x t ^ 8*o.z t ^ 9 - (-22:ℝ)*(o.x t ^ 7 * o.z t ^ 9) - (24:ℝ)*o.x t ^ 7*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 9))) (fun t => (-21:ℝ)*o.x t ^ 8*o.z t ^ 9 - (-22:ℝ)*(o.x t ^ 7 * o.z t ^ 9) - (24:ℝ)*o.x t ^ 7*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 9)) ((-22:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 9)) ((((-22:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z9
-- end-independent-proof

-- independent-proof oddmean-x9-z8
-- prerequisite none
theorem m15_oddmean_x9_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-14:ℝ))*(o.x t ^ 9 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 8)) ((-14:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-14:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z8
-- end-independent-proof

-- independent-proof mixed-x9-z8
-- prerequisite none
theorem m15_mixed_x9_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-15:ℝ)*o.x t ^ 9*o.z t ^ 8 - (-16:ℝ)*(o.x t ^ 8 * o.z t ^ 8) - (18:ℝ)*o.x t ^ 8*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 8))) (fun t => (-15:ℝ)*o.x t ^ 9*o.z t ^ 8 - (-16:ℝ)*(o.x t ^ 8 * o.z t ^ 8) - (18:ℝ)*o.x t ^ 8*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 8)) ((-16:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 8)) ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z8
-- end-independent-proof

-- independent-proof oddmean-x10-z7
-- prerequisite none
theorem m15_oddmean_x10_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 10 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-8:ℝ))*(o.x t ^ 10 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 10 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 7)) ((-8:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-8:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x10_z7
-- end-independent-proof

-- independent-proof mixed-x10-z7
-- prerequisite none
theorem m15_mixed_x10_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-9:ℝ)*o.x t ^ 10*o.z t ^ 7 - (-10:ℝ)*(o.x t ^ 9 * o.z t ^ 7) - (12:ℝ)*o.x t ^ 9*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 9 * o.z t ^ 7))) (fun t => (-9:ℝ)*o.x t ^ 10*o.z t ^ 7 - (-10:ℝ)*(o.x t ^ 9 * o.z t ^ 7) - (12:ℝ)*o.x t ^ 9*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 7)) ((-10:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 9 * o.z t ^ 7)) ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 9 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x10_z7
-- end-independent-proof

-- independent-proof oddmean-x11-z6
-- prerequisite none
theorem m15_oddmean_x11_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 11 * o.z t ^ 6)) = 0 := by
  refine meanZero o (fun t => (1/(-2:ℝ))*(o.x t ^ 11 * o.z t ^ 6)) (fun t => o.H t * (o.x t ^ 11 * o.z t ^ 6)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 6)) ((-2:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-2:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x11_z6
-- end-independent-proof

-- independent-proof mixed-x11-z6
-- prerequisite none
theorem m15_mixed_x11_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-3:ℝ)*o.x t ^ 11*o.z t ^ 6 - (-4:ℝ)*(o.x t ^ 10 * o.z t ^ 6) - (6:ℝ)*o.x t ^ 10*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 10 * o.z t ^ 6))) (fun t => (-3:ℝ)*o.x t ^ 11*o.z t ^ 6 - (-4:ℝ)*(o.x t ^ 10 * o.z t ^ 6) - (6:ℝ)*o.x t ^ 10*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 6)) ((-4:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 10 * o.z t ^ 6)) ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 10 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x11_z6
-- end-independent-proof

-- independent-proof oddmean-x12-z5
-- prerequisite none
theorem m15_oddmean_x12_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 12 * o.z t ^ 5)) = 0 := by
  refine meanZero o (fun t => (1/(4:ℝ))*(o.x t ^ 12 * o.z t ^ 5)) (fun t => o.H t * (o.x t ^ 12 * o.z t ^ 5)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 5)) ((4:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(4:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x12_z5
-- end-independent-proof

-- independent-proof mixed-x12-z5
-- prerequisite none
theorem m15_mixed_x12_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (3:ℝ)*o.x t ^ 12*o.z t ^ 5 - (2:ℝ)*(o.x t ^ 11 * o.z t ^ 5) - (0:ℝ)*o.x t ^ 11*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 11 * o.z t ^ 5))) (fun t => (3:ℝ)*o.x t ^ 12*o.z t ^ 5 - (2:ℝ)*(o.x t ^ 11 * o.z t ^ 5) - (0:ℝ)*o.x t ^ 11*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 5)) ((2:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 11 * o.z t ^ 5)) ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 11 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x12_z5
-- end-independent-proof

-- independent-proof oddmean-x13-z4
-- prerequisite none
theorem m15_oddmean_x13_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 13 * o.z t ^ 4)) = 0 := by
  refine meanZero o (fun t => (1/(10:ℝ))*(o.x t ^ 13 * o.z t ^ 4)) (fun t => o.H t * (o.x t ^ 13 * o.z t ^ 4)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 4)) ((10:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(10:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x13_z4
-- end-independent-proof

-- independent-proof mixed-x13-z4
-- prerequisite none
theorem m15_mixed_x13_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (9:ℝ)*o.x t ^ 13*o.z t ^ 4 - (8:ℝ)*(o.x t ^ 12 * o.z t ^ 4) - (-6:ℝ)*o.x t ^ 12*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 12 * o.z t ^ 4))) (fun t => (9:ℝ)*o.x t ^ 13*o.z t ^ 4 - (8:ℝ)*(o.x t ^ 12 * o.z t ^ 4) - (-6:ℝ)*o.x t ^ 12*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 4)) ((8:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 12 * o.z t ^ 4)) ((((8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 12 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x13_z4
-- end-independent-proof

-- independent-proof oddmean-x14-z3
-- prerequisite none
theorem m15_oddmean_x14_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 14 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(16:ℝ))*(o.x t ^ 14 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 14 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 14 * o.z t ^ 3)) ((16:ℝ)*o.H t*(o.x t ^ 14 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 14).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(16:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x14_z3
-- end-independent-proof

-- independent-proof mixed-x14-z3
-- prerequisite none
theorem m15_mixed_x14_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (15:ℝ)*o.x t ^ 14*o.z t ^ 3 - (14:ℝ)*(o.x t ^ 13 * o.z t ^ 3) - (-12:ℝ)*o.x t ^ 13*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 13 * o.z t ^ 3))) (fun t => (15:ℝ)*o.x t ^ 14*o.z t ^ 3 - (14:ℝ)*(o.x t ^ 13 * o.z t ^ 3) - (-12:ℝ)*o.x t ^ 13*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 3)) ((14:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 13 * o.z t ^ 3)) ((((14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 13 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x14_z3
-- end-independent-proof

-- independent-proof oddmean-x15-z2
-- prerequisite none
theorem m15_oddmean_x15_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 15 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(22:ℝ))*(o.x t ^ 15 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 15 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 15 * o.z t ^ 2)) ((22:ℝ)*o.H t*(o.x t ^ 15 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 15).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(22:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x15_z2
-- end-independent-proof

-- independent-proof mixed-x15-z2
-- prerequisite none
theorem m15_mixed_x15_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (21:ℝ)*o.x t ^ 15*o.z t ^ 2 - (20:ℝ)*(o.x t ^ 14 * o.z t ^ 2) - (-18:ℝ)*o.x t ^ 14*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 14 * o.z t ^ 2))) (fun t => (21:ℝ)*o.x t ^ 15*o.z t ^ 2 - (20:ℝ)*(o.x t ^ 14 * o.z t ^ 2) - (-18:ℝ)*o.x t ^ 14*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 14 * o.z t ^ 2)) ((20:ℝ)*o.H t*(o.x t ^ 14 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 14).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 14 * o.z t ^ 2)) ((((20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 14 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x15_z2
-- end-independent-proof

-- independent-proof oddmean-x0-z18
-- prerequisite none
theorem m15_oddmean_x0_z18 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 18)) = 0 := by
  refine meanZero o (fun t => (1/(-72:ℝ))*(o.x t ^ 0 * o.z t ^ 18)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 18)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 18)) ((-72:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 18)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 18) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-72:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z18
-- end-independent-proof

-- independent-proof oddmean-x1-z17
-- prerequisite none
theorem m15_oddmean_x1_z17 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 17)) = 0 := by
  refine meanZero o (fun t => (1/(-66:ℝ))*(o.x t ^ 1 * o.z t ^ 17)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 17)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 17)) ((-66:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 17)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 17) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-66:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z17
-- end-independent-proof

-- independent-proof mixed-x1-z17
-- prerequisite none
theorem m15_mixed_x1_z17 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-67:ℝ)*o.x t ^ 1*o.z t ^ 17 - (-68:ℝ)*(o.x t ^ 0 * o.z t ^ 17) - (70:ℝ)*o.x t ^ 0*o.z t ^ 18) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 17))) (fun t => (-67:ℝ)*o.x t ^ 1*o.z t ^ 17 - (-68:ℝ)*(o.x t ^ 0 * o.z t ^ 17) - (70:ℝ)*o.x t ^ 0*o.z t ^ 18) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 17)) ((-68:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 17)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 17) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 17)) ((((-68:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 17)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z17
-- end-independent-proof

-- independent-proof oddmean-x2-z16
-- prerequisite none
theorem m15_oddmean_x2_z16 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 16)) = 0 := by
  refine meanZero o (fun t => (1/(-60:ℝ))*(o.x t ^ 2 * o.z t ^ 16)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 16)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 16)) ((-60:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 16)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 16) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-60:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z16
-- end-independent-proof

-- independent-proof mixed-x2-z16
-- prerequisite none
theorem m15_mixed_x2_z16 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-61:ℝ)*o.x t ^ 2*o.z t ^ 16 - (-62:ℝ)*(o.x t ^ 1 * o.z t ^ 16) - (64:ℝ)*o.x t ^ 1*o.z t ^ 17) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 16))) (fun t => (-61:ℝ)*o.x t ^ 2*o.z t ^ 16 - (-62:ℝ)*(o.x t ^ 1 * o.z t ^ 16) - (64:ℝ)*o.x t ^ 1*o.z t ^ 17) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 16)) ((-62:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 16)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 16) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 16)) ((((-62:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 16)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z16
-- end-independent-proof

-- independent-proof oddmean-x3-z15
-- prerequisite none
theorem m15_oddmean_x3_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 15)) = 0 := by
  refine meanZero o (fun t => (1/(-54:ℝ))*(o.x t ^ 3 * o.z t ^ 15)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 15)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 15)) ((-54:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-54:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z15
-- end-independent-proof

-- independent-proof mixed-x3-z15
-- prerequisite none
theorem m15_mixed_x3_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-55:ℝ)*o.x t ^ 3*o.z t ^ 15 - (-56:ℝ)*(o.x t ^ 2 * o.z t ^ 15) - (58:ℝ)*o.x t ^ 2*o.z t ^ 16) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 15))) (fun t => (-55:ℝ)*o.x t ^ 3*o.z t ^ 15 - (-56:ℝ)*(o.x t ^ 2 * o.z t ^ 15) - (58:ℝ)*o.x t ^ 2*o.z t ^ 16) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 15)) ((-56:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 15)) ((((-56:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 15)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z15
-- end-independent-proof

-- independent-proof oddmean-x4-z14
-- prerequisite none
theorem m15_oddmean_x4_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 14)) = 0 := by
  refine meanZero o (fun t => (1/(-48:ℝ))*(o.x t ^ 4 * o.z t ^ 14)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 14)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 14)) ((-48:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-48:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z14
-- end-independent-proof

-- independent-proof mixed-x4-z14
-- prerequisite none
theorem m15_mixed_x4_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-49:ℝ)*o.x t ^ 4*o.z t ^ 14 - (-50:ℝ)*(o.x t ^ 3 * o.z t ^ 14) - (52:ℝ)*o.x t ^ 3*o.z t ^ 15) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 14))) (fun t => (-49:ℝ)*o.x t ^ 4*o.z t ^ 14 - (-50:ℝ)*(o.x t ^ 3 * o.z t ^ 14) - (52:ℝ)*o.x t ^ 3*o.z t ^ 15) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 14)) ((-50:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 14)) ((((-50:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 14)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z14
-- end-independent-proof

-- independent-proof oddmean-x5-z13
-- prerequisite none
theorem m15_oddmean_x5_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 13)) = 0 := by
  refine meanZero o (fun t => (1/(-42:ℝ))*(o.x t ^ 5 * o.z t ^ 13)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 13)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 13)) ((-42:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-42:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z13
-- end-independent-proof

-- independent-proof mixed-x5-z13
-- prerequisite none
theorem m15_mixed_x5_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-43:ℝ)*o.x t ^ 5*o.z t ^ 13 - (-44:ℝ)*(o.x t ^ 4 * o.z t ^ 13) - (46:ℝ)*o.x t ^ 4*o.z t ^ 14) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 13))) (fun t => (-43:ℝ)*o.x t ^ 5*o.z t ^ 13 - (-44:ℝ)*(o.x t ^ 4 * o.z t ^ 13) - (46:ℝ)*o.x t ^ 4*o.z t ^ 14) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 13)) ((-44:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 13)) ((((-44:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 13)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z13
-- end-independent-proof

-- independent-proof oddmean-x6-z12
-- prerequisite none
theorem m15_oddmean_x6_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 12)) = 0 := by
  refine meanZero o (fun t => (1/(-36:ℝ))*(o.x t ^ 6 * o.z t ^ 12)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 12)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 12)) ((-36:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-36:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z12
-- end-independent-proof

-- independent-proof mixed-x6-z12
-- prerequisite none
theorem m15_mixed_x6_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-37:ℝ)*o.x t ^ 6*o.z t ^ 12 - (-38:ℝ)*(o.x t ^ 5 * o.z t ^ 12) - (40:ℝ)*o.x t ^ 5*o.z t ^ 13) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 12))) (fun t => (-37:ℝ)*o.x t ^ 6*o.z t ^ 12 - (-38:ℝ)*(o.x t ^ 5 * o.z t ^ 12) - (40:ℝ)*o.x t ^ 5*o.z t ^ 13) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 12)) ((-38:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 12)) ((((-38:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 12)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z12
-- end-independent-proof

-- independent-proof oddmean-x7-z11
-- prerequisite none
theorem m15_oddmean_x7_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-30:ℝ))*(o.x t ^ 7 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 11)) ((-30:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-30:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z11
-- end-independent-proof

-- independent-proof mixed-x7-z11
-- prerequisite none
theorem m15_mixed_x7_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-31:ℝ)*o.x t ^ 7*o.z t ^ 11 - (-32:ℝ)*(o.x t ^ 6 * o.z t ^ 11) - (34:ℝ)*o.x t ^ 6*o.z t ^ 12) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 11))) (fun t => (-31:ℝ)*o.x t ^ 7*o.z t ^ 11 - (-32:ℝ)*(o.x t ^ 6 * o.z t ^ 11) - (34:ℝ)*o.x t ^ 6*o.z t ^ 12) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 11)) ((-32:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 11)) ((((-32:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 11)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z11
-- end-independent-proof

-- independent-proof oddmean-x8-z10
-- prerequisite none
theorem m15_oddmean_x8_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 8 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-24:ℝ))*(o.x t ^ 8 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 8 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 10)) ((-24:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-24:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x8_z10
-- end-independent-proof

-- independent-proof mixed-x8-z10
-- prerequisite none
theorem m15_mixed_x8_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-25:ℝ)*o.x t ^ 8*o.z t ^ 10 - (-26:ℝ)*(o.x t ^ 7 * o.z t ^ 10) - (28:ℝ)*o.x t ^ 7*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 10))) (fun t => (-25:ℝ)*o.x t ^ 8*o.z t ^ 10 - (-26:ℝ)*(o.x t ^ 7 * o.z t ^ 10) - (28:ℝ)*o.x t ^ 7*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 10)) ((-26:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 10)) ((((-26:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z10
-- end-independent-proof

-- independent-proof oddmean-x9-z9
-- prerequisite none
theorem m15_oddmean_x9_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-18:ℝ))*(o.x t ^ 9 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 9)) ((-18:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-18:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z9
-- end-independent-proof

-- independent-proof mixed-x9-z9
-- prerequisite none
theorem m15_mixed_x9_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-19:ℝ)*o.x t ^ 9*o.z t ^ 9 - (-20:ℝ)*(o.x t ^ 8 * o.z t ^ 9) - (22:ℝ)*o.x t ^ 8*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 9))) (fun t => (-19:ℝ)*o.x t ^ 9*o.z t ^ 9 - (-20:ℝ)*(o.x t ^ 8 * o.z t ^ 9) - (22:ℝ)*o.x t ^ 8*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 9)) ((-20:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 9)) ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z9
-- end-independent-proof

-- independent-proof oddmean-x10-z8
-- prerequisite none
theorem m15_oddmean_x10_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 10 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-12:ℝ))*(o.x t ^ 10 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 10 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 8)) ((-12:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-12:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x10_z8
-- end-independent-proof

-- independent-proof mixed-x10-z8
-- prerequisite none
theorem m15_mixed_x10_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-13:ℝ)*o.x t ^ 10*o.z t ^ 8 - (-14:ℝ)*(o.x t ^ 9 * o.z t ^ 8) - (16:ℝ)*o.x t ^ 9*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 9 * o.z t ^ 8))) (fun t => (-13:ℝ)*o.x t ^ 10*o.z t ^ 8 - (-14:ℝ)*(o.x t ^ 9 * o.z t ^ 8) - (16:ℝ)*o.x t ^ 9*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 8)) ((-14:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 9 * o.z t ^ 8)) ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 9 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x10_z8
-- end-independent-proof

-- independent-proof oddmean-x11-z7
-- prerequisite none
theorem m15_oddmean_x11_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 11 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-6:ℝ))*(o.x t ^ 11 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 11 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 7)) ((-6:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-6:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x11_z7
-- end-independent-proof

-- independent-proof mixed-x11-z7
-- prerequisite none
theorem m15_mixed_x11_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-7:ℝ)*o.x t ^ 11*o.z t ^ 7 - (-8:ℝ)*(o.x t ^ 10 * o.z t ^ 7) - (10:ℝ)*o.x t ^ 10*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 10 * o.z t ^ 7))) (fun t => (-7:ℝ)*o.x t ^ 11*o.z t ^ 7 - (-8:ℝ)*(o.x t ^ 10 * o.z t ^ 7) - (10:ℝ)*o.x t ^ 10*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 7)) ((-8:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 10 * o.z t ^ 7)) ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 10 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x11_z7
-- end-independent-proof

-- independent-proof mixed-x12-z6
-- prerequisite none
theorem m15_mixed_x12_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-1:ℝ)*o.x t ^ 12*o.z t ^ 6 - (-2:ℝ)*(o.x t ^ 11 * o.z t ^ 6) - (4:ℝ)*o.x t ^ 11*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 11 * o.z t ^ 6))) (fun t => (-1:ℝ)*o.x t ^ 12*o.z t ^ 6 - (-2:ℝ)*(o.x t ^ 11 * o.z t ^ 6) - (4:ℝ)*o.x t ^ 11*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 6)) ((-2:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 11 * o.z t ^ 6)) ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 11 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x12_z6
-- end-independent-proof

-- independent-proof oddmean-x13-z5
-- prerequisite none
theorem m15_oddmean_x13_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 13 * o.z t ^ 5)) = 0 := by
  refine meanZero o (fun t => (1/(6:ℝ))*(o.x t ^ 13 * o.z t ^ 5)) (fun t => o.H t * (o.x t ^ 13 * o.z t ^ 5)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 5)) ((6:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(6:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x13_z5
-- end-independent-proof

-- independent-proof mixed-x13-z5
-- prerequisite none
theorem m15_mixed_x13_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (5:ℝ)*o.x t ^ 13*o.z t ^ 5 - (4:ℝ)*(o.x t ^ 12 * o.z t ^ 5) - (-2:ℝ)*o.x t ^ 12*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 12 * o.z t ^ 5))) (fun t => (5:ℝ)*o.x t ^ 13*o.z t ^ 5 - (4:ℝ)*(o.x t ^ 12 * o.z t ^ 5) - (-2:ℝ)*o.x t ^ 12*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 5)) ((4:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 12 * o.z t ^ 5)) ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 12 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x13_z5
-- end-independent-proof

-- independent-proof oddmean-x14-z4
-- prerequisite none
theorem m15_oddmean_x14_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 14 * o.z t ^ 4)) = 0 := by
  refine meanZero o (fun t => (1/(12:ℝ))*(o.x t ^ 14 * o.z t ^ 4)) (fun t => o.H t * (o.x t ^ 14 * o.z t ^ 4)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 14 * o.z t ^ 4)) ((12:ℝ)*o.H t*(o.x t ^ 14 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 14).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(12:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x14_z4
-- end-independent-proof

-- independent-proof mixed-x14-z4
-- prerequisite none
theorem m15_mixed_x14_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (11:ℝ)*o.x t ^ 14*o.z t ^ 4 - (10:ℝ)*(o.x t ^ 13 * o.z t ^ 4) - (-8:ℝ)*o.x t ^ 13*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 13 * o.z t ^ 4))) (fun t => (11:ℝ)*o.x t ^ 14*o.z t ^ 4 - (10:ℝ)*(o.x t ^ 13 * o.z t ^ 4) - (-8:ℝ)*o.x t ^ 13*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 4)) ((10:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 13 * o.z t ^ 4)) ((((10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 13 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x14_z4
-- end-independent-proof

-- independent-proof oddmean-x15-z3
-- prerequisite none
theorem m15_oddmean_x15_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 15 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(18:ℝ))*(o.x t ^ 15 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 15 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 15 * o.z t ^ 3)) ((18:ℝ)*o.H t*(o.x t ^ 15 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 15).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(18:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x15_z3
-- end-independent-proof

-- independent-proof mixed-x15-z3
-- prerequisite none
theorem m15_mixed_x15_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (17:ℝ)*o.x t ^ 15*o.z t ^ 3 - (16:ℝ)*(o.x t ^ 14 * o.z t ^ 3) - (-14:ℝ)*o.x t ^ 14*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 14 * o.z t ^ 3))) (fun t => (17:ℝ)*o.x t ^ 15*o.z t ^ 3 - (16:ℝ)*(o.x t ^ 14 * o.z t ^ 3) - (-14:ℝ)*o.x t ^ 14*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 14 * o.z t ^ 3)) ((16:ℝ)*o.H t*(o.x t ^ 14 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 14).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 14 * o.z t ^ 3)) ((((16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 14 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x15_z3
-- end-independent-proof

-- independent-proof oddmean-x16-z2
-- prerequisite none
theorem m15_oddmean_x16_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 16 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(24:ℝ))*(o.x t ^ 16 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 16 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 16 * o.z t ^ 2)) ((24:ℝ)*o.H t*(o.x t ^ 16 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 16).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(24:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x16_z2
-- end-independent-proof

-- independent-proof mixed-x16-z2
-- prerequisite none
theorem m15_mixed_x16_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (23:ℝ)*o.x t ^ 16*o.z t ^ 2 - (22:ℝ)*(o.x t ^ 15 * o.z t ^ 2) - (-20:ℝ)*o.x t ^ 15*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 15 * o.z t ^ 2))) (fun t => (23:ℝ)*o.x t ^ 16*o.z t ^ 2 - (22:ℝ)*(o.x t ^ 15 * o.z t ^ 2) - (-20:ℝ)*o.x t ^ 15*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 15 * o.z t ^ 2)) ((22:ℝ)*o.H t*(o.x t ^ 15 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 15).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 15 * o.z t ^ 2)) ((((22:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 15 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x16_z2
-- end-independent-proof

-- independent-proof oddmean-x0-z19
-- prerequisite none
theorem m15_oddmean_x0_z19 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 0 * o.z t ^ 19)) = 0 := by
  refine meanZero o (fun t => (1/(-76:ℝ))*(o.x t ^ 0 * o.z t ^ 19)) (fun t => o.H t * (o.x t ^ 0 * o.z t ^ 19)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 19)) ((-76:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 19)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 19) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-76:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x0_z19
-- end-independent-proof

-- independent-proof oddmean-x1-z18
-- prerequisite none
theorem m15_oddmean_x1_z18 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 1 * o.z t ^ 18)) = 0 := by
  refine meanZero o (fun t => (1/(-70:ℝ))*(o.x t ^ 1 * o.z t ^ 18)) (fun t => o.H t * (o.x t ^ 1 * o.z t ^ 18)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 18)) ((-70:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 18)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 18) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-70:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x1_z18
-- end-independent-proof

-- independent-proof mixed-x1-z18
-- prerequisite none
theorem m15_mixed_x1_z18 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-71:ℝ)*o.x t ^ 1*o.z t ^ 18 - (-72:ℝ)*(o.x t ^ 0 * o.z t ^ 18) - (74:ℝ)*o.x t ^ 0*o.z t ^ 19) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 0 * o.z t ^ 18))) (fun t => (-71:ℝ)*o.x t ^ 1*o.z t ^ 18 - (-72:ℝ)*(o.x t ^ 0 * o.z t ^ 18) - (74:ℝ)*o.x t ^ 0*o.z t ^ 19) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 0 * o.z t ^ 18)) ((-72:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 18)) t := by
      convert ((o.dx t).pow 0).mul ((o.dz t).pow 18) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 18)) ((((-72:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 18)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x1_z18
-- end-independent-proof

-- independent-proof oddmean-x2-z17
-- prerequisite none
theorem m15_oddmean_x2_z17 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 2 * o.z t ^ 17)) = 0 := by
  refine meanZero o (fun t => (1/(-64:ℝ))*(o.x t ^ 2 * o.z t ^ 17)) (fun t => o.H t * (o.x t ^ 2 * o.z t ^ 17)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 17)) ((-64:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 17)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 17) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-64:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x2_z17
-- end-independent-proof

-- independent-proof mixed-x2-z17
-- prerequisite none
theorem m15_mixed_x2_z17 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-65:ℝ)*o.x t ^ 2*o.z t ^ 17 - (-66:ℝ)*(o.x t ^ 1 * o.z t ^ 17) - (68:ℝ)*o.x t ^ 1*o.z t ^ 18) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 1 * o.z t ^ 17))) (fun t => (-65:ℝ)*o.x t ^ 2*o.z t ^ 17 - (-66:ℝ)*(o.x t ^ 1 * o.z t ^ 17) - (68:ℝ)*o.x t ^ 1*o.z t ^ 18) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 1 * o.z t ^ 17)) ((-66:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 17)) t := by
      convert ((o.dx t).pow 1).mul ((o.dz t).pow 17) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 17)) ((((-66:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 17)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x2_z17
-- end-independent-proof

-- independent-proof oddmean-x3-z16
-- prerequisite none
theorem m15_oddmean_x3_z16 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 3 * o.z t ^ 16)) = 0 := by
  refine meanZero o (fun t => (1/(-58:ℝ))*(o.x t ^ 3 * o.z t ^ 16)) (fun t => o.H t * (o.x t ^ 3 * o.z t ^ 16)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 16)) ((-58:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 16)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 16) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-58:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x3_z16
-- end-independent-proof

-- independent-proof mixed-x3-z16
-- prerequisite none
theorem m15_mixed_x3_z16 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-59:ℝ)*o.x t ^ 3*o.z t ^ 16 - (-60:ℝ)*(o.x t ^ 2 * o.z t ^ 16) - (62:ℝ)*o.x t ^ 2*o.z t ^ 17) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 2 * o.z t ^ 16))) (fun t => (-59:ℝ)*o.x t ^ 3*o.z t ^ 16 - (-60:ℝ)*(o.x t ^ 2 * o.z t ^ 16) - (62:ℝ)*o.x t ^ 2*o.z t ^ 17) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 2 * o.z t ^ 16)) ((-60:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 16)) t := by
      convert ((o.dx t).pow 2).mul ((o.dz t).pow 16) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 16)) ((((-60:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 16)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x3_z16
-- end-independent-proof

-- independent-proof oddmean-x4-z15
-- prerequisite none
theorem m15_oddmean_x4_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 4 * o.z t ^ 15)) = 0 := by
  refine meanZero o (fun t => (1/(-52:ℝ))*(o.x t ^ 4 * o.z t ^ 15)) (fun t => o.H t * (o.x t ^ 4 * o.z t ^ 15)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 15)) ((-52:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-52:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x4_z15
-- end-independent-proof

-- independent-proof mixed-x4-z15
-- prerequisite none
theorem m15_mixed_x4_z15 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-53:ℝ)*o.x t ^ 4*o.z t ^ 15 - (-54:ℝ)*(o.x t ^ 3 * o.z t ^ 15) - (56:ℝ)*o.x t ^ 3*o.z t ^ 16) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 3 * o.z t ^ 15))) (fun t => (-53:ℝ)*o.x t ^ 4*o.z t ^ 15 - (-54:ℝ)*(o.x t ^ 3 * o.z t ^ 15) - (56:ℝ)*o.x t ^ 3*o.z t ^ 16) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 3 * o.z t ^ 15)) ((-54:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 15)) t := by
      convert ((o.dx t).pow 3).mul ((o.dz t).pow 15) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 15)) ((((-54:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 15)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x4_z15
-- end-independent-proof

-- independent-proof oddmean-x5-z14
-- prerequisite none
theorem m15_oddmean_x5_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 5 * o.z t ^ 14)) = 0 := by
  refine meanZero o (fun t => (1/(-46:ℝ))*(o.x t ^ 5 * o.z t ^ 14)) (fun t => o.H t * (o.x t ^ 5 * o.z t ^ 14)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 14)) ((-46:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-46:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x5_z14
-- end-independent-proof

-- independent-proof mixed-x5-z14
-- prerequisite none
theorem m15_mixed_x5_z14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-47:ℝ)*o.x t ^ 5*o.z t ^ 14 - (-48:ℝ)*(o.x t ^ 4 * o.z t ^ 14) - (50:ℝ)*o.x t ^ 4*o.z t ^ 15) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 4 * o.z t ^ 14))) (fun t => (-47:ℝ)*o.x t ^ 5*o.z t ^ 14 - (-48:ℝ)*(o.x t ^ 4 * o.z t ^ 14) - (50:ℝ)*o.x t ^ 4*o.z t ^ 15) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 4 * o.z t ^ 14)) ((-48:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 14)) t := by
      convert ((o.dx t).pow 4).mul ((o.dz t).pow 14) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 14)) ((((-48:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 14)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x5_z14
-- end-independent-proof

-- independent-proof oddmean-x6-z13
-- prerequisite none
theorem m15_oddmean_x6_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 6 * o.z t ^ 13)) = 0 := by
  refine meanZero o (fun t => (1/(-40:ℝ))*(o.x t ^ 6 * o.z t ^ 13)) (fun t => o.H t * (o.x t ^ 6 * o.z t ^ 13)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 13)) ((-40:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-40:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x6_z13
-- end-independent-proof

-- independent-proof mixed-x6-z13
-- prerequisite none
theorem m15_mixed_x6_z13 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-41:ℝ)*o.x t ^ 6*o.z t ^ 13 - (-42:ℝ)*(o.x t ^ 5 * o.z t ^ 13) - (44:ℝ)*o.x t ^ 5*o.z t ^ 14) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 5 * o.z t ^ 13))) (fun t => (-41:ℝ)*o.x t ^ 6*o.z t ^ 13 - (-42:ℝ)*(o.x t ^ 5 * o.z t ^ 13) - (44:ℝ)*o.x t ^ 5*o.z t ^ 14) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 5 * o.z t ^ 13)) ((-42:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 13)) t := by
      convert ((o.dx t).pow 5).mul ((o.dz t).pow 13) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 13)) ((((-42:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 13)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x6_z13
-- end-independent-proof

-- independent-proof oddmean-x7-z12
-- prerequisite none
theorem m15_oddmean_x7_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 7 * o.z t ^ 12)) = 0 := by
  refine meanZero o (fun t => (1/(-34:ℝ))*(o.x t ^ 7 * o.z t ^ 12)) (fun t => o.H t * (o.x t ^ 7 * o.z t ^ 12)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 12)) ((-34:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-34:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x7_z12
-- end-independent-proof

-- independent-proof mixed-x7-z12
-- prerequisite none
theorem m15_mixed_x7_z12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-35:ℝ)*o.x t ^ 7*o.z t ^ 12 - (-36:ℝ)*(o.x t ^ 6 * o.z t ^ 12) - (38:ℝ)*o.x t ^ 6*o.z t ^ 13) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 6 * o.z t ^ 12))) (fun t => (-35:ℝ)*o.x t ^ 7*o.z t ^ 12 - (-36:ℝ)*(o.x t ^ 6 * o.z t ^ 12) - (38:ℝ)*o.x t ^ 6*o.z t ^ 13) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 6 * o.z t ^ 12)) ((-36:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 12)) t := by
      convert ((o.dx t).pow 6).mul ((o.dz t).pow 12) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 12)) ((((-36:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 12)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x7_z12
-- end-independent-proof

-- independent-proof oddmean-x8-z11
-- prerequisite none
theorem m15_oddmean_x8_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 8 * o.z t ^ 11)) = 0 := by
  refine meanZero o (fun t => (1/(-28:ℝ))*(o.x t ^ 8 * o.z t ^ 11)) (fun t => o.H t * (o.x t ^ 8 * o.z t ^ 11)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 11)) ((-28:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-28:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x8_z11
-- end-independent-proof

-- independent-proof mixed-x8-z11
-- prerequisite none
theorem m15_mixed_x8_z11 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-29:ℝ)*o.x t ^ 8*o.z t ^ 11 - (-30:ℝ)*(o.x t ^ 7 * o.z t ^ 11) - (32:ℝ)*o.x t ^ 7*o.z t ^ 12) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 7 * o.z t ^ 11))) (fun t => (-29:ℝ)*o.x t ^ 8*o.z t ^ 11 - (-30:ℝ)*(o.x t ^ 7 * o.z t ^ 11) - (32:ℝ)*o.x t ^ 7*o.z t ^ 12) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 7 * o.z t ^ 11)) ((-30:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 11)) t := by
      convert ((o.dx t).pow 7).mul ((o.dz t).pow 11) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 11)) ((((-30:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 11)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x8_z11
-- end-independent-proof

-- independent-proof oddmean-x9-z10
-- prerequisite none
theorem m15_oddmean_x9_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 9 * o.z t ^ 10)) = 0 := by
  refine meanZero o (fun t => (1/(-22:ℝ))*(o.x t ^ 9 * o.z t ^ 10)) (fun t => o.H t * (o.x t ^ 9 * o.z t ^ 10)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 10)) ((-22:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-22:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x9_z10
-- end-independent-proof

-- independent-proof mixed-x9-z10
-- prerequisite none
theorem m15_mixed_x9_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-23:ℝ)*o.x t ^ 9*o.z t ^ 10 - (-24:ℝ)*(o.x t ^ 8 * o.z t ^ 10) - (26:ℝ)*o.x t ^ 8*o.z t ^ 11) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 8 * o.z t ^ 10))) (fun t => (-23:ℝ)*o.x t ^ 9*o.z t ^ 10 - (-24:ℝ)*(o.x t ^ 8 * o.z t ^ 10) - (26:ℝ)*o.x t ^ 8*o.z t ^ 11) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 8 * o.z t ^ 10)) ((-24:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 10)) t := by
      convert ((o.dx t).pow 8).mul ((o.dz t).pow 10) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 10)) ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 10)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x9_z10
-- end-independent-proof

-- independent-proof oddmean-x10-z9
-- prerequisite none
theorem m15_oddmean_x10_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 10 * o.z t ^ 9)) = 0 := by
  refine meanZero o (fun t => (1/(-16:ℝ))*(o.x t ^ 10 * o.z t ^ 9)) (fun t => o.H t * (o.x t ^ 10 * o.z t ^ 9)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 9)) ((-16:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-16:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x10_z9
-- end-independent-proof

-- independent-proof mixed-x10-z9
-- prerequisite none
theorem m15_mixed_x10_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-17:ℝ)*o.x t ^ 10*o.z t ^ 9 - (-18:ℝ)*(o.x t ^ 9 * o.z t ^ 9) - (20:ℝ)*o.x t ^ 9*o.z t ^ 10) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 9 * o.z t ^ 9))) (fun t => (-17:ℝ)*o.x t ^ 10*o.z t ^ 9 - (-18:ℝ)*(o.x t ^ 9 * o.z t ^ 9) - (20:ℝ)*o.x t ^ 9*o.z t ^ 10) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 9 * o.z t ^ 9)) ((-18:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 9)) t := by
      convert ((o.dx t).pow 9).mul ((o.dz t).pow 9) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 9 * o.z t ^ 9)) ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 9 * o.z t ^ 9)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x10_z9
-- end-independent-proof

-- independent-proof oddmean-x11-z8
-- prerequisite none
theorem m15_oddmean_x11_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 11 * o.z t ^ 8)) = 0 := by
  refine meanZero o (fun t => (1/(-10:ℝ))*(o.x t ^ 11 * o.z t ^ 8)) (fun t => o.H t * (o.x t ^ 11 * o.z t ^ 8)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 8)) ((-10:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-10:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x11_z8
-- end-independent-proof

-- independent-proof mixed-x11-z8
-- prerequisite none
theorem m15_mixed_x11_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-11:ℝ)*o.x t ^ 11*o.z t ^ 8 - (-12:ℝ)*(o.x t ^ 10 * o.z t ^ 8) - (14:ℝ)*o.x t ^ 10*o.z t ^ 9) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 10 * o.z t ^ 8))) (fun t => (-11:ℝ)*o.x t ^ 11*o.z t ^ 8 - (-12:ℝ)*(o.x t ^ 10 * o.z t ^ 8) - (14:ℝ)*o.x t ^ 10*o.z t ^ 9) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 10 * o.z t ^ 8)) ((-12:ℝ)*o.H t*(o.x t ^ 10 * o.z t ^ 8)) t := by
      convert ((o.dx t).pow 10).mul ((o.dz t).pow 8) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 10 * o.z t ^ 8)) ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 10 * o.z t ^ 8)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x11_z8
-- end-independent-proof

-- independent-proof oddmean-x12-z7
-- prerequisite none
theorem m15_oddmean_x12_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 12 * o.z t ^ 7)) = 0 := by
  refine meanZero o (fun t => (1/(-4:ℝ))*(o.x t ^ 12 * o.z t ^ 7)) (fun t => o.H t * (o.x t ^ 12 * o.z t ^ 7)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 7)) ((-4:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(-4:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x12_z7
-- end-independent-proof

-- independent-proof mixed-x12-z7
-- prerequisite none
theorem m15_mixed_x12_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-5:ℝ)*o.x t ^ 12*o.z t ^ 7 - (-6:ℝ)*(o.x t ^ 11 * o.z t ^ 7) - (8:ℝ)*o.x t ^ 11*o.z t ^ 8) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 11 * o.z t ^ 7))) (fun t => (-5:ℝ)*o.x t ^ 12*o.z t ^ 7 - (-6:ℝ)*(o.x t ^ 11 * o.z t ^ 7) - (8:ℝ)*o.x t ^ 11*o.z t ^ 8) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 11 * o.z t ^ 7)) ((-6:ℝ)*o.H t*(o.x t ^ 11 * o.z t ^ 7)) t := by
      convert ((o.dx t).pow 11).mul ((o.dz t).pow 7) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 11 * o.z t ^ 7)) ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 11 * o.z t ^ 7)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x12_z7
-- end-independent-proof

-- independent-proof oddmean-x13-z6
-- prerequisite none
theorem m15_oddmean_x13_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 13 * o.z t ^ 6)) = 0 := by
  refine meanZero o (fun t => (1/(2:ℝ))*(o.x t ^ 13 * o.z t ^ 6)) (fun t => o.H t * (o.x t ^ 13 * o.z t ^ 6)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 6)) ((2:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(2:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x13_z6
-- end-independent-proof

-- independent-proof mixed-x13-z6
-- prerequisite none
theorem m15_mixed_x13_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (1:ℝ)*o.x t ^ 13*o.z t ^ 6 - (0:ℝ)*(o.x t ^ 12 * o.z t ^ 6) - (2:ℝ)*o.x t ^ 12*o.z t ^ 7) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 12 * o.z t ^ 6))) (fun t => (1:ℝ)*o.x t ^ 13*o.z t ^ 6 - (0:ℝ)*(o.x t ^ 12 * o.z t ^ 6) - (2:ℝ)*o.x t ^ 12*o.z t ^ 7) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 12 * o.z t ^ 6)) ((0:ℝ)*o.H t*(o.x t ^ 12 * o.z t ^ 6)) t := by
      convert ((o.dx t).pow 12).mul ((o.dz t).pow 6) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 12 * o.z t ^ 6)) ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 12 * o.z t ^ 6)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x13_z6
-- end-independent-proof

-- independent-proof oddmean-x14-z5
-- prerequisite none
theorem m15_oddmean_x14_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 14 * o.z t ^ 5)) = 0 := by
  refine meanZero o (fun t => (1/(8:ℝ))*(o.x t ^ 14 * o.z t ^ 5)) (fun t => o.H t * (o.x t ^ 14 * o.z t ^ 5)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 14 * o.z t ^ 5)) ((8:ℝ)*o.H t*(o.x t ^ 14 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 14).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(8:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x14_z5
-- end-independent-proof

-- independent-proof mixed-x14-z5
-- prerequisite none
theorem m15_mixed_x14_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (7:ℝ)*o.x t ^ 14*o.z t ^ 5 - (6:ℝ)*(o.x t ^ 13 * o.z t ^ 5) - (-4:ℝ)*o.x t ^ 13*o.z t ^ 6) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 13 * o.z t ^ 5))) (fun t => (7:ℝ)*o.x t ^ 14*o.z t ^ 5 - (6:ℝ)*(o.x t ^ 13 * o.z t ^ 5) - (-4:ℝ)*o.x t ^ 13*o.z t ^ 6) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 13 * o.z t ^ 5)) ((6:ℝ)*o.H t*(o.x t ^ 13 * o.z t ^ 5)) t := by
      convert ((o.dx t).pow 13).mul ((o.dz t).pow 5) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 13 * o.z t ^ 5)) ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 13 * o.z t ^ 5)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x14_z5
-- end-independent-proof

-- independent-proof oddmean-x15-z4
-- prerequisite none
theorem m15_oddmean_x15_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 15 * o.z t ^ 4)) = 0 := by
  refine meanZero o (fun t => (1/(14:ℝ))*(o.x t ^ 15 * o.z t ^ 4)) (fun t => o.H t * (o.x t ^ 15 * o.z t ^ 4)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 15 * o.z t ^ 4)) ((14:ℝ)*o.H t*(o.x t ^ 15 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 15).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(14:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x15_z4
-- end-independent-proof

-- independent-proof mixed-x15-z4
-- prerequisite none
theorem m15_mixed_x15_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (13:ℝ)*o.x t ^ 15*o.z t ^ 4 - (12:ℝ)*(o.x t ^ 14 * o.z t ^ 4) - (-10:ℝ)*o.x t ^ 14*o.z t ^ 5) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 14 * o.z t ^ 4))) (fun t => (13:ℝ)*o.x t ^ 15*o.z t ^ 4 - (12:ℝ)*(o.x t ^ 14 * o.z t ^ 4) - (-10:ℝ)*o.x t ^ 14*o.z t ^ 5) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 14 * o.z t ^ 4)) ((12:ℝ)*o.H t*(o.x t ^ 14 * o.z t ^ 4)) t := by
      convert ((o.dx t).pow 14).mul ((o.dz t).pow 4) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 14 * o.z t ^ 4)) ((((12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 14 * o.z t ^ 4)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x15_z4
-- end-independent-proof

-- independent-proof oddmean-x16-z3
-- prerequisite none
theorem m15_oddmean_x16_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 16 * o.z t ^ 3)) = 0 := by
  refine meanZero o (fun t => (1/(20:ℝ))*(o.x t ^ 16 * o.z t ^ 3)) (fun t => o.H t * (o.x t ^ 16 * o.z t ^ 3)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 16 * o.z t ^ 3)) ((20:ℝ)*o.H t*(o.x t ^ 16 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 16).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(20:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x16_z3
-- end-independent-proof

-- independent-proof mixed-x16-z3
-- prerequisite none
theorem m15_mixed_x16_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (19:ℝ)*o.x t ^ 16*o.z t ^ 3 - (18:ℝ)*(o.x t ^ 15 * o.z t ^ 3) - (-16:ℝ)*o.x t ^ 15*o.z t ^ 4) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 15 * o.z t ^ 3))) (fun t => (19:ℝ)*o.x t ^ 16*o.z t ^ 3 - (18:ℝ)*(o.x t ^ 15 * o.z t ^ 3) - (-16:ℝ)*o.x t ^ 15*o.z t ^ 4) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 15 * o.z t ^ 3)) ((18:ℝ)*o.H t*(o.x t ^ 15 * o.z t ^ 3)) t := by
      convert ((o.dx t).pow 15).mul ((o.dz t).pow 3) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 15 * o.z t ^ 3)) ((((18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 15 * o.z t ^ 3)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x16_z3
-- end-independent-proof

-- independent-proof oddmean-x17-z2
-- prerequisite none
theorem m15_oddmean_x17_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t * (o.x t ^ 17 * o.z t ^ 2)) = 0 := by
  refine meanZero o (fun t => (1/(26:ℝ))*(o.x t ^ 17 * o.z t ^ 2)) (fun t => o.H t * (o.x t ^ 17 * o.z t ^ 2)) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 17 * o.z t ^ 2)) ((26:ℝ)*o.H t*(o.x t ^ 17 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 17).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    convert hm.const_mul (1/(26:ℝ)) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_oddmean_x17_z2
-- end-independent-proof

-- independent-proof mixed-x17-z2
-- prerequisite none
theorem m15_mixed_x17_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (25:ℝ)*o.x t ^ 17*o.z t ^ 2 - (24:ℝ)*(o.x t ^ 16 * o.z t ^ 2) - (-22:ℝ)*o.x t ^ 16*o.z t ^ 3) = 0 := by
  refine meanZero o (fun t => (-1:ℝ)*(o.H t*(o.x t ^ 16 * o.z t ^ 2))) (fun t => (25:ℝ)*o.x t ^ 17*o.z t ^ 2 - (24:ℝ)*(o.x t ^ 16 * o.z t ^ 2) - (-22:ℝ)*o.x t ^ 16*o.z t ^ 3) ?_ ?_ ?_
  · have hx := cx o
    have hz := cz o
    have hh := ch o
    fun_prop
  · intro t
    have hm : HasDerivAt (fun t => (o.x t ^ 16 * o.z t ^ 2)) ((24:ℝ)*o.H t*(o.x t ^ 16 * o.z t ^ 2)) t := by
      convert ((o.dx t).pow 16).mul ((o.dz t).pow 2) using 1 <;> norm_num <;> ring
    have dh : HasDerivAt (fun t => o.H t*(o.x t ^ 16 * o.z t ^ 2)) ((((24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 16 * o.z t ^ 2)) t := by
      rw [← o.energy t]
      convert (o.dH t).mul hm using 1 <;> ring
    convert dh.const_mul (-1:ℝ) using 1 <;> ring
  · simp only [o.px,o.pz,o.ph]

#print axioms Manuscript15.ProductMomentsV4.m15_mixed_x17_z2
-- end-independent-proof

end Manuscript15.ProductMomentsV4
