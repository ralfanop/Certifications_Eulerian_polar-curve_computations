import Manuscript15.PeriodicJetsV4
open MeasureTheory Manuscript15.PeriodicJetsV4
set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
namespace Manuscript15.PeriodicIntegralV4

structure Orbit where
  x : ℝ → ℝ
  z : ℝ → ℝ
  H : ℝ → ℝ
  dx : ∀ t, HasDerivAt x (2*H t*x t) t
  dz : ∀ t, HasDerivAt z (-4*H t*z t) t
  dH : ∀ t, HasDerivAt H (-x t+2*z t) t
  energy : ∀ t, H t ^ 2 = 1-x t-z t
  T : ℝ
  px : x T = x 0
  pz : z T = z 0
  ph : H T = H 0

-- independent-proof integral-flow-x0-z1
-- prerequisite flow-x0-z1
theorem period_integral_flow_x0_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-4:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-4:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 1) ((fun t : ℝ => ((-4:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x0_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z1
-- end-independent-proof

-- independent-proof integral-boundary-x0-z1
-- prerequisite boundary-x0-z1
theorem period_integral_boundary_x0_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 1)) ((fun t : ℝ => ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x0_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z2
-- prerequisite flow-x0-z2
theorem period_integral_flow_x0_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-8:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-8:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 2) ((fun t : ℝ => ((-8:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x0_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z2
-- end-independent-proof

-- independent-proof integral-boundary-x0-z2
-- prerequisite boundary-x0-z2
theorem period_integral_boundary_x0_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 2)) ((fun t : ℝ => ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_boundary_x0_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z2
-- end-independent-proof

-- independent-proof integral-flow-x1-z1
-- prerequisite flow-x1-z1
theorem period_integral_flow_x1_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-2:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-2:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 1) ((fun t : ℝ => ((-2:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x1_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z1
-- end-independent-proof

-- independent-proof integral-boundary-x1-z1
-- prerequisite boundary-x1-z1
theorem period_integral_boundary_x1_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 1)) ((fun t : ℝ => ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x1_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x1_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z3
-- prerequisite flow-x0-z3
theorem period_integral_flow_x0_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-12:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-12:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 3) ((fun t : ℝ => ((-12:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_flow_x0_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z3
-- end-independent-proof

-- independent-proof integral-boundary-x0-z3
-- prerequisite boundary-x0-z3
theorem period_integral_boundary_x0_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 3)) ((fun t : ℝ => ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_boundary_x0_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z3
-- end-independent-proof

-- independent-proof integral-flow-x1-z2
-- prerequisite flow-x1-z2
theorem period_integral_flow_x1_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-6:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-6:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 2) ((fun t : ℝ => ((-6:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x1_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z2
-- end-independent-proof

-- independent-proof integral-boundary-x1-z2
-- prerequisite boundary-x1-z2
theorem period_integral_boundary_x1_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 2)) ((fun t : ℝ => ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_boundary_x1_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x1_z2
-- end-independent-proof

-- independent-proof integral-flow-x2-z1
-- prerequisite flow-x2-z1
theorem period_integral_flow_x2_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((0:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((0:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 2 * o.z u ^ 1) ((fun t : ℝ => ((0:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x2_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x2_z1
-- end-independent-proof

-- independent-proof integral-boundary-x2-z1
-- prerequisite boundary-x2-z1
theorem period_integral_boundary_x2_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 1)) ((fun t : ℝ => ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x2_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x2_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z4
-- prerequisite flow-x0-z4
theorem period_integral_flow_x0_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-16:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-16:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 4) ((fun t : ℝ => ((-16:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_flow_x0_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z4
-- end-independent-proof

-- independent-proof integral-boundary-x0-z4
-- prerequisite boundary-x0-z4
theorem period_integral_boundary_x0_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 4)) ((fun t : ℝ => ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_boundary_x0_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z4
-- end-independent-proof

-- independent-proof integral-flow-x1-z3
-- prerequisite flow-x1-z3
theorem period_integral_flow_x1_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-10:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-10:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 3) ((fun t : ℝ => ((-10:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_flow_x1_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z3
-- end-independent-proof

-- independent-proof integral-boundary-x1-z3
-- prerequisite boundary-x1-z3
theorem period_integral_boundary_x1_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 3)) ((fun t : ℝ => ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_boundary_x1_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x1_z3
-- end-independent-proof

-- independent-proof integral-flow-x2-z2
-- prerequisite flow-x2-z2
theorem period_integral_flow_x2_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-4:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-4:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 2 * o.z u ^ 2) ((fun t : ℝ => ((-4:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x2_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x2_z2
-- end-independent-proof

-- independent-proof integral-boundary-x2-z2
-- prerequisite boundary-x2-z2
theorem period_integral_boundary_x2_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 2)) ((fun t : ℝ => ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_boundary_x2_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x2_z2
-- end-independent-proof

-- independent-proof integral-flow-x3-z1
-- prerequisite flow-x3-z1
theorem period_integral_flow_x3_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((2:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((2:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 3 * o.z u ^ 1) ((fun t : ℝ => ((2:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x3_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x3_z1
-- end-independent-proof

-- independent-proof integral-boundary-x3-z1
-- prerequisite boundary-x3-z1
theorem period_integral_boundary_x3_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 1)) ((fun t : ℝ => ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x3_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x3_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z5
-- prerequisite flow-x0-z5
theorem period_integral_flow_x0_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-20:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-20:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 5) ((fun t : ℝ => ((-20:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_flow_x0_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z5
-- end-independent-proof

-- independent-proof integral-boundary-x0-z5
-- prerequisite boundary-x0-z5
theorem period_integral_boundary_x0_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 5)) ((fun t : ℝ => ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_boundary_x0_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z5
-- end-independent-proof

-- independent-proof integral-flow-x1-z4
-- prerequisite flow-x1-z4
theorem period_integral_flow_x1_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-14:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-14:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 4) ((fun t : ℝ => ((-14:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_flow_x1_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z4
-- end-independent-proof

-- independent-proof integral-boundary-x1-z4
-- prerequisite boundary-x1-z4
theorem period_integral_boundary_x1_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 4)) ((fun t : ℝ => ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_boundary_x1_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x1_z4
-- end-independent-proof

-- independent-proof integral-flow-x2-z3
-- prerequisite flow-x2-z3
theorem period_integral_flow_x2_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-8:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-8:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 2 * o.z u ^ 3) ((fun t : ℝ => ((-8:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_flow_x2_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x2_z3
-- end-independent-proof

-- independent-proof integral-boundary-x2-z3
-- prerequisite boundary-x2-z3
theorem period_integral_boundary_x2_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 3)) ((fun t : ℝ => ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_boundary_x2_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x2_z3
-- end-independent-proof

-- independent-proof integral-flow-x3-z2
-- prerequisite flow-x3-z2
theorem period_integral_flow_x3_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-2:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-2:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 3 * o.z u ^ 2) ((fun t : ℝ => ((-2:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x3_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x3_z2
-- end-independent-proof

-- independent-proof integral-boundary-x3-z2
-- prerequisite boundary-x3-z2
theorem period_integral_boundary_x3_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 2)) ((fun t : ℝ => ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_boundary_x3_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x3_z2
-- end-independent-proof

-- independent-proof integral-flow-x4-z1
-- prerequisite flow-x4-z1
theorem period_integral_flow_x4_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((4:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((4:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 4 * o.z u ^ 1) ((fun t : ℝ => ((4:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x4_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x4_z1
-- end-independent-proof

-- independent-proof integral-boundary-x4-z1
-- prerequisite boundary-x4-z1
theorem period_integral_boundary_x4_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 1)) ((fun t : ℝ => ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x4_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x4_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z6
-- prerequisite flow-x0-z6
theorem period_integral_flow_x0_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-24:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-24:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 6) ((fun t : ℝ => ((-24:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_flow_x0_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z6
-- end-independent-proof

-- independent-proof integral-boundary-x0-z6
-- prerequisite boundary-x0-z6
theorem period_integral_boundary_x0_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 6)) ((fun t : ℝ => ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_boundary_x0_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z6
-- end-independent-proof

-- independent-proof integral-flow-x1-z5
-- prerequisite flow-x1-z5
theorem period_integral_flow_x1_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-18:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-18:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 5) ((fun t : ℝ => ((-18:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_flow_x1_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z5
-- end-independent-proof

-- independent-proof integral-boundary-x1-z5
-- prerequisite boundary-x1-z5
theorem period_integral_boundary_x1_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 5)) ((fun t : ℝ => ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_boundary_x1_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x1_z5
-- end-independent-proof

-- independent-proof integral-flow-x2-z4
-- prerequisite flow-x2-z4
theorem period_integral_flow_x2_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-12:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-12:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 2 * o.z u ^ 4) ((fun t : ℝ => ((-12:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_flow_x2_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x2_z4
-- end-independent-proof

-- independent-proof integral-boundary-x2-z4
-- prerequisite boundary-x2-z4
theorem period_integral_boundary_x2_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 4)) ((fun t : ℝ => ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_boundary_x2_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x2_z4
-- end-independent-proof

-- independent-proof integral-flow-x3-z3
-- prerequisite flow-x3-z3
theorem period_integral_flow_x3_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-6:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-6:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 3 * o.z u ^ 3) ((fun t : ℝ => ((-6:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_flow_x3_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x3_z3
-- end-independent-proof

-- independent-proof integral-boundary-x3-z3
-- prerequisite boundary-x3-z3
theorem period_integral_boundary_x3_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 3)) ((fun t : ℝ => ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_boundary_x3_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x3_z3
-- end-independent-proof

-- independent-proof integral-flow-x4-z2
-- prerequisite flow-x4-z2
theorem period_integral_flow_x4_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((0:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((0:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 4 * o.z u ^ 2) ((fun t : ℝ => ((0:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x4_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x4_z2
-- end-independent-proof

-- independent-proof integral-boundary-x4-z2
-- prerequisite boundary-x4-z2
theorem period_integral_boundary_x4_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 2)) ((fun t : ℝ => ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_boundary_x4_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x4_z2
-- end-independent-proof

-- independent-proof integral-flow-x5-z1
-- prerequisite flow-x5-z1
theorem period_integral_flow_x5_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((6:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((6:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 5 * o.z u ^ 1) ((fun t : ℝ => ((6:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x5_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x5_z1
-- end-independent-proof

-- independent-proof integral-boundary-x5-z1
-- prerequisite boundary-x5-z1
theorem period_integral_boundary_x5_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 1)) ((fun t : ℝ => ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x5_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x5_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z7
-- prerequisite flow-x0-z7
theorem period_integral_flow_x0_z7 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-28:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 7))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-28:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 7))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 7) ((fun t : ℝ => ((-28:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 7))) t) t := by
    intro t _
    exact jet_flow_x0_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z7
-- end-independent-proof

-- independent-proof integral-boundary-x0-z7
-- prerequisite boundary-x0-z7
theorem period_integral_boundary_x0_z7 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-28:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 7))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-28:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 7))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 7)) ((fun t : ℝ => ((((-28:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 7))) t) t := by
    intro t _
    exact jet_boundary_x0_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z7
-- end-independent-proof

-- independent-proof integral-flow-x1-z6
-- prerequisite flow-x1-z6
theorem period_integral_flow_x1_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-22:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-22:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 6) ((fun t : ℝ => ((-22:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_flow_x1_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z6
-- end-independent-proof

-- independent-proof integral-boundary-x1-z6
-- prerequisite boundary-x1-z6
theorem period_integral_boundary_x1_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-22:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-22:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 6)) ((fun t : ℝ => ((((-22:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_boundary_x1_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x1_z6
-- end-independent-proof

-- independent-proof integral-flow-x2-z5
-- prerequisite flow-x2-z5
theorem period_integral_flow_x2_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-16:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-16:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 2 * o.z u ^ 5) ((fun t : ℝ => ((-16:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_flow_x2_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x2_z5
-- end-independent-proof

-- independent-proof integral-boundary-x2-z5
-- prerequisite boundary-x2-z5
theorem period_integral_boundary_x2_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 5)) ((fun t : ℝ => ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_boundary_x2_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x2_z5
-- end-independent-proof

-- independent-proof integral-flow-x3-z4
-- prerequisite flow-x3-z4
theorem period_integral_flow_x3_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-10:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-10:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 3 * o.z u ^ 4) ((fun t : ℝ => ((-10:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_flow_x3_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x3_z4
-- end-independent-proof

-- independent-proof integral-boundary-x3-z4
-- prerequisite boundary-x3-z4
theorem period_integral_boundary_x3_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 4)) ((fun t : ℝ => ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_boundary_x3_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x3_z4
-- end-independent-proof

-- independent-proof integral-flow-x4-z3
-- prerequisite flow-x4-z3
theorem period_integral_flow_x4_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-4:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-4:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 4 * o.z u ^ 3) ((fun t : ℝ => ((-4:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_flow_x4_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x4_z3
-- end-independent-proof

-- independent-proof integral-boundary-x4-z3
-- prerequisite boundary-x4-z3
theorem period_integral_boundary_x4_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 3)) ((fun t : ℝ => ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_boundary_x4_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x4_z3
-- end-independent-proof

-- independent-proof integral-flow-x5-z2
-- prerequisite flow-x5-z2
theorem period_integral_flow_x5_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((2:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((2:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 5 * o.z u ^ 2) ((fun t : ℝ => ((2:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x5_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x5_z2
-- end-independent-proof

-- independent-proof integral-boundary-x5-z2
-- prerequisite boundary-x5-z2
theorem period_integral_boundary_x5_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 2)) ((fun t : ℝ => ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_boundary_x5_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x5_z2
-- end-independent-proof

-- independent-proof integral-flow-x6-z1
-- prerequisite flow-x6-z1
theorem period_integral_flow_x6_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((8:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((8:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 6 * o.z u ^ 1) ((fun t : ℝ => ((8:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x6_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x6_z1
-- end-independent-proof

-- independent-proof integral-boundary-x6-z1
-- prerequisite boundary-x6-z1
theorem period_integral_boundary_x6_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 1)) ((fun t : ℝ => ((((8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x6_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x6_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z8
-- prerequisite flow-x0-z8
theorem period_integral_flow_x0_z8 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-32:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 8))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-32:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 8))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 8) ((fun t : ℝ => ((-32:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 8))) t) t := by
    intro t _
    exact jet_flow_x0_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z8
-- end-independent-proof

-- independent-proof integral-boundary-x0-z8
-- prerequisite boundary-x0-z8
theorem period_integral_boundary_x0_z8 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-32:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 8))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-32:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 8))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 8)) ((fun t : ℝ => ((((-32:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 8))) t) t := by
    intro t _
    exact jet_boundary_x0_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z8
-- end-independent-proof

-- independent-proof integral-flow-x1-z7
-- prerequisite flow-x1-z7
theorem period_integral_flow_x1_z7 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-26:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 7))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-26:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 7))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 7) ((fun t : ℝ => ((-26:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 7))) t) t := by
    intro t _
    exact jet_flow_x1_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z7
-- end-independent-proof

-- independent-proof integral-boundary-x1-z7
-- prerequisite boundary-x1-z7
theorem period_integral_boundary_x1_z7 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-26:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 7))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-26:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 7))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 7)) ((fun t : ℝ => ((((-26:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 7))) t) t := by
    intro t _
    exact jet_boundary_x1_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x1_z7
-- end-independent-proof

-- independent-proof integral-flow-x2-z6
-- prerequisite flow-x2-z6
theorem period_integral_flow_x2_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-20:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-20:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 2 * o.z u ^ 6) ((fun t : ℝ => ((-20:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_flow_x2_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x2_z6
-- end-independent-proof

-- independent-proof integral-boundary-x2-z6
-- prerequisite boundary-x2-z6
theorem period_integral_boundary_x2_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 6)) ((fun t : ℝ => ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_boundary_x2_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x2_z6
-- end-independent-proof

-- independent-proof integral-flow-x3-z5
-- prerequisite flow-x3-z5
theorem period_integral_flow_x3_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-14:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-14:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 3 * o.z u ^ 5) ((fun t : ℝ => ((-14:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_flow_x3_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x3_z5
-- end-independent-proof

-- independent-proof integral-boundary-x3-z5
-- prerequisite boundary-x3-z5
theorem period_integral_boundary_x3_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 5)) ((fun t : ℝ => ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_boundary_x3_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x3_z5
-- end-independent-proof

-- independent-proof integral-flow-x4-z4
-- prerequisite flow-x4-z4
theorem period_integral_flow_x4_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-8:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-8:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 4 * o.z u ^ 4) ((fun t : ℝ => ((-8:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_flow_x4_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x4_z4
-- end-independent-proof

-- independent-proof integral-boundary-x4-z4
-- prerequisite boundary-x4-z4
theorem period_integral_boundary_x4_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 4)) ((fun t : ℝ => ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_boundary_x4_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x4_z4
-- end-independent-proof

-- independent-proof integral-flow-x5-z3
-- prerequisite flow-x5-z3
theorem period_integral_flow_x5_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-2:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-2:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 5 * o.z u ^ 3) ((fun t : ℝ => ((-2:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_flow_x5_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x5_z3
-- end-independent-proof

-- independent-proof integral-boundary-x5-z3
-- prerequisite boundary-x5-z3
theorem period_integral_boundary_x5_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 3)) ((fun t : ℝ => ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_boundary_x5_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x5_z3
-- end-independent-proof

-- independent-proof integral-flow-x6-z2
-- prerequisite flow-x6-z2
theorem period_integral_flow_x6_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 6 * o.z u ^ 2) ((fun t : ℝ => ((4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x6_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x6_z2
-- end-independent-proof

-- independent-proof integral-boundary-x6-z2
-- prerequisite boundary-x6-z2
theorem period_integral_boundary_x6_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 2)) ((fun t : ℝ => ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_boundary_x6_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x6_z2
-- end-independent-proof

-- independent-proof integral-flow-x7-z1
-- prerequisite flow-x7-z1
theorem period_integral_flow_x7_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((10:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((10:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 7 * o.z u ^ 1) ((fun t : ℝ => ((10:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x7_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x7_z1
-- end-independent-proof

-- independent-proof integral-boundary-x7-z1
-- prerequisite boundary-x7-z1
theorem period_integral_boundary_x7_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 1)) ((fun t : ℝ => ((((10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x7_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x7_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z9
-- prerequisite flow-x0-z9
theorem period_integral_flow_x0_z9 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-36:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 9))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-36:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 9))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 9) ((fun t : ℝ => ((-36:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 9))) t) t := by
    intro t _
    exact jet_flow_x0_z9 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z9
-- end-independent-proof

-- independent-proof integral-boundary-x0-z9
-- prerequisite boundary-x0-z9
theorem period_integral_boundary_x0_z9 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-36:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 9))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-36:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 9))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 9)) ((fun t : ℝ => ((((-36:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 9))) t) t := by
    intro t _
    exact jet_boundary_x0_z9 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x0_z9
-- end-independent-proof

-- independent-proof integral-flow-x1-z8
-- prerequisite flow-x1-z8
theorem period_integral_flow_x1_z8 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-30:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 8))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-30:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 8))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 8) ((fun t : ℝ => ((-30:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 8))) t) t := by
    intro t _
    exact jet_flow_x1_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z8
-- end-independent-proof

-- independent-proof integral-boundary-x1-z8
-- prerequisite boundary-x1-z8
theorem period_integral_boundary_x1_z8 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-30:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 8))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-30:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 8))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 8)) ((fun t : ℝ => ((((-30:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 8))) t) t := by
    intro t _
    exact jet_boundary_x1_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x1_z8
-- end-independent-proof

-- independent-proof integral-flow-x2-z7
-- prerequisite flow-x2-z7
theorem period_integral_flow_x2_z7 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-24:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 7))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-24:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 7))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 2 * o.z u ^ 7) ((fun t : ℝ => ((-24:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 7))) t) t := by
    intro t _
    exact jet_flow_x2_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x2_z7
-- end-independent-proof

-- independent-proof integral-boundary-x2-z7
-- prerequisite boundary-x2-z7
theorem period_integral_boundary_x2_z7 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 7))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 7))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 7)) ((fun t : ℝ => ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 7))) t) t := by
    intro t _
    exact jet_boundary_x2_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x2_z7
-- end-independent-proof

-- independent-proof integral-flow-x3-z6
-- prerequisite flow-x3-z6
theorem period_integral_flow_x3_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-18:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-18:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 3 * o.z u ^ 6) ((fun t : ℝ => ((-18:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_flow_x3_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x3_z6
-- end-independent-proof

-- independent-proof integral-boundary-x3-z6
-- prerequisite boundary-x3-z6
theorem period_integral_boundary_x3_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 6)) ((fun t : ℝ => ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_boundary_x3_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x3_z6
-- end-independent-proof

-- independent-proof integral-flow-x4-z5
-- prerequisite flow-x4-z5
theorem period_integral_flow_x4_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-12:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-12:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 4 * o.z u ^ 5) ((fun t : ℝ => ((-12:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_flow_x4_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x4_z5
-- end-independent-proof

-- independent-proof integral-boundary-x4-z5
-- prerequisite boundary-x4-z5
theorem period_integral_boundary_x4_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 5)) ((fun t : ℝ => ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_boundary_x4_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x4_z5
-- end-independent-proof

-- independent-proof integral-flow-x5-z4
-- prerequisite flow-x5-z4
theorem period_integral_flow_x5_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-6:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-6:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 5 * o.z u ^ 4) ((fun t : ℝ => ((-6:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_flow_x5_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x5_z4
-- end-independent-proof

-- independent-proof integral-boundary-x5-z4
-- prerequisite boundary-x5-z4
theorem period_integral_boundary_x5_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 4)) ((fun t : ℝ => ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_boundary_x5_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x5_z4
-- end-independent-proof

-- independent-proof integral-flow-x6-z3
-- prerequisite flow-x6-z3
theorem period_integral_flow_x6_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((0:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((0:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 6 * o.z u ^ 3) ((fun t : ℝ => ((0:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_flow_x6_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x6_z3
-- end-independent-proof

-- independent-proof integral-boundary-x6-z3
-- prerequisite boundary-x6-z3
theorem period_integral_boundary_x6_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 3)) ((fun t : ℝ => ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_boundary_x6_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x6_z3
-- end-independent-proof

-- independent-proof integral-flow-x7-z2
-- prerequisite flow-x7-z2
theorem period_integral_flow_x7_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((6:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((6:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 7 * o.z u ^ 2) ((fun t : ℝ => ((6:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x7_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x7_z2
-- end-independent-proof

-- independent-proof integral-boundary-x7-z2
-- prerequisite boundary-x7-z2
theorem period_integral_boundary_x7_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 2)) ((fun t : ℝ => ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_boundary_x7_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x7_z2
-- end-independent-proof

-- independent-proof integral-flow-x8-z1
-- prerequisite flow-x8-z1
theorem period_integral_flow_x8_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((12:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((12:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 8 * o.z u ^ 1) ((fun t : ℝ => ((12:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x8_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x8_z1
-- end-independent-proof

-- independent-proof integral-boundary-x8-z1
-- prerequisite boundary-x8-z1
theorem period_integral_boundary_x8_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((((12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((((12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * (o.x u ^ 8 * o.z u ^ 1)) ((fun t : ℝ => ((((12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_boundary_x8_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t) o.H (o.dH t) rfl (o.energy t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_boundary_x8_z1
-- end-independent-proof

-- independent-proof integral-flow-x0-z10
-- prerequisite flow-x0-z10
theorem period_integral_flow_x0_z10 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-40:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 10))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-40:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 10))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 0 * o.z u ^ 10) ((fun t : ℝ => ((-40:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 10))) t) t := by
    intro t _
    exact jet_flow_x0_z10 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x0_z10
-- end-independent-proof

-- independent-proof integral-flow-x1-z9
-- prerequisite flow-x1-z9
theorem period_integral_flow_x1_z9 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-34:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 9))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-34:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 9))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 1 * o.z u ^ 9) ((fun t : ℝ => ((-34:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 9))) t) t := by
    intro t _
    exact jet_flow_x1_z9 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x1_z9
-- end-independent-proof

-- independent-proof integral-flow-x2-z8
-- prerequisite flow-x2-z8
theorem period_integral_flow_x2_z8 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-28:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 8))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-28:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 8))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 2 * o.z u ^ 8) ((fun t : ℝ => ((-28:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 8))) t) t := by
    intro t _
    exact jet_flow_x2_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x2_z8
-- end-independent-proof

-- independent-proof integral-flow-x3-z7
-- prerequisite flow-x3-z7
theorem period_integral_flow_x3_z7 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-22:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 7))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-22:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 7))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 3 * o.z u ^ 7) ((fun t : ℝ => ((-22:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 7))) t) t := by
    intro t _
    exact jet_flow_x3_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x3_z7
-- end-independent-proof

-- independent-proof integral-flow-x4-z6
-- prerequisite flow-x4-z6
theorem period_integral_flow_x4_z6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-16:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 6))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-16:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 6))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 4 * o.z u ^ 6) ((fun t : ℝ => ((-16:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 6))) t) t := by
    intro t _
    exact jet_flow_x4_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x4_z6
-- end-independent-proof

-- independent-proof integral-flow-x5-z5
-- prerequisite flow-x5-z5
theorem period_integral_flow_x5_z5 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-10:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 5))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-10:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 5))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 5 * o.z u ^ 5) ((fun t : ℝ => ((-10:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 5))) t) t := by
    intro t _
    exact jet_flow_x5_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x5_z5
-- end-independent-proof

-- independent-proof integral-flow-x6-z4
-- prerequisite flow-x6-z4
theorem period_integral_flow_x6_z4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((-4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((-4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 6 * o.z u ^ 4) ((fun t : ℝ => ((-4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 4))) t) t := by
    intro t _
    exact jet_flow_x6_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x6_z4
-- end-independent-proof

-- independent-proof integral-flow-x7-z3
-- prerequisite flow-x7-z3
theorem period_integral_flow_x7_z3 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((2:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((2:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 7 * o.z u ^ 3) ((fun t : ℝ => ((2:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 3))) t) t := by
    intro t _
    exact jet_flow_x7_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x7_z3
-- end-independent-proof

-- independent-proof integral-flow-x8-z2
-- prerequisite flow-x8-z2
theorem period_integral_flow_x8_z2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((8:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((8:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 8 * o.z u ^ 2) ((fun t : ℝ => ((8:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 2))) t) t := by
    intro t _
    exact jet_flow_x8_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x8_z2
-- end-independent-proof

-- independent-proof integral-flow-x9-z1
-- prerequisite flow-x9-z1
theorem period_integral_flow_x9_z1 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => ((14:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, ((14:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.x u ^ 9 * o.z u ^ 1) ((fun t : ℝ => ((14:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 1))) t) t := by
    intro t _
    exact jet_flow_x9_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_flow_x9_z1
-- end-independent-proof

-- independent-proof integral-primitive-p2
-- prerequisite primitive-p2
theorem period_integral_primitive_p2 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((-15)*o.z t ^1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((-15)*o.z t ^1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (15/4)*(o.x u ^ 0 * o.z u ^ 1)) ((fun t : ℝ => (o.H t*((-15)*o.z t ^1))) t) t := by
    intro t _
    exact jet_primitive_p2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p2
-- end-independent-proof

-- independent-proof integral-primitive-p4
-- prerequisite primitive-p4
theorem period_integral_primitive_p4 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((135/2)*o.x t ^1*o.z t ^1 + (459)*o.z t ^2 + (-204)*o.z t ^1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((135/2)*o.x t ^1*o.z t ^1 + (459)*o.z t ^2 + (-204)*o.z t ^1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-135/4)*(o.x u ^ 1 * o.z u ^ 1) + (-459/8)*(o.x u ^ 0 * o.z u ^ 2) + (51)*(o.x u ^ 0 * o.z u ^ 1)) ((fun t : ℝ => (o.H t*((135/2)*o.x t ^1*o.z t ^1 + (459)*o.z t ^2 + (-204)*o.z t ^1))) t) t := by
    intro t _
    exact jet_primitive_p4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p4
-- end-independent-proof

-- independent-proof integral-primitive-p6
-- prerequisite primitive-p6
theorem period_integral_primitive_p6 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((1107/2)*o.x t ^1*o.z t ^1 + (-9045/2)*o.x t ^1*o.z t ^2 + (9774)*o.z t ^2 + (-10800)*o.z t ^3 + (-1392)*o.z t ^1))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((1107/2)*o.x t ^1*o.z t ^1 + (-9045/2)*o.x t ^1*o.z t ^2 + (9774)*o.z t ^2 + (-10800)*o.z t ^3 + (-1392)*o.z t ^1))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-1107/4)*(o.x u ^ 1 * o.z u ^ 1) + (3015/4)*(o.x u ^ 1 * o.z u ^ 2) + (-4887/4)*(o.x u ^ 0 * o.z u ^ 2) + (900)*(o.x u ^ 0 * o.z u ^ 3) + (348)*(o.x u ^ 0 * o.z u ^ 1)) ((fun t : ℝ => (o.H t*((1107/2)*o.x t ^1*o.z t ^1 + (-9045/2)*o.x t ^1*o.z t ^2 + (9774)*o.z t ^2 + (-10800)*o.z t ^3 + (-1392)*o.z t ^1))) t) t := by
    intro t _
    exact jet_primitive_p6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p6
-- end-independent-proof

-- independent-proof integral-primitive-p8
-- prerequisite primitive-p8
theorem period_integral_primitive_p8 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((6723/2)*o.x t ^1*o.z t ^1 + (-179199/2)*o.x t ^1*o.z t ^2 + (121824)*o.z t ^2 + (-358371)*o.z t ^3 + (-7872)*o.z t ^1 + (181440)*o.x t ^1*o.z t ^3 + (268299)*o.z t ^4 + (20925/2)*o.x t ^2*o.z t ^2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((6723/2)*o.x t ^1*o.z t ^1 + (-179199/2)*o.x t ^1*o.z t ^2 + (121824)*o.z t ^2 + (-358371)*o.z t ^3 + (-7872)*o.z t ^1 + (181440)*o.x t ^1*o.z t ^3 + (268299)*o.z t ^4 + (20925/2)*o.x t ^2*o.z t ^2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-6723/4)*(o.x u ^ 1 * o.z u ^ 1) + (59733/4)*(o.x u ^ 1 * o.z u ^ 2) + (-15228)*(o.x u ^ 0 * o.z u ^ 2) + (119457/4)*(o.x u ^ 0 * o.z u ^ 3) + (1968)*(o.x u ^ 0 * o.z u ^ 1) + (-18144)*(o.x u ^ 1 * o.z u ^ 3) + (-268299/16)*(o.x u ^ 0 * o.z u ^ 4) + (-20925/8)*(o.x u ^ 2 * o.z u ^ 2)) ((fun t : ℝ => (o.H t*((6723/2)*o.x t ^1*o.z t ^1 + (-179199/2)*o.x t ^1*o.z t ^2 + (121824)*o.z t ^2 + (-358371)*o.z t ^3 + (-7872)*o.z t ^1 + (181440)*o.x t ^1*o.z t ^3 + (268299)*o.z t ^4 + (20925/2)*o.x t ^2*o.z t ^2))) t) t := by
    intro t _
    exact jet_primitive_p8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p8
-- end-independent-proof

-- independent-proof integral-primitive-p10
-- prerequisite primitive-p10
theorem period_integral_primitive_p10 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((36099/2)*o.x t ^1*o.z t ^1 + (-2541699/2)*o.x t ^1*o.z t ^2 + (1322784)*o.z t ^2 + (-8284356)*o.z t ^3 + (-40704)*o.z t ^1 + (7714845)*o.x t ^1*o.z t ^3 + (16304976)*o.z t ^4 + (-18373635/2)*o.x t ^1*o.z t ^4 + (-9734175)*o.z t ^5 + (1078515/4)*o.x t ^2*o.z t ^2 + (-3079215/2)*o.x t ^2*o.z t ^3 + (-70875/8)*o.x t ^3*o.z t ^2))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((36099/2)*o.x t ^1*o.z t ^1 + (-2541699/2)*o.x t ^1*o.z t ^2 + (1322784)*o.z t ^2 + (-8284356)*o.z t ^3 + (-40704)*o.z t ^1 + (7714845)*o.x t ^1*o.z t ^3 + (16304976)*o.z t ^4 + (-18373635/2)*o.x t ^1*o.z t ^4 + (-9734175)*o.z t ^5 + (1078515/4)*o.x t ^2*o.z t ^2 + (-3079215/2)*o.x t ^2*o.z t ^3 + (-70875/8)*o.x t ^3*o.z t ^2))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-36099/4)*(o.x u ^ 1 * o.z u ^ 1) + (847233/4)*(o.x u ^ 1 * o.z u ^ 2) + (-165348)*(o.x u ^ 0 * o.z u ^ 2) + (690363)*(o.x u ^ 0 * o.z u ^ 3) + (10176)*(o.x u ^ 0 * o.z u ^ 1) + (-1542969/2)*(o.x u ^ 1 * o.z u ^ 3) + (-1019061)*(o.x u ^ 0 * o.z u ^ 4) + (2624805/4)*(o.x u ^ 1 * o.z u ^ 4) + (1946835/4)*(o.x u ^ 0 * o.z u ^ 5) + (-1078515/16)*(o.x u ^ 2 * o.z u ^ 2) + (3079215/16)*(o.x u ^ 2 * o.z u ^ 3) + (70875/16)*(o.x u ^ 3 * o.z u ^ 2)) ((fun t : ℝ => (o.H t*((36099/2)*o.x t ^1*o.z t ^1 + (-2541699/2)*o.x t ^1*o.z t ^2 + (1322784)*o.z t ^2 + (-8284356)*o.z t ^3 + (-40704)*o.z t ^1 + (7714845)*o.x t ^1*o.z t ^3 + (16304976)*o.z t ^4 + (-18373635/2)*o.x t ^1*o.z t ^4 + (-9734175)*o.z t ^5 + (1078515/4)*o.x t ^2*o.z t ^2 + (-3079215/2)*o.x t ^2*o.z t ^3 + (-70875/8)*o.x t ^3*o.z t ^2))) t) t := by
    intro t _
    exact jet_primitive_p10 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p10
-- end-independent-proof

-- independent-proof integral-primitive-p12
-- prerequisite primitive-p12
theorem period_integral_primitive_p12 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((181251/2)*o.x t ^1*o.z t ^1 + (-34732935/2)*o.x t ^1*o.z t ^2 + (14964480)*o.z t ^2 + (-207084384)*o.z t ^3 + (-199680)*o.z t ^1 + (554941935/2)*o.x t ^1*o.z t ^3 + (886748310)*o.z t ^4 + (-978983901)*o.x t ^1*o.z t ^4 + (-1408223475)*o.z t ^5 + (879994125)*o.x t ^1*o.z t ^5 + (732953124)*o.z t ^6 + (5065821)*o.x t ^2*o.z t ^2 + (-214406595/2)*o.x t ^2*o.z t ^3 + (1003729725/4)*o.x t ^2*o.z t ^4 + (-1204875/4)*o.x t ^3*o.z t ^2 + (89517555/8)*o.x t ^3*o.z t ^3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((181251/2)*o.x t ^1*o.z t ^1 + (-34732935/2)*o.x t ^1*o.z t ^2 + (14964480)*o.z t ^2 + (-207084384)*o.z t ^3 + (-199680)*o.z t ^1 + (554941935/2)*o.x t ^1*o.z t ^3 + (886748310)*o.z t ^4 + (-978983901)*o.x t ^1*o.z t ^4 + (-1408223475)*o.z t ^5 + (879994125)*o.x t ^1*o.z t ^5 + (732953124)*o.z t ^6 + (5065821)*o.x t ^2*o.z t ^2 + (-214406595/2)*o.x t ^2*o.z t ^3 + (1003729725/4)*o.x t ^2*o.z t ^4 + (-1204875/4)*o.x t ^3*o.z t ^2 + (89517555/8)*o.x t ^3*o.z t ^3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-181251/4)*(o.x u ^ 1 * o.z u ^ 1) + (11577645/4)*(o.x u ^ 1 * o.z u ^ 2) + (-1870560)*(o.x u ^ 0 * o.z u ^ 2) + (17257032)*(o.x u ^ 0 * o.z u ^ 3) + (49920)*(o.x u ^ 0 * o.z u ^ 1) + (-110988387/4)*(o.x u ^ 1 * o.z u ^ 3) + (-443374155/8)*(o.x u ^ 0 * o.z u ^ 4) + (139854843/2)*(o.x u ^ 1 * o.z u ^ 4) + (281644695/4)*(o.x u ^ 0 * o.z u ^ 5) + (-97777125/2)*(o.x u ^ 1 * o.z u ^ 5) + (-61079427/2)*(o.x u ^ 0 * o.z u ^ 6) + (-5065821/4)*(o.x u ^ 2 * o.z u ^ 2) + (214406595/16)*(o.x u ^ 2 * o.z u ^ 3) + (-334576575/16)*(o.x u ^ 2 * o.z u ^ 4) + (1204875/8)*(o.x u ^ 3 * o.z u ^ 2) + (-29839185/16)*(o.x u ^ 3 * o.z u ^ 3)) ((fun t : ℝ => (o.H t*((181251/2)*o.x t ^1*o.z t ^1 + (-34732935/2)*o.x t ^1*o.z t ^2 + (14964480)*o.z t ^2 + (-207084384)*o.z t ^3 + (-199680)*o.z t ^1 + (554941935/2)*o.x t ^1*o.z t ^3 + (886748310)*o.z t ^4 + (-978983901)*o.x t ^1*o.z t ^4 + (-1408223475)*o.z t ^5 + (879994125)*o.x t ^1*o.z t ^5 + (732953124)*o.z t ^6 + (5065821)*o.x t ^2*o.z t ^2 + (-214406595/2)*o.x t ^2*o.z t ^3 + (1003729725/4)*o.x t ^2*o.z t ^4 + (-1204875/4)*o.x t ^3*o.z t ^2 + (89517555/8)*o.x t ^3*o.z t ^3))) t) t := by
    intro t _
    exact jet_primitive_p12 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p12
-- end-independent-proof

-- independent-proof integral-primitive-p14
-- prerequisite primitive-p14
theorem period_integral_primitive_p14 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((872451/2)*o.x t ^1*o.z t ^1 + (-501167115/2)*o.x t ^1*o.z t ^2 + (190895616)*o.z t ^2 + (-6226042752)*o.z t ^3 + (-946176)*o.z t ^1 + (10462919040)*o.x t ^1*o.z t ^3 + (54211024656)*o.z t ^4 + (-171854278155/2)*o.x t ^1*o.z t ^4 + (-175307900265)*o.z t ^5 + (423420295779/2)*o.x t ^1*o.z t ^5 + (231374285136)*o.z t ^6 + (-304875069345/2)*o.x t ^1*o.z t ^6 + (-105708494340)*o.z t ^7 + (348979077/4)*o.x t ^2*o.z t ^2 + (-11250556317/2)*o.x t ^2*o.z t ^3 + (41791112055)*o.x t ^2*o.z t ^4 + (-60759967860)*o.x t ^2*o.z t ^5 + (-54077625/8)*o.x t ^3*o.z t ^2 + (8485272045/8)*o.x t ^3*o.z t ^3 + (-48561028875/8)*o.x t ^3*o.z t ^4 + (-201696075/4)*o.x t ^4*o.z t ^3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((872451/2)*o.x t ^1*o.z t ^1 + (-501167115/2)*o.x t ^1*o.z t ^2 + (190895616)*o.z t ^2 + (-6226042752)*o.z t ^3 + (-946176)*o.z t ^1 + (10462919040)*o.x t ^1*o.z t ^3 + (54211024656)*o.z t ^4 + (-171854278155/2)*o.x t ^1*o.z t ^4 + (-175307900265)*o.z t ^5 + (423420295779/2)*o.x t ^1*o.z t ^5 + (231374285136)*o.z t ^6 + (-304875069345/2)*o.x t ^1*o.z t ^6 + (-105708494340)*o.z t ^7 + (348979077/4)*o.x t ^2*o.z t ^2 + (-11250556317/2)*o.x t ^2*o.z t ^3 + (41791112055)*o.x t ^2*o.z t ^4 + (-60759967860)*o.x t ^2*o.z t ^5 + (-54077625/8)*o.x t ^3*o.z t ^2 + (8485272045/8)*o.x t ^3*o.z t ^3 + (-48561028875/8)*o.x t ^3*o.z t ^4 + (-201696075/4)*o.x t ^4*o.z t ^3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-872451/4)*(o.x u ^ 1 * o.z u ^ 1) + (167055705/4)*(o.x u ^ 1 * o.z u ^ 2) + (-23861952)*(o.x u ^ 0 * o.z u ^ 2) + (518836896)*(o.x u ^ 0 * o.z u ^ 3) + (236544)*(o.x u ^ 0 * o.z u ^ 1) + (-1046291904)*(o.x u ^ 1 * o.z u ^ 3) + (-3388189041)*(o.x u ^ 0 * o.z u ^ 4) + (24550611165/4)*(o.x u ^ 1 * o.z u ^ 4) + (35061580053/4)*(o.x u ^ 0 * o.z u ^ 5) + (-47046699531/4)*(o.x u ^ 1 * o.z u ^ 5) + (-9640595214)*(o.x u ^ 0 * o.z u ^ 6) + (27715915395/4)*(o.x u ^ 1 * o.z u ^ 6) + (26427123585/7)*(o.x u ^ 0 * o.z u ^ 7) + (-348979077/16)*(o.x u ^ 2 * o.z u ^ 2) + (11250556317/16)*(o.x u ^ 2 * o.z u ^ 3) + (-13930370685/4)*(o.x u ^ 2 * o.z u ^ 4) + (15189991965/4)*(o.x u ^ 2 * o.z u ^ 5) + (54077625/16)*(o.x u ^ 3 * o.z u ^ 2) + (-2828424015/16)*(o.x u ^ 3 * o.z u ^ 3) + (9712205775/16)*(o.x u ^ 3 * o.z u ^ 4) + (201696075/16)*(o.x u ^ 4 * o.z u ^ 3)) ((fun t : ℝ => (o.H t*((872451/2)*o.x t ^1*o.z t ^1 + (-501167115/2)*o.x t ^1*o.z t ^2 + (190895616)*o.z t ^2 + (-6226042752)*o.z t ^3 + (-946176)*o.z t ^1 + (10462919040)*o.x t ^1*o.z t ^3 + (54211024656)*o.z t ^4 + (-171854278155/2)*o.x t ^1*o.z t ^4 + (-175307900265)*o.z t ^5 + (423420295779/2)*o.x t ^1*o.z t ^5 + (231374285136)*o.z t ^6 + (-304875069345/2)*o.x t ^1*o.z t ^6 + (-105708494340)*o.z t ^7 + (348979077/4)*o.x t ^2*o.z t ^2 + (-11250556317/2)*o.x t ^2*o.z t ^3 + (41791112055)*o.x t ^2*o.z t ^4 + (-60759967860)*o.x t ^2*o.z t ^5 + (-54077625/8)*o.x t ^3*o.z t ^2 + (8485272045/8)*o.x t ^3*o.z t ^3 + (-48561028875/8)*o.x t ^3*o.z t ^4 + (-201696075/4)*o.x t ^4*o.z t ^3))) t) t := by
    intro t _
    exact jet_primitive_p14 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p14
-- end-independent-proof

-- independent-proof integral-primitive-p16
-- prerequisite primitive-p16
theorem period_integral_primitive_p16 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((4079619/2)*o.x t ^1*o.z t ^1 + (-7647146415/2)*o.x t ^1*o.z t ^2 + (2721447936)*o.z t ^2 + (-209741923584)*o.z t ^3 + (-4374528)*o.z t ^1 + (808055017065/2)*o.x t ^1*o.z t ^3 + (3493523805120)*o.z t ^4 + (-6914631852135)*o.x t ^1*o.z t ^4 + (-20408730008940)*o.z t ^5 + (35102989397070)*o.x t ^1*o.z t ^5 + (51102081058653)*o.z t ^6 + (-64530775831797)*o.x t ^1*o.z t ^6 + (-56528775737091)*o.z t ^7 + (38201788137240)*o.x t ^1*o.z t ^7 + (22702980748059)*o.z t ^8 + (2916466155/2)*o.x t ^2*o.z t ^2 + (-522361999575/2)*o.x t ^2*o.z t ^3 + (4676449144455)*o.x t ^2*o.z t ^4 + (-19009846840770)*o.x t ^2*o.z t ^5 + (78414385004415/4)*o.x t ^2*o.z t ^6 + (-256780125/2)*o.x t ^3*o.z t ^2 + (260409840705/4)*o.x t ^3*o.z t ^3 + (-4970945016765/4)*o.x t ^3*o.z t ^4 + (25573384111905/8)*o.x t ^3*o.z t ^5 + (-42374163825/8)*o.x t ^4*o.z t ^3 + (417338156925/4)*o.x t ^4*o.z t ^4 + (1181472075/16)*o.x t ^5*o.z t ^3))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((4079619/2)*o.x t ^1*o.z t ^1 + (-7647146415/2)*o.x t ^1*o.z t ^2 + (2721447936)*o.z t ^2 + (-209741923584)*o.z t ^3 + (-4374528)*o.z t ^1 + (808055017065/2)*o.x t ^1*o.z t ^3 + (3493523805120)*o.z t ^4 + (-6914631852135)*o.x t ^1*o.z t ^4 + (-20408730008940)*o.z t ^5 + (35102989397070)*o.x t ^1*o.z t ^5 + (51102081058653)*o.z t ^6 + (-64530775831797)*o.x t ^1*o.z t ^6 + (-56528775737091)*o.z t ^7 + (38201788137240)*o.x t ^1*o.z t ^7 + (22702980748059)*o.z t ^8 + (2916466155/2)*o.x t ^2*o.z t ^2 + (-522361999575/2)*o.x t ^2*o.z t ^3 + (4676449144455)*o.x t ^2*o.z t ^4 + (-19009846840770)*o.x t ^2*o.z t ^5 + (78414385004415/4)*o.x t ^2*o.z t ^6 + (-256780125/2)*o.x t ^3*o.z t ^2 + (260409840705/4)*o.x t ^3*o.z t ^3 + (-4970945016765/4)*o.x t ^3*o.z t ^4 + (25573384111905/8)*o.x t ^3*o.z t ^5 + (-42374163825/8)*o.x t ^4*o.z t ^3 + (417338156925/4)*o.x t ^4*o.z t ^4 + (1181472075/16)*o.x t ^5*o.z t ^3))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-4079619/4)*(o.x u ^ 1 * o.z u ^ 1) + (2549048805/4)*(o.x u ^ 1 * o.z u ^ 2) + (-340180992)*(o.x u ^ 0 * o.z u ^ 2) + (17478493632)*(o.x u ^ 0 * o.z u ^ 3) + (1093632)*(o.x u ^ 0 * o.z u ^ 1) + (-161611003413/4)*(o.x u ^ 1 * o.z u ^ 3) + (-218345237820)*(o.x u ^ 0 * o.z u ^ 4) + (987804550305/2)*(o.x u ^ 1 * o.z u ^ 4) + (1020436500447)*(o.x u ^ 0 * o.z u ^ 5) + (-1950166077615)*(o.x u ^ 1 * o.z u ^ 5) + (-17034027019551/8)*(o.x u ^ 0 * o.z u ^ 6) + (5866434166527/2)*(o.x u ^ 1 * o.z u ^ 6) + (8075539391013/4)*(o.x u ^ 0 * o.z u ^ 7) + (-1469299543740)*(o.x u ^ 1 * o.z u ^ 7) + (-22702980748059/32)*(o.x u ^ 0 * o.z u ^ 8) + (-2916466155/8)*(o.x u ^ 2 * o.z u ^ 2) + (522361999575/16)*(o.x u ^ 2 * o.z u ^ 3) + (-1558816381485/4)*(o.x u ^ 2 * o.z u ^ 4) + (9504923420385/8)*(o.x u ^ 2 * o.z u ^ 5) + (-15682877000883/16)*(o.x u ^ 2 * o.z u ^ 6) + (256780125/4)*(o.x u ^ 3 * o.z u ^ 2) + (-86803280235/8)*(o.x u ^ 3 * o.z u ^ 3) + (994189003353/8)*(o.x u ^ 3 * o.z u ^ 4) + (-3653340587415/16)*(o.x u ^ 3 * o.z u ^ 5) + (42374163825/32)*(o.x u ^ 4 * o.z u ^ 3) + (-417338156925/32)*(o.x u ^ 4 * o.z u ^ 4) + (-1181472075/32)*(o.x u ^ 5 * o.z u ^ 3)) ((fun t : ℝ => (o.H t*((4079619/2)*o.x t ^1*o.z t ^1 + (-7647146415/2)*o.x t ^1*o.z t ^2 + (2721447936)*o.z t ^2 + (-209741923584)*o.z t ^3 + (-4374528)*o.z t ^1 + (808055017065/2)*o.x t ^1*o.z t ^3 + (3493523805120)*o.z t ^4 + (-6914631852135)*o.x t ^1*o.z t ^4 + (-20408730008940)*o.z t ^5 + (35102989397070)*o.x t ^1*o.z t ^5 + (51102081058653)*o.z t ^6 + (-64530775831797)*o.x t ^1*o.z t ^6 + (-56528775737091)*o.z t ^7 + (38201788137240)*o.x t ^1*o.z t ^7 + (22702980748059)*o.z t ^8 + (2916466155/2)*o.x t ^2*o.z t ^2 + (-522361999575/2)*o.x t ^2*o.z t ^3 + (4676449144455)*o.x t ^2*o.z t ^4 + (-19009846840770)*o.x t ^2*o.z t ^5 + (78414385004415/4)*o.x t ^2*o.z t ^6 + (-256780125/2)*o.x t ^3*o.z t ^2 + (260409840705/4)*o.x t ^3*o.z t ^3 + (-4970945016765/4)*o.x t ^3*o.z t ^4 + (25573384111905/8)*o.x t ^3*o.z t ^5 + (-42374163825/8)*o.x t ^4*o.z t ^3 + (417338156925/4)*o.x t ^4*o.z t ^4 + (1181472075/16)*o.x t ^5*o.z t ^3))) t) t := by
    intro t _
    exact jet_primitive_p16 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p16
-- end-independent-proof

-- independent-proof integral-primitive-p18
-- prerequisite primitive-p18
theorem period_integral_primitive_p18 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((18677763/2)*o.x t ^1*o.z t ^1 + (-120427060851/2)*o.x t ^1*o.z t ^2 + (41449660416)*o.z t ^2 + (-7384200109056)*o.z t ^3 + (-19857408)*o.z t ^1 + (15492090061125)*o.x t ^1*o.z t ^3 + (226610600444928)*o.z t ^4 + (-1041703061314041/2)*o.x t ^1*o.z t ^4 + (-2249755646812560)*o.z t ^5 + (9738361554471837/2)*o.x t ^1*o.z t ^5 + (9527297895379512)*o.z t ^6 + (-34426059159252717/2)*o.x t ^1*o.z t ^6 + (-19182375913980636)*o.z t ^7 + (24915400334879067)*o.x t ^1*o.z t ^7 + (18131973983679024)*o.z t ^8 + (-12453258149507700)*o.x t ^1*o.z t ^8 + (-6467115142909845)*o.z t ^9 + (96033148263/4)*o.x t ^2*o.z t ^2 + (-22389107445657/2)*o.x t ^2*o.z t ^3 + (864424041129783/2)*o.x t ^2*o.z t ^4 + (-3710192059621278)*o.x t ^2*o.z t ^5 + (9934363143998280)*o.x t ^2*o.z t ^6 + (-7846788740612895)*o.x t ^2*o.z t ^7 + (-18003738375/8)*o.x t ^3*o.z t ^2 + (13061229948369/4)*o.x t ^3*o.z t ^3 + (-626644468069245/4)*o.x t ^3*o.z t ^4 + (9294580431578295/8)*o.x t ^3*o.z t ^5 + (-14532647994230175/8)*o.x t ^3*o.z t ^6 + (-2733737698125/8)*o.x t ^4*o.z t ^3 + (23557595772510)*o.x t ^4*o.z t ^4 + (-987679798809075/8)*o.x t ^4*o.z t ^5 + (127092638925/16)*o.x t ^5*o.z t ^3 + (-17216777344725/16)*o.x t ^5*o.z t ^4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((18677763/2)*o.x t ^1*o.z t ^1 + (-120427060851/2)*o.x t ^1*o.z t ^2 + (41449660416)*o.z t ^2 + (-7384200109056)*o.z t ^3 + (-19857408)*o.z t ^1 + (15492090061125)*o.x t ^1*o.z t ^3 + (226610600444928)*o.z t ^4 + (-1041703061314041/2)*o.x t ^1*o.z t ^4 + (-2249755646812560)*o.z t ^5 + (9738361554471837/2)*o.x t ^1*o.z t ^5 + (9527297895379512)*o.z t ^6 + (-34426059159252717/2)*o.x t ^1*o.z t ^6 + (-19182375913980636)*o.z t ^7 + (24915400334879067)*o.x t ^1*o.z t ^7 + (18131973983679024)*o.z t ^8 + (-12453258149507700)*o.x t ^1*o.z t ^8 + (-6467115142909845)*o.z t ^9 + (96033148263/4)*o.x t ^2*o.z t ^2 + (-22389107445657/2)*o.x t ^2*o.z t ^3 + (864424041129783/2)*o.x t ^2*o.z t ^4 + (-3710192059621278)*o.x t ^2*o.z t ^5 + (9934363143998280)*o.x t ^2*o.z t ^6 + (-7846788740612895)*o.x t ^2*o.z t ^7 + (-18003738375/8)*o.x t ^3*o.z t ^2 + (13061229948369/4)*o.x t ^3*o.z t ^3 + (-626644468069245/4)*o.x t ^3*o.z t ^4 + (9294580431578295/8)*o.x t ^3*o.z t ^5 + (-14532647994230175/8)*o.x t ^3*o.z t ^6 + (-2733737698125/8)*o.x t ^4*o.z t ^3 + (23557595772510)*o.x t ^4*o.z t ^4 + (-987679798809075/8)*o.x t ^4*o.z t ^5 + (127092638925/16)*o.x t ^5*o.z t ^3 + (-17216777344725/16)*o.x t ^5*o.z t ^4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-18677763/4)*(o.x u ^ 1 * o.z u ^ 1) + (40142353617/4)*(o.x u ^ 1 * o.z u ^ 2) + (-5181207552)*(o.x u ^ 0 * o.z u ^ 2) + (615350009088)*(o.x u ^ 0 * o.z u ^ 3) + (4964352)*(o.x u ^ 0 * o.z u ^ 1) + (-3098418012225/2)*(o.x u ^ 1 * o.z u ^ 3) + (-14163162527808)*(o.x u ^ 0 * o.z u ^ 4) + (148814723044863/4)*(o.x u ^ 1 * o.z u ^ 4) + (112487782340628)*(o.x u ^ 0 * o.z u ^ 5) + (-1082040172719093/4)*(o.x u ^ 1 * o.z u ^ 5) + (-396970745640813)*(o.x u ^ 0 * o.z u ^ 6) + (3129641741750247/4)*(o.x u ^ 1 * o.z u ^ 6) + (685084854070737)*(o.x u ^ 0 * o.z u ^ 7) + (-1916569256529159/2)*(o.x u ^ 1 * o.z u ^ 7) + (-1133248373979939/2)*(o.x u ^ 0 * o.z u ^ 8) + (415108604983590)*(o.x u ^ 1 * o.z u ^ 8) + (718568349212205/4)*(o.x u ^ 0 * o.z u ^ 9) + (-96033148263/16)*(o.x u ^ 2 * o.z u ^ 2) + (22389107445657/16)*(o.x u ^ 2 * o.z u ^ 3) + (-288141347043261/8)*(o.x u ^ 2 * o.z u ^ 4) + (1855096029810639/8)*(o.x u ^ 2 * o.z u ^ 5) + (-496718157199914)*(o.x u ^ 2 * o.z u ^ 6) + (2615596246870965/8)*(o.x u ^ 2 * o.z u ^ 7) + (18003738375/16)*(o.x u ^ 3 * o.z u ^ 2) + (-4353743316123/8)*(o.x u ^ 3 * o.z u ^ 3) + (125328893613849/8)*(o.x u ^ 3 * o.z u ^ 4) + (-1327797204511185/16)*(o.x u ^ 3 * o.z u ^ 5) + (1614738666025575/16)*(o.x u ^ 3 * o.z u ^ 6) + (2733737698125/32)*(o.x u ^ 4 * o.z u ^ 3) + (-11778797886255/4)*(o.x u ^ 4 * o.z u ^ 4) + (329226599603025/32)*(o.x u ^ 4 * o.z u ^ 5) + (-127092638925/32)*(o.x u ^ 5 * o.z u ^ 3) + (5738925781575/32)*(o.x u ^ 5 * o.z u ^ 4)) ((fun t : ℝ => (o.H t*((18677763/2)*o.x t ^1*o.z t ^1 + (-120427060851/2)*o.x t ^1*o.z t ^2 + (41449660416)*o.z t ^2 + (-7384200109056)*o.z t ^3 + (-19857408)*o.z t ^1 + (15492090061125)*o.x t ^1*o.z t ^3 + (226610600444928)*o.z t ^4 + (-1041703061314041/2)*o.x t ^1*o.z t ^4 + (-2249755646812560)*o.z t ^5 + (9738361554471837/2)*o.x t ^1*o.z t ^5 + (9527297895379512)*o.z t ^6 + (-34426059159252717/2)*o.x t ^1*o.z t ^6 + (-19182375913980636)*o.z t ^7 + (24915400334879067)*o.x t ^1*o.z t ^7 + (18131973983679024)*o.z t ^8 + (-12453258149507700)*o.x t ^1*o.z t ^8 + (-6467115142909845)*o.z t ^9 + (96033148263/4)*o.x t ^2*o.z t ^2 + (-22389107445657/2)*o.x t ^2*o.z t ^3 + (864424041129783/2)*o.x t ^2*o.z t ^4 + (-3710192059621278)*o.x t ^2*o.z t ^5 + (9934363143998280)*o.x t ^2*o.z t ^6 + (-7846788740612895)*o.x t ^2*o.z t ^7 + (-18003738375/8)*o.x t ^3*o.z t ^2 + (13061229948369/4)*o.x t ^3*o.z t ^3 + (-626644468069245/4)*o.x t ^3*o.z t ^4 + (9294580431578295/8)*o.x t ^3*o.z t ^5 + (-14532647994230175/8)*o.x t ^3*o.z t ^6 + (-2733737698125/8)*o.x t ^4*o.z t ^3 + (23557595772510)*o.x t ^4*o.z t ^4 + (-987679798809075/8)*o.x t ^4*o.z t ^5 + (127092638925/16)*o.x t ^5*o.z t ^3 + (-17216777344725/16)*o.x t ^5*o.z t ^4))) t) t := by
    intro t _
    exact jet_primitive_p18 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p18
-- end-independent-proof

-- independent-proof integral-primitive-p20
-- prerequisite primitive-p20
theorem period_integral_primitive_p20 (o : Orbit)
    (hi : IntervalIntegrable (fun t : ℝ => (o.H t*((84148227/2)*o.x t ^1*o.z t ^1 + (-1921152463191/2)*o.x t ^1*o.z t ^2 + (650817110016)*o.z t ^2 + (-263769863159808)*o.z t ^3 + (-88866816)*o.z t ^1 + (1170379922256675/2)*o.x t ^1*o.z t ^3 + (14643625134223872)*o.z t ^4 + (-37431241238469582)*o.x t ^1*o.z t ^4 + (-239074809193134144)*o.z t ^5 + (1218057698707622613/2)*o.x t ^1*o.z t ^5 + (1614672423831685608)*o.z t ^6 + (-3702902588834992488)*o.x t ^1*o.z t ^6 + (-5282518513518314712)*o.z t ^7 + (19748843396357030631/2)*o.x t ^1*o.z t ^7 + (8842994294419261584)*o.z t ^8 + (-23442759616893632955/2)*o.x t ^1*o.z t ^8 + (-7277558231340960354)*o.z t ^9 + (10115890993528632315/2)*o.x t ^1*o.z t ^9 + (2330554163941520379)*o.z t ^10 + (391336450254)*o.x t ^2*o.z t ^2 + (-908185448704995/2)*o.x t ^2*o.z t ^3 + (71330479644488877/2)*o.x t ^2*o.z t ^4 + (-579187926597933720)*o.x t ^2*o.z t ^5 + (6078624117617161665/2)*o.x t ^2*o.z t ^6 + (-5949818738193583170)*o.x t ^2*o.z t ^7 + (15149783611994040135/4)*o.x t ^2*o.z t ^8 + (-151368233625/4)*o.x t ^3*o.z t ^2 + (1166933687128461/8)*o.x t ^3*o.z t ^3 + (-125287422778477935/8)*o.x t ^3*o.z t ^4 + (2022724330217191755/8)*o.x t ^3*o.z t ^5 + (-8390287558434954285/8)*o.x t ^3*o.z t ^6 + (9195583644609605595/8)*o.x t ^3*o.z t ^7 + (-70378775534025/4)*o.x t ^4*o.z t ^3 + (50658591184196535/16)*o.x t ^4*o.z t ^4 + (-792052187700431295/16)*o.x t ^4*o.z t ^5 + (1014938228330113995/8)*o.x t ^4*o.z t ^6 + (4148486018775/8)*o.x t ^5*o.z t ^3 + (-8156076797259405/32)*o.x t ^5*o.z t ^4 + (107523877775144625/32)*o.x t ^5*o.z t ^5 + (171075026595375/32)*o.x t ^6*o.z t ^4))) volume 0 o.T) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((84148227/2)*o.x t ^1*o.z t ^1 + (-1921152463191/2)*o.x t ^1*o.z t ^2 + (650817110016)*o.z t ^2 + (-263769863159808)*o.z t ^3 + (-88866816)*o.z t ^1 + (1170379922256675/2)*o.x t ^1*o.z t ^3 + (14643625134223872)*o.z t ^4 + (-37431241238469582)*o.x t ^1*o.z t ^4 + (-239074809193134144)*o.z t ^5 + (1218057698707622613/2)*o.x t ^1*o.z t ^5 + (1614672423831685608)*o.z t ^6 + (-3702902588834992488)*o.x t ^1*o.z t ^6 + (-5282518513518314712)*o.z t ^7 + (19748843396357030631/2)*o.x t ^1*o.z t ^7 + (8842994294419261584)*o.z t ^8 + (-23442759616893632955/2)*o.x t ^1*o.z t ^8 + (-7277558231340960354)*o.z t ^9 + (10115890993528632315/2)*o.x t ^1*o.z t ^9 + (2330554163941520379)*o.z t ^10 + (391336450254)*o.x t ^2*o.z t ^2 + (-908185448704995/2)*o.x t ^2*o.z t ^3 + (71330479644488877/2)*o.x t ^2*o.z t ^4 + (-579187926597933720)*o.x t ^2*o.z t ^5 + (6078624117617161665/2)*o.x t ^2*o.z t ^6 + (-5949818738193583170)*o.x t ^2*o.z t ^7 + (15149783611994040135/4)*o.x t ^2*o.z t ^8 + (-151368233625/4)*o.x t ^3*o.z t ^2 + (1166933687128461/8)*o.x t ^3*o.z t ^3 + (-125287422778477935/8)*o.x t ^3*o.z t ^4 + (2022724330217191755/8)*o.x t ^3*o.z t ^5 + (-8390287558434954285/8)*o.x t ^3*o.z t ^6 + (9195583644609605595/8)*o.x t ^3*o.z t ^7 + (-70378775534025/4)*o.x t ^4*o.z t ^3 + (50658591184196535/16)*o.x t ^4*o.z t ^4 + (-792052187700431295/16)*o.x t ^4*o.z t ^5 + (1014938228330113995/8)*o.x t ^4*o.z t ^6 + (4148486018775/8)*o.x t ^5*o.z t ^3 + (-8156076797259405/32)*o.x t ^5*o.z t ^4 + (107523877775144625/32)*o.x t ^5*o.z t ^5 + (171075026595375/32)*o.x t ^6*o.z t ^4))) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => (-84148227/4)*(o.x u ^ 1 * o.z u ^ 1) + (640384154397/4)*(o.x u ^ 1 * o.z u ^ 2) + (-81352138752)*(o.x u ^ 0 * o.z u ^ 2) + (21980821929984)*(o.x u ^ 0 * o.z u ^ 3) + (22216704)*(o.x u ^ 0 * o.z u ^ 1) + (-234075984451335/4)*(o.x u ^ 1 * o.z u ^ 3) + (-915226570888992)*(o.x u ^ 0 * o.z u ^ 4) + (2673660088462113)*(o.x u ^ 1 * o.z u ^ 4) + (59768702298283536/5)*(o.x u ^ 0 * o.z u ^ 5) + (-135339744300846957/4)*(o.x u ^ 1 * o.z u ^ 5) + (-67278017659653567)*(o.x u ^ 0 * o.z u ^ 6) + (168313754037954204)*(o.x u ^ 1 * o.z u ^ 6) + (188661375482796954)*(o.x u ^ 0 * o.z u ^ 7) + (-1519141799719771587/4)*(o.x u ^ 1 * o.z u ^ 7) + (-552687143401203849/2)*(o.x u ^ 0 * o.z u ^ 8) + (1562850641126242197/4)*(o.x u ^ 1 * o.z u ^ 8) + (404308790630053353/2)*(o.x u ^ 0 * o.z u ^ 9) + (-595052411384037195/4)*(o.x u ^ 1 * o.z u ^ 9) + (-2330554163941520379/40)*(o.x u ^ 0 * o.z u ^ 10) + (-195668225127/2)*(o.x u ^ 2 * o.z u ^ 2) + (908185448704995/16)*(o.x u ^ 2 * o.z u ^ 3) + (-23776826548162959/8)*(o.x u ^ 2 * o.z u ^ 4) + (72398490824741715/2)*(o.x u ^ 2 * o.z u ^ 5) + (-1215724823523432333/8)*(o.x u ^ 2 * o.z u ^ 6) + (991636456365597195/4)*(o.x u ^ 2 * o.z u ^ 7) + (-2164254801713434305/16)*(o.x u ^ 2 * o.z u ^ 8) + (151368233625/8)*(o.x u ^ 3 * o.z u ^ 2) + (-388977895709487/16)*(o.x u ^ 3 * o.z u ^ 3) + (25057484555695587/16)*(o.x u ^ 3 * o.z u ^ 4) + (-288960618602455965/16)*(o.x u ^ 3 * o.z u ^ 5) + (932254173159439365/16)*(o.x u ^ 3 * o.z u ^ 6) + (-835962149509964145/16)*(o.x u ^ 3 * o.z u ^ 7) + (70378775534025/16)*(o.x u ^ 4 * o.z u ^ 3) + (-50658591184196535/128)*(o.x u ^ 4 * o.z u ^ 4) + (264017395900143765/64)*(o.x u ^ 4 * o.z u ^ 5) + (-1014938228330113995/128)*(o.x u ^ 4 * o.z u ^ 6) + (-4148486018775/16)*(o.x u ^ 5 * o.z u ^ 3) + (2718692265753135/64)*(o.x u ^ 5 * o.z u ^ 4) + (-21504775555028925/64)*(o.x u ^ 5 * o.z u ^ 5) + (-171075026595375/128)*(o.x u ^ 6 * o.z u ^ 4)) ((fun t : ℝ => (o.H t*((84148227/2)*o.x t ^1*o.z t ^1 + (-1921152463191/2)*o.x t ^1*o.z t ^2 + (650817110016)*o.z t ^2 + (-263769863159808)*o.z t ^3 + (-88866816)*o.z t ^1 + (1170379922256675/2)*o.x t ^1*o.z t ^3 + (14643625134223872)*o.z t ^4 + (-37431241238469582)*o.x t ^1*o.z t ^4 + (-239074809193134144)*o.z t ^5 + (1218057698707622613/2)*o.x t ^1*o.z t ^5 + (1614672423831685608)*o.z t ^6 + (-3702902588834992488)*o.x t ^1*o.z t ^6 + (-5282518513518314712)*o.z t ^7 + (19748843396357030631/2)*o.x t ^1*o.z t ^7 + (8842994294419261584)*o.z t ^8 + (-23442759616893632955/2)*o.x t ^1*o.z t ^8 + (-7277558231340960354)*o.z t ^9 + (10115890993528632315/2)*o.x t ^1*o.z t ^9 + (2330554163941520379)*o.z t ^10 + (391336450254)*o.x t ^2*o.z t ^2 + (-908185448704995/2)*o.x t ^2*o.z t ^3 + (71330479644488877/2)*o.x t ^2*o.z t ^4 + (-579187926597933720)*o.x t ^2*o.z t ^5 + (6078624117617161665/2)*o.x t ^2*o.z t ^6 + (-5949818738193583170)*o.x t ^2*o.z t ^7 + (15149783611994040135/4)*o.x t ^2*o.z t ^8 + (-151368233625/4)*o.x t ^3*o.z t ^2 + (1166933687128461/8)*o.x t ^3*o.z t ^3 + (-125287422778477935/8)*o.x t ^3*o.z t ^4 + (2022724330217191755/8)*o.x t ^3*o.z t ^5 + (-8390287558434954285/8)*o.x t ^3*o.z t ^6 + (9195583644609605595/8)*o.x t ^3*o.z t ^7 + (-70378775534025/4)*o.x t ^4*o.z t ^3 + (50658591184196535/16)*o.x t ^4*o.z t ^4 + (-792052187700431295/16)*o.x t ^4*o.z t ^5 + (1014938228330113995/8)*o.x t ^4*o.z t ^6 + (4148486018775/8)*o.x t ^5*o.z t ^3 + (-8156076797259405/32)*o.x t ^5*o.z t ^4 + (107523877775144625/32)*o.x t ^5*o.z t ^5 + (171075026595375/32)*o.x t ^6*o.z t ^4))) t) t := by
    intro t _
    exact jet_primitive_p20 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [o.px, o.pz, o.ph, sub_self] using e

#print axioms Manuscript15.PeriodicIntegralV4.period_integral_primitive_p20
-- end-independent-proof

-- independent-proof second-flow-x0-z1
-- prerequisite flow-x0-z1
theorem period_second_flow_x0_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 1)))
      ((-4:ℝ)*(o.x t ^ 0 * o.z t ^ 1)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 1)) = fun u => (-4:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x0_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-4:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z1
-- end-independent-proof

-- independent-proof second-boundary-x0-z1
-- prerequisite boundary-x0-z1 flow-x0-z1
theorem period_second_boundary_x0_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 1)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 1)) = fun u => ((-4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x0_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-4:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z2
-- prerequisite flow-x0-z2
theorem period_second_flow_x0_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 2)))
      ((-8:ℝ)*(o.x t ^ 0 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 2)) = fun u => (-8:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x0_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-8:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z2
-- end-independent-proof

-- independent-proof second-boundary-x0-z2
-- prerequisite boundary-x0-z2 flow-x0-z2
theorem period_second_boundary_x0_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 2)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 2)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 2)) = fun u => ((-8:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 2) := by
    funext u
    exact (jet_boundary_x0_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-8:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z2
-- end-independent-proof

-- independent-proof second-flow-x1-z1
-- prerequisite flow-x1-z1
theorem period_second_flow_x1_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 1)))
      ((-2:ℝ)*(o.x t ^ 1 * o.z t ^ 1)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 1)) = fun u => (-2:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x1_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-2:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z1
-- end-independent-proof

-- independent-proof second-boundary-x1-z1
-- prerequisite boundary-x1-z1 flow-x1-z1
theorem period_second_boundary_x1_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 1 * o.z t ^ 1)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 1)) = fun u => ((-2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x1_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x1_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-2:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x1_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z3
-- prerequisite flow-x0-z3
theorem period_second_flow_x0_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 3)))
      ((-12:ℝ)*(o.x t ^ 0 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 3)) = fun u => (-12:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 3) := by
    funext u
    exact (jet_flow_x0_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-12:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z3
-- end-independent-proof

-- independent-proof second-boundary-x0-z3
-- prerequisite boundary-x0-z3 flow-x0-z3
theorem period_second_boundary_x0_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 3)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 3)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 3)) = fun u => ((-12:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 3) := by
    funext u
    exact (jet_boundary_x0_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-12:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z3
-- end-independent-proof

-- independent-proof second-flow-x1-z2
-- prerequisite flow-x1-z2
theorem period_second_flow_x1_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 2)))
      ((-6:ℝ)*(o.x t ^ 1 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 2)) = fun u => (-6:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x1_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-6:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z2
-- end-independent-proof

-- independent-proof second-boundary-x1-z2
-- prerequisite boundary-x1-z2 flow-x1-z2
theorem period_second_boundary_x1_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 2)))
      (o.H t*(o.x t ^ 1 * o.z t ^ 2)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 2)) = fun u => ((-6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 2) := by
    funext u
    exact (jet_boundary_x1_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x1_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-6:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x1_z2
-- end-independent-proof

-- independent-proof second-flow-x2-z1
-- prerequisite flow-x2-z1
theorem period_second_flow_x2_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 1)))
      ((0:ℝ)*(o.x t ^ 2 * o.z t ^ 1)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 1)) = fun u => (0:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x2_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x2_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (0:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x2_z1
-- end-independent-proof

-- independent-proof second-boundary-x2-z1
-- prerequisite boundary-x2-z1 flow-x2-z1
theorem period_second_boundary_x2_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 2 * o.z t ^ 1)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 1)) = fun u => ((0:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x2_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x2_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (0:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x2_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z4
-- prerequisite flow-x0-z4
theorem period_second_flow_x0_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 4)))
      ((-16:ℝ)*(o.x t ^ 0 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 4)) = fun u => (-16:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 4) := by
    funext u
    exact (jet_flow_x0_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-16:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z4
-- end-independent-proof

-- independent-proof second-boundary-x0-z4
-- prerequisite boundary-x0-z4 flow-x0-z4
theorem period_second_boundary_x0_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 4)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 4)*((-16:ℝ)*((-16:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-16:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 4)) = fun u => ((-16:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 4) := by
    funext u
    exact (jet_boundary_x0_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-16:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z4
-- end-independent-proof

-- independent-proof second-flow-x1-z3
-- prerequisite flow-x1-z3
theorem period_second_flow_x1_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 3)))
      ((-10:ℝ)*(o.x t ^ 1 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 3)) = fun u => (-10:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 3) := by
    funext u
    exact (jet_flow_x1_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-10:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z3
-- end-independent-proof

-- independent-proof second-boundary-x1-z3
-- prerequisite boundary-x1-z3 flow-x1-z3
theorem period_second_boundary_x1_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 3)))
      (o.H t*(o.x t ^ 1 * o.z t ^ 3)*((-10:ℝ)*((-10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 3)) = fun u => ((-10:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 3) := by
    funext u
    exact (jet_boundary_x1_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x1_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-10:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x1_z3
-- end-independent-proof

-- independent-proof second-flow-x2-z2
-- prerequisite flow-x2-z2
theorem period_second_flow_x2_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 2)))
      ((-4:ℝ)*(o.x t ^ 2 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 2)) = fun u => (-4:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x2_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x2_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-4:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x2_z2
-- end-independent-proof

-- independent-proof second-boundary-x2-z2
-- prerequisite boundary-x2-z2 flow-x2-z2
theorem period_second_boundary_x2_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 2)))
      (o.H t*(o.x t ^ 2 * o.z t ^ 2)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 2)) = fun u => ((-4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 2) := by
    funext u
    exact (jet_boundary_x2_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x2_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-4:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x2_z2
-- end-independent-proof

-- independent-proof second-flow-x3-z1
-- prerequisite flow-x3-z1
theorem period_second_flow_x3_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 1)))
      ((2:ℝ)*(o.x t ^ 3 * o.z t ^ 1)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 1)) = fun u => (2:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x3_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x3_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (2:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x3_z1
-- end-independent-proof

-- independent-proof second-boundary-x3-z1
-- prerequisite boundary-x3-z1 flow-x3-z1
theorem period_second_boundary_x3_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 3 * o.z t ^ 1)*((2:ℝ)*((2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 1)) = fun u => ((2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x3_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x3_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (2:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x3_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z5
-- prerequisite flow-x0-z5
theorem period_second_flow_x0_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 5)))
      ((-20:ℝ)*(o.x t ^ 0 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-20:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 5)) = fun u => (-20:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 5) := by
    funext u
    exact (jet_flow_x0_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-20:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z5
-- end-independent-proof

-- independent-proof second-boundary-x0-z5
-- prerequisite boundary-x0-z5 flow-x0-z5
theorem period_second_boundary_x0_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 5)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 5)*((-20:ℝ)*((-20:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-20:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 5)) = fun u => ((-20:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 5) := by
    funext u
    exact (jet_boundary_x0_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-20:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z5
-- end-independent-proof

-- independent-proof second-flow-x1-z4
-- prerequisite flow-x1-z4
theorem period_second_flow_x1_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 4)))
      ((-14:ℝ)*(o.x t ^ 1 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-14:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 4)) = fun u => (-14:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 4) := by
    funext u
    exact (jet_flow_x1_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-14:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z4
-- end-independent-proof

-- independent-proof second-boundary-x1-z4
-- prerequisite boundary-x1-z4 flow-x1-z4
theorem period_second_boundary_x1_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 4)))
      (o.H t*(o.x t ^ 1 * o.z t ^ 4)*((-14:ℝ)*((-14:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-14:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 4)) = fun u => ((-14:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 4) := by
    funext u
    exact (jet_boundary_x1_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x1_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-14:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x1_z4
-- end-independent-proof

-- independent-proof second-flow-x2-z3
-- prerequisite flow-x2-z3
theorem period_second_flow_x2_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 3)))
      ((-8:ℝ)*(o.x t ^ 2 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 3)) = fun u => (-8:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 3) := by
    funext u
    exact (jet_flow_x2_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x2_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-8:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x2_z3
-- end-independent-proof

-- independent-proof second-boundary-x2-z3
-- prerequisite boundary-x2-z3 flow-x2-z3
theorem period_second_boundary_x2_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 3)))
      (o.H t*(o.x t ^ 2 * o.z t ^ 3)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 3)) = fun u => ((-8:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 3) := by
    funext u
    exact (jet_boundary_x2_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x2_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-8:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x2_z3
-- end-independent-proof

-- independent-proof second-flow-x3-z2
-- prerequisite flow-x3-z2
theorem period_second_flow_x3_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 2)))
      ((-2:ℝ)*(o.x t ^ 3 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 2)) = fun u => (-2:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x3_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x3_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-2:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x3_z2
-- end-independent-proof

-- independent-proof second-boundary-x3-z2
-- prerequisite boundary-x3-z2 flow-x3-z2
theorem period_second_boundary_x3_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 2)))
      (o.H t*(o.x t ^ 3 * o.z t ^ 2)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 2)) = fun u => ((-2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 2) := by
    funext u
    exact (jet_boundary_x3_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x3_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-2:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x3_z2
-- end-independent-proof

-- independent-proof second-flow-x4-z1
-- prerequisite flow-x4-z1
theorem period_second_flow_x4_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 1)))
      ((4:ℝ)*(o.x t ^ 4 * o.z t ^ 1)*((-o.x t+2*o.z t)+(4:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 1)) = fun u => (4:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x4_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x4_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (4:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x4_z1
-- end-independent-proof

-- independent-proof second-boundary-x4-z1
-- prerequisite boundary-x4-z1 flow-x4-z1
theorem period_second_boundary_x4_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 4 * o.z t ^ 1)*((4:ℝ)*((4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 1)) = fun u => ((4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x4_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x4_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (4:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x4_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z6
-- prerequisite flow-x0-z6
theorem period_second_flow_x0_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 6)))
      ((-24:ℝ)*(o.x t ^ 0 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-24:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 6)) = fun u => (-24:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 6) := by
    funext u
    exact (jet_flow_x0_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-24:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z6
-- end-independent-proof

-- independent-proof second-boundary-x0-z6
-- prerequisite boundary-x0-z6 flow-x0-z6
theorem period_second_boundary_x0_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 6)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 6)*((-24:ℝ)*((-24:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-24:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 6)) = fun u => ((-24:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 6) := by
    funext u
    exact (jet_boundary_x0_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-24:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z6
-- end-independent-proof

-- independent-proof second-flow-x1-z5
-- prerequisite flow-x1-z5
theorem period_second_flow_x1_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 5)))
      ((-18:ℝ)*(o.x t ^ 1 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-18:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 5)) = fun u => (-18:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 5) := by
    funext u
    exact (jet_flow_x1_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-18:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z5
-- end-independent-proof

-- independent-proof second-boundary-x1-z5
-- prerequisite boundary-x1-z5 flow-x1-z5
theorem period_second_boundary_x1_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 5)))
      (o.H t*(o.x t ^ 1 * o.z t ^ 5)*((-18:ℝ)*((-18:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-18:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 5)) = fun u => ((-18:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 5) := by
    funext u
    exact (jet_boundary_x1_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x1_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-18:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x1_z5
-- end-independent-proof

-- independent-proof second-flow-x2-z4
-- prerequisite flow-x2-z4
theorem period_second_flow_x2_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 4)))
      ((-12:ℝ)*(o.x t ^ 2 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 4)) = fun u => (-12:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 4) := by
    funext u
    exact (jet_flow_x2_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x2_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-12:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x2_z4
-- end-independent-proof

-- independent-proof second-boundary-x2-z4
-- prerequisite boundary-x2-z4 flow-x2-z4
theorem period_second_boundary_x2_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 4)))
      (o.H t*(o.x t ^ 2 * o.z t ^ 4)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 4)) = fun u => ((-12:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 4) := by
    funext u
    exact (jet_boundary_x2_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x2_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-12:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x2_z4
-- end-independent-proof

-- independent-proof second-flow-x3-z3
-- prerequisite flow-x3-z3
theorem period_second_flow_x3_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 3)))
      ((-6:ℝ)*(o.x t ^ 3 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 3)) = fun u => (-6:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 3) := by
    funext u
    exact (jet_flow_x3_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x3_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-6:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x3_z3
-- end-independent-proof

-- independent-proof second-boundary-x3-z3
-- prerequisite boundary-x3-z3 flow-x3-z3
theorem period_second_boundary_x3_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 3)))
      (o.H t*(o.x t ^ 3 * o.z t ^ 3)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 3)) = fun u => ((-6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 3) := by
    funext u
    exact (jet_boundary_x3_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x3_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-6:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x3_z3
-- end-independent-proof

-- independent-proof second-flow-x4-z2
-- prerequisite flow-x4-z2
theorem period_second_flow_x4_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 2)))
      ((0:ℝ)*(o.x t ^ 4 * o.z t ^ 2)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 2)) = fun u => (0:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x4_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x4_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (0:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x4_z2
-- end-independent-proof

-- independent-proof second-boundary-x4-z2
-- prerequisite boundary-x4-z2 flow-x4-z2
theorem period_second_boundary_x4_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 2)))
      (o.H t*(o.x t ^ 4 * o.z t ^ 2)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 2)) = fun u => ((0:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 2) := by
    funext u
    exact (jet_boundary_x4_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x4_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (0:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x4_z2
-- end-independent-proof

-- independent-proof second-flow-x5-z1
-- prerequisite flow-x5-z1
theorem period_second_flow_x5_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 1)))
      ((6:ℝ)*(o.x t ^ 5 * o.z t ^ 1)*((-o.x t+2*o.z t)+(6:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 1)) = fun u => (6:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x5_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x5_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (6:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x5_z1
-- end-independent-proof

-- independent-proof second-boundary-x5-z1
-- prerequisite boundary-x5-z1 flow-x5-z1
theorem period_second_boundary_x5_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 5 * o.z t ^ 1)*((6:ℝ)*((6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 1)) = fun u => ((6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 5 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x5_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x5_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (6:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x5_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z7
-- prerequisite flow-x0-z7
theorem period_second_flow_x0_z7 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 7)))
      ((-28:ℝ)*(o.x t ^ 0 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-28:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 7)) = fun u => (-28:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 7) := by
    funext u
    exact (jet_flow_x0_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-28:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z7
-- end-independent-proof

-- independent-proof second-boundary-x0-z7
-- prerequisite boundary-x0-z7 flow-x0-z7
theorem period_second_boundary_x0_z7 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 7)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 7)*((-28:ℝ)*((-28:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-28:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 7)) = fun u => ((-28:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 7) := by
    funext u
    exact (jet_boundary_x0_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-28:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z7
-- end-independent-proof

-- independent-proof second-flow-x1-z6
-- prerequisite flow-x1-z6
theorem period_second_flow_x1_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 6)))
      ((-22:ℝ)*(o.x t ^ 1 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-22:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 6)) = fun u => (-22:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 6) := by
    funext u
    exact (jet_flow_x1_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-22:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z6
-- end-independent-proof

-- independent-proof second-boundary-x1-z6
-- prerequisite boundary-x1-z6 flow-x1-z6
theorem period_second_boundary_x1_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 6)))
      (o.H t*(o.x t ^ 1 * o.z t ^ 6)*((-22:ℝ)*((-22:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-22:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 6)) = fun u => ((-22:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 6) := by
    funext u
    exact (jet_boundary_x1_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x1_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-22:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x1_z6
-- end-independent-proof

-- independent-proof second-flow-x2-z5
-- prerequisite flow-x2-z5
theorem period_second_flow_x2_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 5)))
      ((-16:ℝ)*(o.x t ^ 2 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 5)) = fun u => (-16:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 5) := by
    funext u
    exact (jet_flow_x2_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x2_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-16:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x2_z5
-- end-independent-proof

-- independent-proof second-boundary-x2-z5
-- prerequisite boundary-x2-z5 flow-x2-z5
theorem period_second_boundary_x2_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 5)))
      (o.H t*(o.x t ^ 2 * o.z t ^ 5)*((-16:ℝ)*((-16:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-16:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 5)) = fun u => ((-16:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 5) := by
    funext u
    exact (jet_boundary_x2_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x2_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-16:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x2_z5
-- end-independent-proof

-- independent-proof second-flow-x3-z4
-- prerequisite flow-x3-z4
theorem period_second_flow_x3_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 4)))
      ((-10:ℝ)*(o.x t ^ 3 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 4)) = fun u => (-10:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 4) := by
    funext u
    exact (jet_flow_x3_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x3_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-10:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x3_z4
-- end-independent-proof

-- independent-proof second-boundary-x3-z4
-- prerequisite boundary-x3-z4 flow-x3-z4
theorem period_second_boundary_x3_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 4)))
      (o.H t*(o.x t ^ 3 * o.z t ^ 4)*((-10:ℝ)*((-10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 4)) = fun u => ((-10:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 4) := by
    funext u
    exact (jet_boundary_x3_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x3_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-10:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x3_z4
-- end-independent-proof

-- independent-proof second-flow-x4-z3
-- prerequisite flow-x4-z3
theorem period_second_flow_x4_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 3)))
      ((-4:ℝ)*(o.x t ^ 4 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 3)) = fun u => (-4:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 3) := by
    funext u
    exact (jet_flow_x4_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x4_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-4:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x4_z3
-- end-independent-proof

-- independent-proof second-boundary-x4-z3
-- prerequisite boundary-x4-z3 flow-x4-z3
theorem period_second_boundary_x4_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 3)))
      (o.H t*(o.x t ^ 4 * o.z t ^ 3)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 3)) = fun u => ((-4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 3) := by
    funext u
    exact (jet_boundary_x4_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x4_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-4:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x4_z3
-- end-independent-proof

-- independent-proof second-flow-x5-z2
-- prerequisite flow-x5-z2
theorem period_second_flow_x5_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 2)))
      ((2:ℝ)*(o.x t ^ 5 * o.z t ^ 2)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 2)) = fun u => (2:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x5_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x5_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (2:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x5_z2
-- end-independent-proof

-- independent-proof second-boundary-x5-z2
-- prerequisite boundary-x5-z2 flow-x5-z2
theorem period_second_boundary_x5_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 2)))
      (o.H t*(o.x t ^ 5 * o.z t ^ 2)*((2:ℝ)*((2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 2)) = fun u => ((2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 5 * o.z u ^ 2) := by
    funext u
    exact (jet_boundary_x5_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x5_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (2:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x5_z2
-- end-independent-proof

-- independent-proof second-flow-x6-z1
-- prerequisite flow-x6-z1
theorem period_second_flow_x6_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 6 * o.z u ^ 1)))
      ((8:ℝ)*(o.x t ^ 6 * o.z t ^ 1)*((-o.x t+2*o.z t)+(8:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 6 * o.z u ^ 1)) = fun u => (8:ℝ)*o.H u*(o.x u ^ 6 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x6_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x6_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (8:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x6_z1
-- end-independent-proof

-- independent-proof second-boundary-x6-z1
-- prerequisite boundary-x6-z1 flow-x6-z1
theorem period_second_boundary_x6_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 6 * o.z t ^ 1)*((8:ℝ)*((8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 1)) = fun u => ((8:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 6 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x6_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x6_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (8:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x6_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z8
-- prerequisite flow-x0-z8
theorem period_second_flow_x0_z8 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 8)))
      ((-32:ℝ)*(o.x t ^ 0 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-32:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 8)) = fun u => (-32:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 8) := by
    funext u
    exact (jet_flow_x0_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-32:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z8
-- end-independent-proof

-- independent-proof second-boundary-x0-z8
-- prerequisite boundary-x0-z8 flow-x0-z8
theorem period_second_boundary_x0_z8 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 8)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 8)*((-32:ℝ)*((-32:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-32:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 8)) = fun u => ((-32:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 8) := by
    funext u
    exact (jet_boundary_x0_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-32:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z8
-- end-independent-proof

-- independent-proof second-flow-x1-z7
-- prerequisite flow-x1-z7
theorem period_second_flow_x1_z7 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 7)))
      ((-26:ℝ)*(o.x t ^ 1 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-26:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 7)) = fun u => (-26:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 7) := by
    funext u
    exact (jet_flow_x1_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-26:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z7
-- end-independent-proof

-- independent-proof second-boundary-x1-z7
-- prerequisite boundary-x1-z7 flow-x1-z7
theorem period_second_boundary_x1_z7 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 7)))
      (o.H t*(o.x t ^ 1 * o.z t ^ 7)*((-26:ℝ)*((-26:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-26:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 7)) = fun u => ((-26:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 7) := by
    funext u
    exact (jet_boundary_x1_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x1_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-26:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x1_z7
-- end-independent-proof

-- independent-proof second-flow-x2-z6
-- prerequisite flow-x2-z6
theorem period_second_flow_x2_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 6)))
      ((-20:ℝ)*(o.x t ^ 2 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-20:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 6)) = fun u => (-20:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 6) := by
    funext u
    exact (jet_flow_x2_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x2_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-20:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x2_z6
-- end-independent-proof

-- independent-proof second-boundary-x2-z6
-- prerequisite boundary-x2-z6 flow-x2-z6
theorem period_second_boundary_x2_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 6)))
      (o.H t*(o.x t ^ 2 * o.z t ^ 6)*((-20:ℝ)*((-20:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-20:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 6)) = fun u => ((-20:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 6) := by
    funext u
    exact (jet_boundary_x2_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x2_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-20:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x2_z6
-- end-independent-proof

-- independent-proof second-flow-x3-z5
-- prerequisite flow-x3-z5
theorem period_second_flow_x3_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 5)))
      ((-14:ℝ)*(o.x t ^ 3 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-14:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 5)) = fun u => (-14:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 5) := by
    funext u
    exact (jet_flow_x3_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x3_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-14:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x3_z5
-- end-independent-proof

-- independent-proof second-boundary-x3-z5
-- prerequisite boundary-x3-z5 flow-x3-z5
theorem period_second_boundary_x3_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 5)))
      (o.H t*(o.x t ^ 3 * o.z t ^ 5)*((-14:ℝ)*((-14:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-14:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 5)) = fun u => ((-14:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 5) := by
    funext u
    exact (jet_boundary_x3_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x3_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-14:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x3_z5
-- end-independent-proof

-- independent-proof second-flow-x4-z4
-- prerequisite flow-x4-z4
theorem period_second_flow_x4_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 4)))
      ((-8:ℝ)*(o.x t ^ 4 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 4)) = fun u => (-8:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 4) := by
    funext u
    exact (jet_flow_x4_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x4_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-8:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x4_z4
-- end-independent-proof

-- independent-proof second-boundary-x4-z4
-- prerequisite boundary-x4-z4 flow-x4-z4
theorem period_second_boundary_x4_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 4)))
      (o.H t*(o.x t ^ 4 * o.z t ^ 4)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 4)) = fun u => ((-8:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 4) := by
    funext u
    exact (jet_boundary_x4_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x4_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-8:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x4_z4
-- end-independent-proof

-- independent-proof second-flow-x5-z3
-- prerequisite flow-x5-z3
theorem period_second_flow_x5_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 3)))
      ((-2:ℝ)*(o.x t ^ 5 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 3)) = fun u => (-2:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 3) := by
    funext u
    exact (jet_flow_x5_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x5_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-2:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x5_z3
-- end-independent-proof

-- independent-proof second-boundary-x5-z3
-- prerequisite boundary-x5-z3 flow-x5-z3
theorem period_second_boundary_x5_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 3)))
      (o.H t*(o.x t ^ 5 * o.z t ^ 3)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 3)) = fun u => ((-2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 5 * o.z u ^ 3) := by
    funext u
    exact (jet_boundary_x5_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x5_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-2:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x5_z3
-- end-independent-proof

-- independent-proof second-flow-x6-z2
-- prerequisite flow-x6-z2
theorem period_second_flow_x6_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 6 * o.z u ^ 2)))
      ((4:ℝ)*(o.x t ^ 6 * o.z t ^ 2)*((-o.x t+2*o.z t)+(4:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 6 * o.z u ^ 2)) = fun u => (4:ℝ)*o.H u*(o.x u ^ 6 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x6_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x6_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (4:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x6_z2
-- end-independent-proof

-- independent-proof second-boundary-x6-z2
-- prerequisite boundary-x6-z2 flow-x6-z2
theorem period_second_boundary_x6_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 2)))
      (o.H t*(o.x t ^ 6 * o.z t ^ 2)*((4:ℝ)*((4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 2)) = fun u => ((4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 6 * o.z u ^ 2) := by
    funext u
    exact (jet_boundary_x6_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x6_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (4:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x6_z2
-- end-independent-proof

-- independent-proof second-flow-x7-z1
-- prerequisite flow-x7-z1
theorem period_second_flow_x7_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 7 * o.z u ^ 1)))
      ((10:ℝ)*(o.x t ^ 7 * o.z t ^ 1)*((-o.x t+2*o.z t)+(10:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 7 * o.z u ^ 1)) = fun u => (10:ℝ)*o.H u*(o.x u ^ 7 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x7_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x7_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (10:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x7_z1
-- end-independent-proof

-- independent-proof second-boundary-x7-z1
-- prerequisite boundary-x7-z1 flow-x7-z1
theorem period_second_boundary_x7_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 7 * o.z t ^ 1)*((10:ℝ)*((10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 1)) = fun u => ((10:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 7 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x7_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x7_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (10:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x7_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z9
-- prerequisite flow-x0-z9
theorem period_second_flow_x0_z9 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 9)))
      ((-36:ℝ)*(o.x t ^ 0 * o.z t ^ 9)*((-o.x t+2*o.z t)+(-36:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 9)) = fun u => (-36:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 9) := by
    funext u
    exact (jet_flow_x0_z9 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z9 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-36:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z9
-- end-independent-proof

-- independent-proof second-boundary-x0-z9
-- prerequisite boundary-x0-z9 flow-x0-z9
theorem period_second_boundary_x0_z9 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 9)))
      (o.H t*(o.x t ^ 0 * o.z t ^ 9)*((-36:ℝ)*((-36:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-36:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 9)) = fun u => ((-36:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 9) := by
    funext u
    exact (jet_boundary_x0_z9 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x0_z9 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-36:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x0_z9
-- end-independent-proof

-- independent-proof second-flow-x1-z8
-- prerequisite flow-x1-z8
theorem period_second_flow_x1_z8 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 8)))
      ((-30:ℝ)*(o.x t ^ 1 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-30:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 8)) = fun u => (-30:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 8) := by
    funext u
    exact (jet_flow_x1_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-30:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z8
-- end-independent-proof

-- independent-proof second-boundary-x1-z8
-- prerequisite boundary-x1-z8 flow-x1-z8
theorem period_second_boundary_x1_z8 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 8)))
      (o.H t*(o.x t ^ 1 * o.z t ^ 8)*((-30:ℝ)*((-30:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-30:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 8)) = fun u => ((-30:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 8) := by
    funext u
    exact (jet_boundary_x1_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x1_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-30:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x1_z8
-- end-independent-proof

-- independent-proof second-flow-x2-z7
-- prerequisite flow-x2-z7
theorem period_second_flow_x2_z7 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 7)))
      ((-24:ℝ)*(o.x t ^ 2 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-24:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 7)) = fun u => (-24:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 7) := by
    funext u
    exact (jet_flow_x2_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x2_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-24:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x2_z7
-- end-independent-proof

-- independent-proof second-boundary-x2-z7
-- prerequisite boundary-x2-z7 flow-x2-z7
theorem period_second_boundary_x2_z7 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 7)))
      (o.H t*(o.x t ^ 2 * o.z t ^ 7)*((-24:ℝ)*((-24:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-24:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 7)) = fun u => ((-24:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 7) := by
    funext u
    exact (jet_boundary_x2_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x2_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-24:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x2_z7
-- end-independent-proof

-- independent-proof second-flow-x3-z6
-- prerequisite flow-x3-z6
theorem period_second_flow_x3_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 6)))
      ((-18:ℝ)*(o.x t ^ 3 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-18:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 6)) = fun u => (-18:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 6) := by
    funext u
    exact (jet_flow_x3_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x3_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-18:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x3_z6
-- end-independent-proof

-- independent-proof second-boundary-x3-z6
-- prerequisite boundary-x3-z6 flow-x3-z6
theorem period_second_boundary_x3_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 6)))
      (o.H t*(o.x t ^ 3 * o.z t ^ 6)*((-18:ℝ)*((-18:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-18:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 6)) = fun u => ((-18:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 6) := by
    funext u
    exact (jet_boundary_x3_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x3_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-18:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x3_z6
-- end-independent-proof

-- independent-proof second-flow-x4-z5
-- prerequisite flow-x4-z5
theorem period_second_flow_x4_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 5)))
      ((-12:ℝ)*(o.x t ^ 4 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 5)) = fun u => (-12:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 5) := by
    funext u
    exact (jet_flow_x4_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x4_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-12:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x4_z5
-- end-independent-proof

-- independent-proof second-boundary-x4-z5
-- prerequisite boundary-x4-z5 flow-x4-z5
theorem period_second_boundary_x4_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 5)))
      (o.H t*(o.x t ^ 4 * o.z t ^ 5)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 5)) = fun u => ((-12:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 5) := by
    funext u
    exact (jet_boundary_x4_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x4_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-12:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x4_z5
-- end-independent-proof

-- independent-proof second-flow-x5-z4
-- prerequisite flow-x5-z4
theorem period_second_flow_x5_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 4)))
      ((-6:ℝ)*(o.x t ^ 5 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 4)) = fun u => (-6:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 4) := by
    funext u
    exact (jet_flow_x5_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x5_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-6:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x5_z4
-- end-independent-proof

-- independent-proof second-boundary-x5-z4
-- prerequisite boundary-x5-z4 flow-x5-z4
theorem period_second_boundary_x5_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 4)))
      (o.H t*(o.x t ^ 5 * o.z t ^ 4)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 4)) = fun u => ((-6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 5 * o.z u ^ 4) := by
    funext u
    exact (jet_boundary_x5_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x5_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (-6:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x5_z4
-- end-independent-proof

-- independent-proof second-flow-x6-z3
-- prerequisite flow-x6-z3
theorem period_second_flow_x6_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 6 * o.z u ^ 3)))
      ((0:ℝ)*(o.x t ^ 6 * o.z t ^ 3)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 6 * o.z u ^ 3)) = fun u => (0:ℝ)*o.H u*(o.x u ^ 6 * o.z u ^ 3) := by
    funext u
    exact (jet_flow_x6_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x6_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (0:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x6_z3
-- end-independent-proof

-- independent-proof second-boundary-x6-z3
-- prerequisite boundary-x6-z3 flow-x6-z3
theorem period_second_boundary_x6_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 3)))
      (o.H t*(o.x t ^ 6 * o.z t ^ 3)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 3)) = fun u => ((0:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 6 * o.z u ^ 3) := by
    funext u
    exact (jet_boundary_x6_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x6_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (0:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x6_z3
-- end-independent-proof

-- independent-proof second-flow-x7-z2
-- prerequisite flow-x7-z2
theorem period_second_flow_x7_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 7 * o.z u ^ 2)))
      ((6:ℝ)*(o.x t ^ 7 * o.z t ^ 2)*((-o.x t+2*o.z t)+(6:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 7 * o.z u ^ 2)) = fun u => (6:ℝ)*o.H u*(o.x u ^ 7 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x7_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x7_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (6:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x7_z2
-- end-independent-proof

-- independent-proof second-boundary-x7-z2
-- prerequisite boundary-x7-z2 flow-x7-z2
theorem period_second_boundary_x7_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 2)))
      (o.H t*(o.x t ^ 7 * o.z t ^ 2)*((6:ℝ)*((6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 2)) = fun u => ((6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 7 * o.z u ^ 2) := by
    funext u
    exact (jet_boundary_x7_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x7_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (6:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x7_z2
-- end-independent-proof

-- independent-proof second-flow-x8-z1
-- prerequisite flow-x8-z1
theorem period_second_flow_x8_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 8 * o.z u ^ 1)))
      ((12:ℝ)*(o.x t ^ 8 * o.z t ^ 1)*((-o.x t+2*o.z t)+(12:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 8 * o.z u ^ 1)) = fun u => (12:ℝ)*o.H u*(o.x u ^ 8 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x8_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x8_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (12:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x8_z1
-- end-independent-proof

-- independent-proof second-boundary-x8-z1
-- prerequisite boundary-x8-z1 flow-x8-z1
theorem period_second_boundary_x8_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 8 * o.z u ^ 1)))
      (o.H t*(o.x t ^ 8 * o.z t ^ 1)*((12:ℝ)*((12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := by
  have e : deriv (fun u => o.H u * (o.x u ^ 8 * o.z u ^ 1)) = fun u => ((12:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 8 * o.z u ^ 1) := by
    funext u
    exact (jet_boundary_x8_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  rw [e]
  have hm := jet_flow_x8_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  have h := (((((hasDerivAt_const t (1:ℝ)).sub (o.dx t)).sub (o.dz t)).const_mul (12:ℝ)).sub (o.dx t)).add ((o.dz t).const_mul 2)
  convert h.mul hm using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring) | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_boundary_x8_z1
-- end-independent-proof

-- independent-proof second-flow-x0-z10
-- prerequisite flow-x0-z10
theorem period_second_flow_x0_z10 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 10)))
      ((-40:ℝ)*(o.x t ^ 0 * o.z t ^ 10)*((-o.x t+2*o.z t)+(-40:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 10)) = fun u => (-40:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 10) := by
    funext u
    exact (jet_flow_x0_z10 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x0_z10 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-40:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x0_z10
-- end-independent-proof

-- independent-proof second-flow-x1-z9
-- prerequisite flow-x1-z9
theorem period_second_flow_x1_z9 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 9)))
      ((-34:ℝ)*(o.x t ^ 1 * o.z t ^ 9)*((-o.x t+2*o.z t)+(-34:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 9)) = fun u => (-34:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 9) := by
    funext u
    exact (jet_flow_x1_z9 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x1_z9 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-34:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x1_z9
-- end-independent-proof

-- independent-proof second-flow-x2-z8
-- prerequisite flow-x2-z8
theorem period_second_flow_x2_z8 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 8)))
      ((-28:ℝ)*(o.x t ^ 2 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-28:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 8)) = fun u => (-28:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 8) := by
    funext u
    exact (jet_flow_x2_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x2_z8 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-28:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x2_z8
-- end-independent-proof

-- independent-proof second-flow-x3-z7
-- prerequisite flow-x3-z7
theorem period_second_flow_x3_z7 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 7)))
      ((-22:ℝ)*(o.x t ^ 3 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-22:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 7)) = fun u => (-22:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 7) := by
    funext u
    exact (jet_flow_x3_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x3_z7 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-22:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x3_z7
-- end-independent-proof

-- independent-proof second-flow-x4-z6
-- prerequisite flow-x4-z6
theorem period_second_flow_x4_z6 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 6)))
      ((-16:ℝ)*(o.x t ^ 4 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 6)) = fun u => (-16:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 6) := by
    funext u
    exact (jet_flow_x4_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x4_z6 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-16:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x4_z6
-- end-independent-proof

-- independent-proof second-flow-x5-z5
-- prerequisite flow-x5-z5
theorem period_second_flow_x5_z5 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 5)))
      ((-10:ℝ)*(o.x t ^ 5 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 5)) = fun u => (-10:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 5) := by
    funext u
    exact (jet_flow_x5_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x5_z5 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-10:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x5_z5
-- end-independent-proof

-- independent-proof second-flow-x6-z4
-- prerequisite flow-x6-z4
theorem period_second_flow_x6_z4 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 6 * o.z u ^ 4)))
      ((-4:ℝ)*(o.x t ^ 6 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 6 * o.z u ^ 4)) = fun u => (-4:ℝ)*o.H u*(o.x u ^ 6 * o.z u ^ 4) := by
    funext u
    exact (jet_flow_x6_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x6_z4 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (-4:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x6_z4
-- end-independent-proof

-- independent-proof second-flow-x7-z3
-- prerequisite flow-x7-z3
theorem period_second_flow_x7_z3 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 7 * o.z u ^ 3)))
      ((2:ℝ)*(o.x t ^ 7 * o.z t ^ 3)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 7 * o.z u ^ 3)) = fun u => (2:ℝ)*o.H u*(o.x u ^ 7 * o.z u ^ 3) := by
    funext u
    exact (jet_flow_x7_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x7_z3 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (2:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x7_z3
-- end-independent-proof

-- independent-proof second-flow-x8-z2
-- prerequisite flow-x8-z2
theorem period_second_flow_x8_z2 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 8 * o.z u ^ 2)))
      ((8:ℝ)*(o.x t ^ 8 * o.z t ^ 2)*((-o.x t+2*o.z t)+(8:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 8 * o.z u ^ 2)) = fun u => (8:ℝ)*o.H u*(o.x u ^ 8 * o.z u ^ 2) := by
    funext u
    exact (jet_flow_x8_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x8_z2 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (8:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x8_z2
-- end-independent-proof

-- independent-proof second-flow-x9-z1
-- prerequisite flow-x9-z1
theorem period_second_flow_x9_z1 (o : Orbit) (t : ℝ) :
    HasDerivAt (deriv (fun u => (o.x u ^ 9 * o.z u ^ 1)))
      ((14:ℝ)*(o.x t ^ 9 * o.z t ^ 1)*((-o.x t+2*o.z t)+(14:ℝ)*(o.H t)^2)) t := by
  have e : deriv (fun u => (o.x u ^ 9 * o.z u ^ 1)) = fun u => (14:ℝ)*o.H u*(o.x u ^ 9 * o.z u ^ 1) := by
    funext u
    exact (jet_flow_x9_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  rw [e]
  have hm := jet_flow_x9_z1 o.x o.z t (o.H t) (o.dx t) (o.dz t)
  convert ((o.dH t).const_mul (14:ℝ)).mul hm using 1 <;> first | rfl | ring

#print axioms Manuscript15.PeriodicIntegralV4.period_second_flow_x9_z1
-- end-independent-proof

-- independent-proof tail-order-21
-- prerequisite none
theorem period_tail_order_21 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 1 * p 20 + p 2 * p 19 + p 3 * p 18 + p 4 * p 17 + p 5 * p 16 + p 6 * p 15 + p 7 * p 14 + p 8 * p 13 + p 9 * p 12 + p 10 * p 11 + p 11 * p 10 + p 12 * p 9 + p 13 * p 8 + p 14 * p 7 + p 15 * p 6 + p 16 * p 5 + p 17 * p 4 + p 18 * p 3 + p 19 * p 2 + p 20 * p 1| ≤ 20*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 1 20) (hp 2 19))) (hp 3 18))) (hp 4 17))) (hp 5 16))) (hp 6 15))) (hp 7 14))) (hp 8 13))) (hp 9 12))) (hp 10 11))) (hp 11 10))) (hp 12 9))) (hp 13 8))) (hp 14 7))) (hp 15 6))) (hp 16 5))) (hp 17 4))) (hp 18 3))) (hp 19 2))) (hp 20 1))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_21
-- end-independent-proof

-- independent-proof tail-order-22
-- prerequisite none
theorem period_tail_order_22 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 2 * p 20 + p 3 * p 19 + p 4 * p 18 + p 5 * p 17 + p 6 * p 16 + p 7 * p 15 + p 8 * p 14 + p 9 * p 13 + p 10 * p 12 + p 11 * p 11 + p 12 * p 10 + p 13 * p 9 + p 14 * p 8 + p 15 * p 7 + p 16 * p 6 + p 17 * p 5 + p 18 * p 4 + p 19 * p 3 + p 20 * p 2| ≤ 19*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 2 20) (hp 3 19))) (hp 4 18))) (hp 5 17))) (hp 6 16))) (hp 7 15))) (hp 8 14))) (hp 9 13))) (hp 10 12))) (hp 11 11))) (hp 12 10))) (hp 13 9))) (hp 14 8))) (hp 15 7))) (hp 16 6))) (hp 17 5))) (hp 18 4))) (hp 19 3))) (hp 20 2))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_22
-- end-independent-proof

-- independent-proof tail-order-23
-- prerequisite none
theorem period_tail_order_23 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 3 * p 20 + p 4 * p 19 + p 5 * p 18 + p 6 * p 17 + p 7 * p 16 + p 8 * p 15 + p 9 * p 14 + p 10 * p 13 + p 11 * p 12 + p 12 * p 11 + p 13 * p 10 + p 14 * p 9 + p 15 * p 8 + p 16 * p 7 + p 17 * p 6 + p 18 * p 5 + p 19 * p 4 + p 20 * p 3| ≤ 18*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 3 20) (hp 4 19))) (hp 5 18))) (hp 6 17))) (hp 7 16))) (hp 8 15))) (hp 9 14))) (hp 10 13))) (hp 11 12))) (hp 12 11))) (hp 13 10))) (hp 14 9))) (hp 15 8))) (hp 16 7))) (hp 17 6))) (hp 18 5))) (hp 19 4))) (hp 20 3))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_23
-- end-independent-proof

-- independent-proof tail-order-24
-- prerequisite none
theorem period_tail_order_24 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 4 * p 20 + p 5 * p 19 + p 6 * p 18 + p 7 * p 17 + p 8 * p 16 + p 9 * p 15 + p 10 * p 14 + p 11 * p 13 + p 12 * p 12 + p 13 * p 11 + p 14 * p 10 + p 15 * p 9 + p 16 * p 8 + p 17 * p 7 + p 18 * p 6 + p 19 * p 5 + p 20 * p 4| ≤ 17*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 4 20) (hp 5 19))) (hp 6 18))) (hp 7 17))) (hp 8 16))) (hp 9 15))) (hp 10 14))) (hp 11 13))) (hp 12 12))) (hp 13 11))) (hp 14 10))) (hp 15 9))) (hp 16 8))) (hp 17 7))) (hp 18 6))) (hp 19 5))) (hp 20 4))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_24
-- end-independent-proof

-- independent-proof tail-order-25
-- prerequisite none
theorem period_tail_order_25 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 5 * p 20 + p 6 * p 19 + p 7 * p 18 + p 8 * p 17 + p 9 * p 16 + p 10 * p 15 + p 11 * p 14 + p 12 * p 13 + p 13 * p 12 + p 14 * p 11 + p 15 * p 10 + p 16 * p 9 + p 17 * p 8 + p 18 * p 7 + p 19 * p 6 + p 20 * p 5| ≤ 16*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 5 20) (hp 6 19))) (hp 7 18))) (hp 8 17))) (hp 9 16))) (hp 10 15))) (hp 11 14))) (hp 12 13))) (hp 13 12))) (hp 14 11))) (hp 15 10))) (hp 16 9))) (hp 17 8))) (hp 18 7))) (hp 19 6))) (hp 20 5))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_25
-- end-independent-proof

-- independent-proof tail-order-26
-- prerequisite none
theorem period_tail_order_26 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 6 * p 20 + p 7 * p 19 + p 8 * p 18 + p 9 * p 17 + p 10 * p 16 + p 11 * p 15 + p 12 * p 14 + p 13 * p 13 + p 14 * p 12 + p 15 * p 11 + p 16 * p 10 + p 17 * p 9 + p 18 * p 8 + p 19 * p 7 + p 20 * p 6| ≤ 15*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 6 20) (hp 7 19))) (hp 8 18))) (hp 9 17))) (hp 10 16))) (hp 11 15))) (hp 12 14))) (hp 13 13))) (hp 14 12))) (hp 15 11))) (hp 16 10))) (hp 17 9))) (hp 18 8))) (hp 19 7))) (hp 20 6))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_26
-- end-independent-proof

-- independent-proof tail-order-27
-- prerequisite none
theorem period_tail_order_27 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 7 * p 20 + p 8 * p 19 + p 9 * p 18 + p 10 * p 17 + p 11 * p 16 + p 12 * p 15 + p 13 * p 14 + p 14 * p 13 + p 15 * p 12 + p 16 * p 11 + p 17 * p 10 + p 18 * p 9 + p 19 * p 8 + p 20 * p 7| ≤ 14*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 7 20) (hp 8 19))) (hp 9 18))) (hp 10 17))) (hp 11 16))) (hp 12 15))) (hp 13 14))) (hp 14 13))) (hp 15 12))) (hp 16 11))) (hp 17 10))) (hp 18 9))) (hp 19 8))) (hp 20 7))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_27
-- end-independent-proof

-- independent-proof tail-order-28
-- prerequisite none
theorem period_tail_order_28 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 8 * p 20 + p 9 * p 19 + p 10 * p 18 + p 11 * p 17 + p 12 * p 16 + p 13 * p 15 + p 14 * p 14 + p 15 * p 13 + p 16 * p 12 + p 17 * p 11 + p 18 * p 10 + p 19 * p 9 + p 20 * p 8| ≤ 13*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 8 20) (hp 9 19))) (hp 10 18))) (hp 11 17))) (hp 12 16))) (hp 13 15))) (hp 14 14))) (hp 15 13))) (hp 16 12))) (hp 17 11))) (hp 18 10))) (hp 19 9))) (hp 20 8))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_28
-- end-independent-proof

-- independent-proof tail-order-29
-- prerequisite none
theorem period_tail_order_29 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 9 * p 20 + p 10 * p 19 + p 11 * p 18 + p 12 * p 17 + p 13 * p 16 + p 14 * p 15 + p 15 * p 14 + p 16 * p 13 + p 17 * p 12 + p 18 * p 11 + p 19 * p 10 + p 20 * p 9| ≤ 12*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 9 20) (hp 10 19))) (hp 11 18))) (hp 12 17))) (hp 13 16))) (hp 14 15))) (hp 15 14))) (hp 16 13))) (hp 17 12))) (hp 18 11))) (hp 19 10))) (hp 20 9))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_29
-- end-independent-proof

-- independent-proof tail-order-30
-- prerequisite none
theorem period_tail_order_30 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 10 * p 20 + p 11 * p 19 + p 12 * p 18 + p 13 * p 17 + p 14 * p 16 + p 15 * p 15 + p 16 * p 14 + p 17 * p 13 + p 18 * p 12 + p 19 * p 11 + p 20 * p 10| ≤ 11*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 10 20) (hp 11 19))) (hp 12 18))) (hp 13 17))) (hp 14 16))) (hp 15 15))) (hp 16 14))) (hp 17 13))) (hp 18 12))) (hp 19 11))) (hp 20 10))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_30
-- end-independent-proof

-- independent-proof tail-order-31
-- prerequisite none
theorem period_tail_order_31 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 11 * p 20 + p 12 * p 19 + p 13 * p 18 + p 14 * p 17 + p 15 * p 16 + p 16 * p 15 + p 17 * p 14 + p 18 * p 13 + p 19 * p 12 + p 20 * p 11| ≤ 10*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 11 20) (hp 12 19))) (hp 13 18))) (hp 14 17))) (hp 15 16))) (hp 16 15))) (hp 17 14))) (hp 18 13))) (hp 19 12))) (hp 20 11))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_31
-- end-independent-proof

-- independent-proof tail-order-32
-- prerequisite none
theorem period_tail_order_32 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 12 * p 20 + p 13 * p 19 + p 14 * p 18 + p 15 * p 17 + p 16 * p 16 + p 17 * p 15 + p 18 * p 14 + p 19 * p 13 + p 20 * p 12| ≤ 9*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 12 20) (hp 13 19))) (hp 14 18))) (hp 15 17))) (hp 16 16))) (hp 17 15))) (hp 18 14))) (hp 19 13))) (hp 20 12))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_32
-- end-independent-proof

-- independent-proof tail-order-33
-- prerequisite none
theorem period_tail_order_33 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 13 * p 20 + p 14 * p 19 + p 15 * p 18 + p 16 * p 17 + p 17 * p 16 + p 18 * p 15 + p 19 * p 14 + p 20 * p 13| ≤ 8*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 13 20) (hp 14 19))) (hp 15 18))) (hp 16 17))) (hp 17 16))) (hp 18 15))) (hp 19 14))) (hp 20 13))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_33
-- end-independent-proof

-- independent-proof tail-order-34
-- prerequisite none
theorem period_tail_order_34 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 14 * p 20 + p 15 * p 19 + p 16 * p 18 + p 17 * p 17 + p 18 * p 16 + p 19 * p 15 + p 20 * p 14| ≤ 7*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 14 20) (hp 15 19))) (hp 16 18))) (hp 17 17))) (hp 18 16))) (hp 19 15))) (hp 20 14))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_34
-- end-independent-proof

-- independent-proof tail-order-35
-- prerequisite none
theorem period_tail_order_35 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 15 * p 20 + p 16 * p 19 + p 17 * p 18 + p 18 * p 17 + p 19 * p 16 + p 20 * p 15| ≤ 6*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 15 20) (hp 16 19))) (hp 17 18))) (hp 18 17))) (hp 19 16))) (hp 20 15))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_35
-- end-independent-proof

-- independent-proof tail-order-36
-- prerequisite none
theorem period_tail_order_36 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 16 * p 20 + p 17 * p 19 + p 18 * p 18 + p 19 * p 17 + p 20 * p 16| ≤ 5*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 16 20) (hp 17 19))) (hp 18 18))) (hp 19 17))) (hp 20 16))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_36
-- end-independent-proof

-- independent-proof tail-order-37
-- prerequisite none
theorem period_tail_order_37 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 17 * p 20 + p 18 * p 19 + p 19 * p 18 + p 20 * p 17| ≤ 4*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 17 20) (hp 18 19))) (hp 19 18))) (hp 20 17))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_37
-- end-independent-proof

-- independent-proof tail-order-38
-- prerequisite none
theorem period_tail_order_38 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 18 * p 20 + p 19 * p 19 + p 20 * p 18| ≤ 3*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hp 18 20) (hp 19 19))) (hp 20 18))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_38
-- end-independent-proof

-- independent-proof tail-order-39
-- prerequisite none
theorem period_tail_order_39 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 19 * p 20 + p 20 * p 19| ≤ 2*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans ((abs_add_le _ _).trans (add_le_add (hp 19 20) (hp 20 19))) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_39
-- end-independent-proof

-- independent-proof tail-order-40
-- prerequisite none
theorem period_tail_order_40 (p : ℕ → ℝ) (B : ℝ) (h : ∀ i, |p i| ≤ B) :
    |p 20 * p 20| ≤ 1*B^2 := by
  have hp (i j : ℕ) : |p i*p j| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  exact le_trans (hp 20 20) (by apply le_of_eq; ring)

#print axioms Manuscript15.PeriodicIntegralV4.period_tail_order_40
-- end-independent-proof

-- independent-proof static-defect-1
-- prerequisite none
theorem period_static_defect_1 (t : ℝ) :
    (1 - (5/2)*t^1)^2 - (1-5*t) =
      t^2*((25/4)*t^0) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_1
-- end-independent-proof

-- independent-proof static-defect-2
-- prerequisite none
theorem period_static_defect_2 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2)^2 - (1-5*t) =
      t^3*((125/8)*t^0 + (625/64)*t^1) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_2
-- end-independent-proof

-- independent-proof static-defect-3
-- prerequisite none
theorem period_static_defect_3 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3)^2 - (1-5*t) =
      t^4*((3125/64)*t^0 + (3125/64)*t^1 + (15625/256)*t^2) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_3
-- end-independent-proof

-- independent-proof static-defect-4
-- prerequisite none
theorem period_static_defect_4 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4)^2 - (1-5*t) =
      t^5*((21875/128)*t^0 + (109375/512)*t^1 + (390625/1024)*t^2 + (9765625/16384)*t^3) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_4
-- end-independent-proof

-- independent-proof static-defect-5
-- prerequisite none
theorem period_static_defect_5 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5)^2 - (1-5*t) =
      t^6*((328125/512)*t^0 + (234375/256)*t^1 + (31640625/16384)*t^2 + (68359375/16384)*t^3 + (478515625/65536)*t^4) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_5
-- end-independent-proof

-- independent-proof static-defect-6
-- prerequisite none
theorem period_static_defect_6 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6)^2 - (1-5*t) =
      t^7*((2578125/1024)*t^0 + (64453125/16384)*t^1 + (150390625/16384)*t^2 + (751953125/32768)*t^3 + (7177734375/131072)*t^4 + (107666015625/1048576)*t^5) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_6
-- end-independent-proof

-- independent-proof static-defect-7
-- prerequisite none
theorem period_static_defect_7 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6 - (2578125/2048)*t^7)^2 - (1-5*t) =
      t^8*((167578125/16384)*t^0 + (279296875/16384)*t^1 + (1396484375/32768)*t^2 + (1904296875/16384)*t^3 + (333251953125/1048576)*t^4 + (845947265625/1048576)*t^5 + (6646728515625/4194304)*t^6) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_7
-- end-independent-proof

-- independent-proof static-defect-8
-- prerequisite none
theorem period_static_defect_8 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6 - (2578125/2048)*t^7 - (167578125/32768)*t^8)^2 - (1-5*t) =
      t^9*((1396484375/32768)*t^0 + (9775390625/131072)*t^1 + (51416015625/262144)*t^2 + (1190185546875/2097152)*t^3 + (7049560546875/4194304)*t^4 + (81573486328125/16777216)*t^5 + (432037353515625/33554432)*t^6 + (28082427978515625/1073741824)*t^7) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_8
-- end-independent-proof

-- independent-proof static-defect-9
-- prerequisite none
theorem period_static_defect_9 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6 - (2578125/2048)*t^7 - (167578125/32768)*t^8 - (1396484375/65536)*t^9)^2 - (1-5*t) =
      t^10*((23740234375/131072)*t^0 + (10791015625/32768)*t^1 + (1888427734375/2097152)*t^2 + (5706787109375/2097152)*t^3 + (142669677734375/16777216)*t^4 + (222564697265625/8388608)*t^5 + (85687408447265625/1073741824)*t^6 + (234020233154296875/1073741824)*t^7 + (1950168609619140625/4294967296)*t^8) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_9
-- end-independent-proof

-- independent-proof static-defect-10
-- prerequisite none
theorem period_static_defect_10 (t : ℝ) :
    (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6 - (2578125/2048)*t^7 - (167578125/32768)*t^8 - (1396484375/65536)*t^9 - (23740234375/262144)*t^10)^2 - (1-5*t) =
      t^11*((205029296875/262144)*t^0 + (3075439453125/2097152)*t^1 + (4337158203125/1048576)*t^2 + (108428955078125/8388608)*t^3 + (1409576416015625/33554432)*t^4 + (148005523681640625/1073741824)*t^5 + (478841400146484375/1073741824)*t^6 + (1482128143310546875/1073741824)*t^7 + (33152866363525390625/8589934592)*t^8 + (563598728179931640625/68719476736)*t^9) := by
  ring

#print axioms Manuscript15.PeriodicIntegralV4.period_static_defect_10
-- end-independent-proof

end Manuscript15.PeriodicIntegralV4
