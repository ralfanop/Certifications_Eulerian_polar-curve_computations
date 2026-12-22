import Manuscript15.PeriodicIntegralV4
open MeasureTheory Manuscript15.PeriodicIntegralV4
set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
namespace Manuscript15.OrbitClosureV4

-- independent-proof closed-integral-flow-x0-z1
-- prerequisite integral-flow-x0-z1
theorem m15_closed_integral_flow_x0_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-4:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z1
-- prerequisite integral-boundary-x0-z1
theorem m15_closed_integral_boundary_x0_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z2
-- prerequisite integral-flow-x0-z2
theorem m15_closed_integral_flow_x0_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-8:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z2
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z2
-- prerequisite integral-boundary-x0-z2
theorem m15_closed_integral_boundary_x0_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z1
-- prerequisite integral-flow-x1-z1
theorem m15_closed_integral_flow_x1_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-2:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x1-z1
-- prerequisite integral-boundary-x1-z1
theorem m15_closed_integral_boundary_x1_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x1_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x1_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z3
-- prerequisite integral-flow-x0-z3
theorem m15_closed_integral_flow_x0_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-12:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z3
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z3
-- prerequisite integral-boundary-x0-z3
theorem m15_closed_integral_boundary_x0_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z3
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z2
-- prerequisite integral-flow-x1-z2
theorem m15_closed_integral_flow_x1_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-6:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z2
-- end-independent-proof

-- independent-proof closed-integral-boundary-x1-z2
-- prerequisite integral-boundary-x1-z2
theorem m15_closed_integral_boundary_x1_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x1_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x1_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x2-z1
-- prerequisite integral-flow-x2-z1
theorem m15_closed_integral_flow_x2_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((0:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x2_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x2_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x2-z1
-- prerequisite integral-boundary-x2-z1
theorem m15_closed_integral_boundary_x2_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x2_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x2_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z4
-- prerequisite integral-flow-x0-z4
theorem m15_closed_integral_flow_x0_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-16:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z4
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z4
-- prerequisite integral-boundary-x0-z4
theorem m15_closed_integral_boundary_x0_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z4
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z3
-- prerequisite integral-flow-x1-z3
theorem m15_closed_integral_flow_x1_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-10:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z3
-- end-independent-proof

-- independent-proof closed-integral-boundary-x1-z3
-- prerequisite integral-boundary-x1-z3
theorem m15_closed_integral_boundary_x1_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x1_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x1_z3
-- end-independent-proof

-- independent-proof closed-integral-flow-x2-z2
-- prerequisite integral-flow-x2-z2
theorem m15_closed_integral_flow_x2_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-4:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x2_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x2_z2
-- end-independent-proof

-- independent-proof closed-integral-boundary-x2-z2
-- prerequisite integral-boundary-x2-z2
theorem m15_closed_integral_boundary_x2_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x2_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x2_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x3-z1
-- prerequisite integral-flow-x3-z1
theorem m15_closed_integral_flow_x3_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((2:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x3_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x3_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x3-z1
-- prerequisite integral-boundary-x3-z1
theorem m15_closed_integral_boundary_x3_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x3_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x3_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z5
-- prerequisite integral-flow-x0-z5
theorem m15_closed_integral_flow_x0_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-20:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z5
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z5
-- prerequisite integral-boundary-x0-z5
theorem m15_closed_integral_boundary_x0_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z5
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z4
-- prerequisite integral-flow-x1-z4
theorem m15_closed_integral_flow_x1_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-14:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z4
-- end-independent-proof

-- independent-proof closed-integral-boundary-x1-z4
-- prerequisite integral-boundary-x1-z4
theorem m15_closed_integral_boundary_x1_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x1_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x1_z4
-- end-independent-proof

-- independent-proof closed-integral-flow-x2-z3
-- prerequisite integral-flow-x2-z3
theorem m15_closed_integral_flow_x2_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-8:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x2_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x2_z3
-- end-independent-proof

-- independent-proof closed-integral-boundary-x2-z3
-- prerequisite integral-boundary-x2-z3
theorem m15_closed_integral_boundary_x2_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x2_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x2_z3
-- end-independent-proof

-- independent-proof closed-integral-flow-x3-z2
-- prerequisite integral-flow-x3-z2
theorem m15_closed_integral_flow_x3_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-2:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x3_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x3_z2
-- end-independent-proof

-- independent-proof closed-integral-boundary-x3-z2
-- prerequisite integral-boundary-x3-z2
theorem m15_closed_integral_boundary_x3_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x3_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x3_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x4-z1
-- prerequisite integral-flow-x4-z1
theorem m15_closed_integral_flow_x4_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((4:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x4_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x4_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x4-z1
-- prerequisite integral-boundary-x4-z1
theorem m15_closed_integral_boundary_x4_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x4_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x4_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z6
-- prerequisite integral-flow-x0-z6
theorem m15_closed_integral_flow_x0_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-24:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z6
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z6
-- prerequisite integral-boundary-x0-z6
theorem m15_closed_integral_boundary_x0_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z6
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z5
-- prerequisite integral-flow-x1-z5
theorem m15_closed_integral_flow_x1_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-18:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z5
-- end-independent-proof

-- independent-proof closed-integral-boundary-x1-z5
-- prerequisite integral-boundary-x1-z5
theorem m15_closed_integral_boundary_x1_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x1_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x1_z5
-- end-independent-proof

-- independent-proof closed-integral-flow-x2-z4
-- prerequisite integral-flow-x2-z4
theorem m15_closed_integral_flow_x2_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-12:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x2_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x2_z4
-- end-independent-proof

-- independent-proof closed-integral-boundary-x2-z4
-- prerequisite integral-boundary-x2-z4
theorem m15_closed_integral_boundary_x2_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x2_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x2_z4
-- end-independent-proof

-- independent-proof closed-integral-flow-x3-z3
-- prerequisite integral-flow-x3-z3
theorem m15_closed_integral_flow_x3_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-6:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x3_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x3_z3
-- end-independent-proof

-- independent-proof closed-integral-boundary-x3-z3
-- prerequisite integral-boundary-x3-z3
theorem m15_closed_integral_boundary_x3_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x3_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x3_z3
-- end-independent-proof

-- independent-proof closed-integral-flow-x4-z2
-- prerequisite integral-flow-x4-z2
theorem m15_closed_integral_flow_x4_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((0:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x4_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x4_z2
-- end-independent-proof

-- independent-proof closed-integral-boundary-x4-z2
-- prerequisite integral-boundary-x4-z2
theorem m15_closed_integral_boundary_x4_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x4_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x4_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x5-z1
-- prerequisite integral-flow-x5-z1
theorem m15_closed_integral_flow_x5_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((6:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x5_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x5_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x5-z1
-- prerequisite integral-boundary-x5-z1
theorem m15_closed_integral_boundary_x5_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x5_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x5_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z7
-- prerequisite integral-flow-x0-z7
theorem m15_closed_integral_flow_x0_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-28:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 7))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z7 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z7
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z7
-- prerequisite integral-boundary-x0-z7
theorem m15_closed_integral_boundary_x0_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-28:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 7))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z7 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z7
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z6
-- prerequisite integral-flow-x1-z6
theorem m15_closed_integral_flow_x1_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-22:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z6
-- end-independent-proof

-- independent-proof closed-integral-boundary-x1-z6
-- prerequisite integral-boundary-x1-z6
theorem m15_closed_integral_boundary_x1_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-22:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x1_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x1_z6
-- end-independent-proof

-- independent-proof closed-integral-flow-x2-z5
-- prerequisite integral-flow-x2-z5
theorem m15_closed_integral_flow_x2_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-16:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x2_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x2_z5
-- end-independent-proof

-- independent-proof closed-integral-boundary-x2-z5
-- prerequisite integral-boundary-x2-z5
theorem m15_closed_integral_boundary_x2_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-16:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x2_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x2_z5
-- end-independent-proof

-- independent-proof closed-integral-flow-x3-z4
-- prerequisite integral-flow-x3-z4
theorem m15_closed_integral_flow_x3_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-10:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x3_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x3_z4
-- end-independent-proof

-- independent-proof closed-integral-boundary-x3-z4
-- prerequisite integral-boundary-x3-z4
theorem m15_closed_integral_boundary_x3_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x3_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x3_z4
-- end-independent-proof

-- independent-proof closed-integral-flow-x4-z3
-- prerequisite integral-flow-x4-z3
theorem m15_closed_integral_flow_x4_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-4:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x4_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x4_z3
-- end-independent-proof

-- independent-proof closed-integral-boundary-x4-z3
-- prerequisite integral-boundary-x4-z3
theorem m15_closed_integral_boundary_x4_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x4_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x4_z3
-- end-independent-proof

-- independent-proof closed-integral-flow-x5-z2
-- prerequisite integral-flow-x5-z2
theorem m15_closed_integral_flow_x5_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((2:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x5_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x5_z2
-- end-independent-proof

-- independent-proof closed-integral-boundary-x5-z2
-- prerequisite integral-boundary-x5-z2
theorem m15_closed_integral_boundary_x5_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x5_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x5_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x6-z1
-- prerequisite integral-flow-x6-z1
theorem m15_closed_integral_flow_x6_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((8:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x6_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x6_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x6-z1
-- prerequisite integral-boundary-x6-z1
theorem m15_closed_integral_boundary_x6_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x6_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x6_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z8
-- prerequisite integral-flow-x0-z8
theorem m15_closed_integral_flow_x0_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-32:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 8))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z8 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z8
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z8
-- prerequisite integral-boundary-x0-z8
theorem m15_closed_integral_boundary_x0_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-32:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 8))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z8 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z8
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z7
-- prerequisite integral-flow-x1-z7
theorem m15_closed_integral_flow_x1_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-26:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 7))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z7 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z7
-- end-independent-proof

-- independent-proof closed-integral-boundary-x1-z7
-- prerequisite integral-boundary-x1-z7
theorem m15_closed_integral_boundary_x1_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-26:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 7))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x1_z7 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x1_z7
-- end-independent-proof

-- independent-proof closed-integral-flow-x2-z6
-- prerequisite integral-flow-x2-z6
theorem m15_closed_integral_flow_x2_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-20:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x2_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x2_z6
-- end-independent-proof

-- independent-proof closed-integral-boundary-x2-z6
-- prerequisite integral-boundary-x2-z6
theorem m15_closed_integral_boundary_x2_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-20:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x2_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x2_z6
-- end-independent-proof

-- independent-proof closed-integral-flow-x3-z5
-- prerequisite integral-flow-x3-z5
theorem m15_closed_integral_flow_x3_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-14:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x3_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x3_z5
-- end-independent-proof

-- independent-proof closed-integral-boundary-x3-z5
-- prerequisite integral-boundary-x3-z5
theorem m15_closed_integral_boundary_x3_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-14:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x3_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x3_z5
-- end-independent-proof

-- independent-proof closed-integral-flow-x4-z4
-- prerequisite integral-flow-x4-z4
theorem m15_closed_integral_flow_x4_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-8:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x4_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x4_z4
-- end-independent-proof

-- independent-proof closed-integral-boundary-x4-z4
-- prerequisite integral-boundary-x4-z4
theorem m15_closed_integral_boundary_x4_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-8:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x4_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x4_z4
-- end-independent-proof

-- independent-proof closed-integral-flow-x5-z3
-- prerequisite integral-flow-x5-z3
theorem m15_closed_integral_flow_x5_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-2:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x5_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x5_z3
-- end-independent-proof

-- independent-proof closed-integral-boundary-x5-z3
-- prerequisite integral-boundary-x5-z3
theorem m15_closed_integral_boundary_x5_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-2:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x5_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x5_z3
-- end-independent-proof

-- independent-proof closed-integral-flow-x6-z2
-- prerequisite integral-flow-x6-z2
theorem m15_closed_integral_flow_x6_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x6_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x6_z2
-- end-independent-proof

-- independent-proof closed-integral-boundary-x6-z2
-- prerequisite integral-boundary-x6-z2
theorem m15_closed_integral_boundary_x6_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((4:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x6_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x6_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x7-z1
-- prerequisite integral-flow-x7-z1
theorem m15_closed_integral_flow_x7_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((10:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x7_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x7_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x7-z1
-- prerequisite integral-boundary-x7-z1
theorem m15_closed_integral_boundary_x7_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((10:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x7_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x7_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z9
-- prerequisite integral-flow-x0-z9
theorem m15_closed_integral_flow_x0_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-36:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 9))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z9 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z9
-- end-independent-proof

-- independent-proof closed-integral-boundary-x0-z9
-- prerequisite integral-boundary-x0-z9
theorem m15_closed_integral_boundary_x0_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-36:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 0 * o.z t ^ 9))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x0_z9 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x0_z9
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z8
-- prerequisite integral-flow-x1-z8
theorem m15_closed_integral_flow_x1_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-30:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 8))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z8 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z8
-- end-independent-proof

-- independent-proof closed-integral-boundary-x1-z8
-- prerequisite integral-boundary-x1-z8
theorem m15_closed_integral_boundary_x1_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-30:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 1 * o.z t ^ 8))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x1_z8 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x1_z8
-- end-independent-proof

-- independent-proof closed-integral-flow-x2-z7
-- prerequisite integral-flow-x2-z7
theorem m15_closed_integral_flow_x2_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-24:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 7))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x2_z7 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x2_z7
-- end-independent-proof

-- independent-proof closed-integral-boundary-x2-z7
-- prerequisite integral-boundary-x2-z7
theorem m15_closed_integral_boundary_x2_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-24:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 2 * o.z t ^ 7))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x2_z7 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x2_z7
-- end-independent-proof

-- independent-proof closed-integral-flow-x3-z6
-- prerequisite integral-flow-x3-z6
theorem m15_closed_integral_flow_x3_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-18:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x3_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x3_z6
-- end-independent-proof

-- independent-proof closed-integral-boundary-x3-z6
-- prerequisite integral-boundary-x3-z6
theorem m15_closed_integral_boundary_x3_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-18:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 3 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x3_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x3_z6
-- end-independent-proof

-- independent-proof closed-integral-flow-x4-z5
-- prerequisite integral-flow-x4-z5
theorem m15_closed_integral_flow_x4_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-12:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x4_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x4_z5
-- end-independent-proof

-- independent-proof closed-integral-boundary-x4-z5
-- prerequisite integral-boundary-x4-z5
theorem m15_closed_integral_boundary_x4_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 4 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x4_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x4_z5
-- end-independent-proof

-- independent-proof closed-integral-flow-x5-z4
-- prerequisite integral-flow-x5-z4
theorem m15_closed_integral_flow_x5_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-6:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x5_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x5_z4
-- end-independent-proof

-- independent-proof closed-integral-boundary-x5-z4
-- prerequisite integral-boundary-x5-z4
theorem m15_closed_integral_boundary_x5_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((-6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 5 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x5_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x5_z4
-- end-independent-proof

-- independent-proof closed-integral-flow-x6-z3
-- prerequisite integral-flow-x6-z3
theorem m15_closed_integral_flow_x6_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((0:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x6_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x6_z3
-- end-independent-proof

-- independent-proof closed-integral-boundary-x6-z3
-- prerequisite integral-boundary-x6-z3
theorem m15_closed_integral_boundary_x6_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((0:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 6 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x6_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x6_z3
-- end-independent-proof

-- independent-proof closed-integral-flow-x7-z2
-- prerequisite integral-flow-x7-z2
theorem m15_closed_integral_flow_x7_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((6:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x7_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x7_z2
-- end-independent-proof

-- independent-proof closed-integral-boundary-x7-z2
-- prerequisite integral-boundary-x7-z2
theorem m15_closed_integral_boundary_x7_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((6:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 7 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x7_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x7_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x8-z1
-- prerequisite integral-flow-x8-z1
theorem m15_closed_integral_flow_x8_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((12:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x8_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x8_z1
-- end-independent-proof

-- independent-proof closed-integral-boundary-x8-z1
-- prerequisite integral-boundary-x8-z1
theorem m15_closed_integral_boundary_x8_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((((12:ℝ)*(1-o.x t-o.z t))-o.x t+2*o.z t)*(o.x t ^ 8 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_boundary_x8_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_boundary_x8_z1
-- end-independent-proof

-- independent-proof closed-integral-flow-x0-z10
-- prerequisite integral-flow-x0-z10
theorem m15_closed_integral_flow_x0_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-40:ℝ)*o.H t*(o.x t ^ 0 * o.z t ^ 10))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x0_z10 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x0_z10
-- end-independent-proof

-- independent-proof closed-integral-flow-x1-z9
-- prerequisite integral-flow-x1-z9
theorem m15_closed_integral_flow_x1_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-34:ℝ)*o.H t*(o.x t ^ 1 * o.z t ^ 9))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x1_z9 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x1_z9
-- end-independent-proof

-- independent-proof closed-integral-flow-x2-z8
-- prerequisite integral-flow-x2-z8
theorem m15_closed_integral_flow_x2_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-28:ℝ)*o.H t*(o.x t ^ 2 * o.z t ^ 8))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x2_z8 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x2_z8
-- end-independent-proof

-- independent-proof closed-integral-flow-x3-z7
-- prerequisite integral-flow-x3-z7
theorem m15_closed_integral_flow_x3_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-22:ℝ)*o.H t*(o.x t ^ 3 * o.z t ^ 7))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x3_z7 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x3_z7
-- end-independent-proof

-- independent-proof closed-integral-flow-x4-z6
-- prerequisite integral-flow-x4-z6
theorem m15_closed_integral_flow_x4_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-16:ℝ)*o.H t*(o.x t ^ 4 * o.z t ^ 6))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x4_z6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x4_z6
-- end-independent-proof

-- independent-proof closed-integral-flow-x5-z5
-- prerequisite integral-flow-x5-z5
theorem m15_closed_integral_flow_x5_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-10:ℝ)*o.H t*(o.x t ^ 5 * o.z t ^ 5))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x5_z5 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x5_z5
-- end-independent-proof

-- independent-proof closed-integral-flow-x6-z4
-- prerequisite integral-flow-x6-z4
theorem m15_closed_integral_flow_x6_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((-4:ℝ)*o.H t*(o.x t ^ 6 * o.z t ^ 4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x6_z4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x6_z4
-- end-independent-proof

-- independent-proof closed-integral-flow-x7-z3
-- prerequisite integral-flow-x7-z3
theorem m15_closed_integral_flow_x7_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((2:ℝ)*o.H t*(o.x t ^ 7 * o.z t ^ 3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x7_z3 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x7_z3
-- end-independent-proof

-- independent-proof closed-integral-flow-x8-z2
-- prerequisite integral-flow-x8-z2
theorem m15_closed_integral_flow_x8_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((8:ℝ)*o.H t*(o.x t ^ 8 * o.z t ^ 2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x8_z2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x8_z2
-- end-independent-proof

-- independent-proof closed-integral-flow-x9-z1
-- prerequisite integral-flow-x9-z1
theorem m15_closed_integral_flow_x9_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, ((14:ℝ)*o.H t*(o.x t ^ 9 * o.z t ^ 1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_flow_x9_z1 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_flow_x9_z1
-- end-independent-proof

-- independent-proof closed-integral-primitive-p2
-- prerequisite integral-primitive-p2
theorem m15_closed_integral_primitive_p2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((-15)*o.z t ^1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p2 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p2
-- end-independent-proof

-- independent-proof closed-integral-primitive-p4
-- prerequisite integral-primitive-p4
theorem m15_closed_integral_primitive_p4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((135/2)*o.x t ^1*o.z t ^1 + (459)*o.z t ^2 + (-204)*o.z t ^1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p4 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p4
-- end-independent-proof

-- independent-proof closed-integral-primitive-p6
-- prerequisite integral-primitive-p6
theorem m15_closed_integral_primitive_p6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((1107/2)*o.x t ^1*o.z t ^1 + (-9045/2)*o.x t ^1*o.z t ^2 + (9774)*o.z t ^2 + (-10800)*o.z t ^3 + (-1392)*o.z t ^1))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p6 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p6
-- end-independent-proof

-- independent-proof closed-integral-primitive-p8
-- prerequisite integral-primitive-p8
theorem m15_closed_integral_primitive_p8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((6723/2)*o.x t ^1*o.z t ^1 + (-179199/2)*o.x t ^1*o.z t ^2 + (121824)*o.z t ^2 + (-358371)*o.z t ^3 + (-7872)*o.z t ^1 + (181440)*o.x t ^1*o.z t ^3 + (268299)*o.z t ^4 + (20925/2)*o.x t ^2*o.z t ^2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p8 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p8
-- end-independent-proof

-- independent-proof closed-integral-primitive-p10
-- prerequisite integral-primitive-p10
theorem m15_closed_integral_primitive_p10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((36099/2)*o.x t ^1*o.z t ^1 + (-2541699/2)*o.x t ^1*o.z t ^2 + (1322784)*o.z t ^2 + (-8284356)*o.z t ^3 + (-40704)*o.z t ^1 + (7714845)*o.x t ^1*o.z t ^3 + (16304976)*o.z t ^4 + (-18373635/2)*o.x t ^1*o.z t ^4 + (-9734175)*o.z t ^5 + (1078515/4)*o.x t ^2*o.z t ^2 + (-3079215/2)*o.x t ^2*o.z t ^3 + (-70875/8)*o.x t ^3*o.z t ^2))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p10 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p10
-- end-independent-proof

-- independent-proof closed-integral-primitive-p12
-- prerequisite integral-primitive-p12
theorem m15_closed_integral_primitive_p12 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((181251/2)*o.x t ^1*o.z t ^1 + (-34732935/2)*o.x t ^1*o.z t ^2 + (14964480)*o.z t ^2 + (-207084384)*o.z t ^3 + (-199680)*o.z t ^1 + (554941935/2)*o.x t ^1*o.z t ^3 + (886748310)*o.z t ^4 + (-978983901)*o.x t ^1*o.z t ^4 + (-1408223475)*o.z t ^5 + (879994125)*o.x t ^1*o.z t ^5 + (732953124)*o.z t ^6 + (5065821)*o.x t ^2*o.z t ^2 + (-214406595/2)*o.x t ^2*o.z t ^3 + (1003729725/4)*o.x t ^2*o.z t ^4 + (-1204875/4)*o.x t ^3*o.z t ^2 + (89517555/8)*o.x t ^3*o.z t ^3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p12 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p12
-- end-independent-proof

-- independent-proof closed-integral-primitive-p14
-- prerequisite integral-primitive-p14
theorem m15_closed_integral_primitive_p14 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((872451/2)*o.x t ^1*o.z t ^1 + (-501167115/2)*o.x t ^1*o.z t ^2 + (190895616)*o.z t ^2 + (-6226042752)*o.z t ^3 + (-946176)*o.z t ^1 + (10462919040)*o.x t ^1*o.z t ^3 + (54211024656)*o.z t ^4 + (-171854278155/2)*o.x t ^1*o.z t ^4 + (-175307900265)*o.z t ^5 + (423420295779/2)*o.x t ^1*o.z t ^5 + (231374285136)*o.z t ^6 + (-304875069345/2)*o.x t ^1*o.z t ^6 + (-105708494340)*o.z t ^7 + (348979077/4)*o.x t ^2*o.z t ^2 + (-11250556317/2)*o.x t ^2*o.z t ^3 + (41791112055)*o.x t ^2*o.z t ^4 + (-60759967860)*o.x t ^2*o.z t ^5 + (-54077625/8)*o.x t ^3*o.z t ^2 + (8485272045/8)*o.x t ^3*o.z t ^3 + (-48561028875/8)*o.x t ^3*o.z t ^4 + (-201696075/4)*o.x t ^4*o.z t ^3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p14 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p14
-- end-independent-proof

-- independent-proof closed-integral-primitive-p16
-- prerequisite integral-primitive-p16
theorem m15_closed_integral_primitive_p16 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((4079619/2)*o.x t ^1*o.z t ^1 + (-7647146415/2)*o.x t ^1*o.z t ^2 + (2721447936)*o.z t ^2 + (-209741923584)*o.z t ^3 + (-4374528)*o.z t ^1 + (808055017065/2)*o.x t ^1*o.z t ^3 + (3493523805120)*o.z t ^4 + (-6914631852135)*o.x t ^1*o.z t ^4 + (-20408730008940)*o.z t ^5 + (35102989397070)*o.x t ^1*o.z t ^5 + (51102081058653)*o.z t ^6 + (-64530775831797)*o.x t ^1*o.z t ^6 + (-56528775737091)*o.z t ^7 + (38201788137240)*o.x t ^1*o.z t ^7 + (22702980748059)*o.z t ^8 + (2916466155/2)*o.x t ^2*o.z t ^2 + (-522361999575/2)*o.x t ^2*o.z t ^3 + (4676449144455)*o.x t ^2*o.z t ^4 + (-19009846840770)*o.x t ^2*o.z t ^5 + (78414385004415/4)*o.x t ^2*o.z t ^6 + (-256780125/2)*o.x t ^3*o.z t ^2 + (260409840705/4)*o.x t ^3*o.z t ^3 + (-4970945016765/4)*o.x t ^3*o.z t ^4 + (25573384111905/8)*o.x t ^3*o.z t ^5 + (-42374163825/8)*o.x t ^4*o.z t ^3 + (417338156925/4)*o.x t ^4*o.z t ^4 + (1181472075/16)*o.x t ^5*o.z t ^3))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p16 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p16
-- end-independent-proof

-- independent-proof closed-integral-primitive-p18
-- prerequisite integral-primitive-p18
theorem m15_closed_integral_primitive_p18 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((18677763/2)*o.x t ^1*o.z t ^1 + (-120427060851/2)*o.x t ^1*o.z t ^2 + (41449660416)*o.z t ^2 + (-7384200109056)*o.z t ^3 + (-19857408)*o.z t ^1 + (15492090061125)*o.x t ^1*o.z t ^3 + (226610600444928)*o.z t ^4 + (-1041703061314041/2)*o.x t ^1*o.z t ^4 + (-2249755646812560)*o.z t ^5 + (9738361554471837/2)*o.x t ^1*o.z t ^5 + (9527297895379512)*o.z t ^6 + (-34426059159252717/2)*o.x t ^1*o.z t ^6 + (-19182375913980636)*o.z t ^7 + (24915400334879067)*o.x t ^1*o.z t ^7 + (18131973983679024)*o.z t ^8 + (-12453258149507700)*o.x t ^1*o.z t ^8 + (-6467115142909845)*o.z t ^9 + (96033148263/4)*o.x t ^2*o.z t ^2 + (-22389107445657/2)*o.x t ^2*o.z t ^3 + (864424041129783/2)*o.x t ^2*o.z t ^4 + (-3710192059621278)*o.x t ^2*o.z t ^5 + (9934363143998280)*o.x t ^2*o.z t ^6 + (-7846788740612895)*o.x t ^2*o.z t ^7 + (-18003738375/8)*o.x t ^3*o.z t ^2 + (13061229948369/4)*o.x t ^3*o.z t ^3 + (-626644468069245/4)*o.x t ^3*o.z t ^4 + (9294580431578295/8)*o.x t ^3*o.z t ^5 + (-14532647994230175/8)*o.x t ^3*o.z t ^6 + (-2733737698125/8)*o.x t ^4*o.z t ^3 + (23557595772510)*o.x t ^4*o.z t ^4 + (-987679798809075/8)*o.x t ^4*o.z t ^5 + (127092638925/16)*o.x t ^5*o.z t ^3 + (-17216777344725/16)*o.x t ^5*o.z t ^4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p18 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p18
-- end-independent-proof

-- independent-proof closed-integral-primitive-p20
-- prerequisite integral-primitive-p20
theorem m15_closed_integral_primitive_p20 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (o.H t*((84148227/2)*o.x t ^1*o.z t ^1 + (-1921152463191/2)*o.x t ^1*o.z t ^2 + (650817110016)*o.z t ^2 + (-263769863159808)*o.z t ^3 + (-88866816)*o.z t ^1 + (1170379922256675/2)*o.x t ^1*o.z t ^3 + (14643625134223872)*o.z t ^4 + (-37431241238469582)*o.x t ^1*o.z t ^4 + (-239074809193134144)*o.z t ^5 + (1218057698707622613/2)*o.x t ^1*o.z t ^5 + (1614672423831685608)*o.z t ^6 + (-3702902588834992488)*o.x t ^1*o.z t ^6 + (-5282518513518314712)*o.z t ^7 + (19748843396357030631/2)*o.x t ^1*o.z t ^7 + (8842994294419261584)*o.z t ^8 + (-23442759616893632955/2)*o.x t ^1*o.z t ^8 + (-7277558231340960354)*o.z t ^9 + (10115890993528632315/2)*o.x t ^1*o.z t ^9 + (2330554163941520379)*o.z t ^10 + (391336450254)*o.x t ^2*o.z t ^2 + (-908185448704995/2)*o.x t ^2*o.z t ^3 + (71330479644488877/2)*o.x t ^2*o.z t ^4 + (-579187926597933720)*o.x t ^2*o.z t ^5 + (6078624117617161665/2)*o.x t ^2*o.z t ^6 + (-5949818738193583170)*o.x t ^2*o.z t ^7 + (15149783611994040135/4)*o.x t ^2*o.z t ^8 + (-151368233625/4)*o.x t ^3*o.z t ^2 + (1166933687128461/8)*o.x t ^3*o.z t ^3 + (-125287422778477935/8)*o.x t ^3*o.z t ^4 + (2022724330217191755/8)*o.x t ^3*o.z t ^5 + (-8390287558434954285/8)*o.x t ^3*o.z t ^6 + (9195583644609605595/8)*o.x t ^3*o.z t ^7 + (-70378775534025/4)*o.x t ^4*o.z t ^3 + (50658591184196535/16)*o.x t ^4*o.z t ^4 + (-792052187700431295/16)*o.x t ^4*o.z t ^5 + (1014938228330113995/8)*o.x t ^4*o.z t ^6 + (4148486018775/8)*o.x t ^5*o.z t ^3 + (-8156076797259405/32)*o.x t ^5*o.z t ^4 + (107523877775144625/32)*o.x t ^5*o.z t ^5 + (171075026595375/32)*o.x t ^6*o.z t ^4))) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  apply period_integral_primitive_p20 o
  apply Continuous.intervalIntegrable
  fun_prop

#print axioms Manuscript15.OrbitClosureV4.m15_closed_integral_primitive_p20
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z1
-- prerequisite second-flow-x0-z1
theorem m15_mean_second_flow_x0_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-4:ℝ)*(o.x t ^ 0 * o.z t ^ 1)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-4:ℝ)*(o.x t ^ 0 * o.z t ^ 1)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 1))) ((-4:ℝ)*(o.x t ^ 0 * o.z t ^ 1)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 1)) = fun u => (-4:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z1
-- prerequisite second-boundary-x0-z1
theorem m15_mean_second_boundary_x0_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 1)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 1)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 1))) (o.H t*(o.x t ^ 0 * o.z t ^ 1)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 1)) = fun u => ((-4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z2
-- prerequisite second-flow-x0-z2
theorem m15_mean_second_flow_x0_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-8:ℝ)*(o.x t ^ 0 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-8:ℝ)*(o.x t ^ 0 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 2))) ((-8:ℝ)*(o.x t ^ 0 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 2)) = fun u => (-8:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z2
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z2
-- prerequisite second-boundary-x0-z2
theorem m15_mean_second_boundary_x0_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 2)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 2)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 2))) (o.H t*(o.x t ^ 0 * o.z t ^ 2)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 2)) = fun u => ((-8:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z1
-- prerequisite second-flow-x1-z1
theorem m15_mean_second_flow_x1_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-2:ℝ)*(o.x t ^ 1 * o.z t ^ 1)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-2:ℝ)*(o.x t ^ 1 * o.z t ^ 1)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 1))) ((-2:ℝ)*(o.x t ^ 1 * o.z t ^ 1)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 1)) = fun u => (-2:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x1-z1
-- prerequisite second-boundary-x1-z1
theorem m15_mean_second_boundary_x1_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 1 * o.z t ^ 1)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 1)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 1))) (o.H t*(o.x t ^ 1 * o.z t ^ 1)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x1_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 1)) = fun u => ((-2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x1_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x1_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z3
-- prerequisite second-flow-x0-z3
theorem m15_mean_second_flow_x0_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-12:ℝ)*(o.x t ^ 0 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-12:ℝ)*(o.x t ^ 0 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 3))) ((-12:ℝ)*(o.x t ^ 0 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 3)) = fun u => (-12:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z3
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z3
-- prerequisite second-boundary-x0-z3
theorem m15_mean_second_boundary_x0_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 3)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 3)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 3))) (o.H t*(o.x t ^ 0 * o.z t ^ 3)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 3)) = fun u => ((-12:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z3
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z2
-- prerequisite second-flow-x1-z2
theorem m15_mean_second_flow_x1_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-6:ℝ)*(o.x t ^ 1 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-6:ℝ)*(o.x t ^ 1 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 2))) ((-6:ℝ)*(o.x t ^ 1 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 2)) = fun u => (-6:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z2
-- end-independent-proof

-- independent-proof mean-second-boundary-x1-z2
-- prerequisite second-boundary-x1-z2
theorem m15_mean_second_boundary_x1_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 1 * o.z t ^ 2)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 2)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 2))) (o.H t*(o.x t ^ 1 * o.z t ^ 2)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x1_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 2)) = fun u => ((-6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x1_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x1_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x2-z1
-- prerequisite second-flow-x2-z1
theorem m15_mean_second_flow_x2_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (0:ℝ)*(o.x t ^ 2 * o.z t ^ 1)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (0:ℝ)*(o.x t ^ 2 * o.z t ^ 1)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 1))) ((0:ℝ)*(o.x t ^ 2 * o.z t ^ 1)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x2_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 1)) = fun u => (0:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x2_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x2_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x2-z1
-- prerequisite second-boundary-x2-z1
theorem m15_mean_second_boundary_x2_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 2 * o.z t ^ 1)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 1)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 1))) (o.H t*(o.x t ^ 2 * o.z t ^ 1)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x2_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 1)) = fun u => ((0:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x2_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x2_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z4
-- prerequisite second-flow-x0-z4
theorem m15_mean_second_flow_x0_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-16:ℝ)*(o.x t ^ 0 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-16:ℝ)*(o.x t ^ 0 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 4))) ((-16:ℝ)*(o.x t ^ 0 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 4)) = fun u => (-16:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z4
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z4
-- prerequisite second-boundary-x0-z4
theorem m15_mean_second_boundary_x0_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 4)*((-16:ℝ)*((-16:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-16:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 4)*((-16:ℝ)*((-16:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-16:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 4))) (o.H t*(o.x t ^ 0 * o.z t ^ 4)*((-16:ℝ)*((-16:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-16:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 4)) = fun u => ((-16:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z4
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z3
-- prerequisite second-flow-x1-z3
theorem m15_mean_second_flow_x1_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-10:ℝ)*(o.x t ^ 1 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-10:ℝ)*(o.x t ^ 1 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 3))) ((-10:ℝ)*(o.x t ^ 1 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 3)) = fun u => (-10:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z3
-- end-independent-proof

-- independent-proof mean-second-boundary-x1-z3
-- prerequisite second-boundary-x1-z3
theorem m15_mean_second_boundary_x1_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 1 * o.z t ^ 3)*((-10:ℝ)*((-10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 3)*((-10:ℝ)*((-10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 3))) (o.H t*(o.x t ^ 1 * o.z t ^ 3)*((-10:ℝ)*((-10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x1_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 3)) = fun u => ((-10:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x1_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x1_z3
-- end-independent-proof

-- independent-proof mean-second-flow-x2-z2
-- prerequisite second-flow-x2-z2
theorem m15_mean_second_flow_x2_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-4:ℝ)*(o.x t ^ 2 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-4:ℝ)*(o.x t ^ 2 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 2))) ((-4:ℝ)*(o.x t ^ 2 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x2_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 2)) = fun u => (-4:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x2_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x2_z2
-- end-independent-proof

-- independent-proof mean-second-boundary-x2-z2
-- prerequisite second-boundary-x2-z2
theorem m15_mean_second_boundary_x2_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 2 * o.z t ^ 2)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 2)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 2))) (o.H t*(o.x t ^ 2 * o.z t ^ 2)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x2_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 2)) = fun u => ((-4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x2_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x2_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x3-z1
-- prerequisite second-flow-x3-z1
theorem m15_mean_second_flow_x3_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (2:ℝ)*(o.x t ^ 3 * o.z t ^ 1)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (2:ℝ)*(o.x t ^ 3 * o.z t ^ 1)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 1))) ((2:ℝ)*(o.x t ^ 3 * o.z t ^ 1)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x3_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 1)) = fun u => (2:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x3_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x3_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x3-z1
-- prerequisite second-boundary-x3-z1
theorem m15_mean_second_boundary_x3_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 3 * o.z t ^ 1)*((2:ℝ)*((2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 1)*((2:ℝ)*((2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 1))) (o.H t*(o.x t ^ 3 * o.z t ^ 1)*((2:ℝ)*((2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x3_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 1)) = fun u => ((2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x3_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x3_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z5
-- prerequisite second-flow-x0-z5
theorem m15_mean_second_flow_x0_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-20:ℝ)*(o.x t ^ 0 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-20:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-20:ℝ)*(o.x t ^ 0 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-20:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 5))) ((-20:ℝ)*(o.x t ^ 0 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-20:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 5)) = fun u => (-20:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z5
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z5
-- prerequisite second-boundary-x0-z5
theorem m15_mean_second_boundary_x0_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 5)*((-20:ℝ)*((-20:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-20:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 5)*((-20:ℝ)*((-20:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-20:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 5))) (o.H t*(o.x t ^ 0 * o.z t ^ 5)*((-20:ℝ)*((-20:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-20:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 5)) = fun u => ((-20:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z5
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z4
-- prerequisite second-flow-x1-z4
theorem m15_mean_second_flow_x1_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-14:ℝ)*(o.x t ^ 1 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-14:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-14:ℝ)*(o.x t ^ 1 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-14:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 4))) ((-14:ℝ)*(o.x t ^ 1 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-14:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 4)) = fun u => (-14:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z4
-- end-independent-proof

-- independent-proof mean-second-boundary-x1-z4
-- prerequisite second-boundary-x1-z4
theorem m15_mean_second_boundary_x1_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 1 * o.z t ^ 4)*((-14:ℝ)*((-14:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-14:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 4)*((-14:ℝ)*((-14:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-14:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 4))) (o.H t*(o.x t ^ 1 * o.z t ^ 4)*((-14:ℝ)*((-14:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-14:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x1_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 4)) = fun u => ((-14:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x1_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x1_z4
-- end-independent-proof

-- independent-proof mean-second-flow-x2-z3
-- prerequisite second-flow-x2-z3
theorem m15_mean_second_flow_x2_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-8:ℝ)*(o.x t ^ 2 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-8:ℝ)*(o.x t ^ 2 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 3))) ((-8:ℝ)*(o.x t ^ 2 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x2_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 3)) = fun u => (-8:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x2_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x2_z3
-- end-independent-proof

-- independent-proof mean-second-boundary-x2-z3
-- prerequisite second-boundary-x2-z3
theorem m15_mean_second_boundary_x2_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 2 * o.z t ^ 3)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 3)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 3))) (o.H t*(o.x t ^ 2 * o.z t ^ 3)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x2_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 3)) = fun u => ((-8:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x2_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x2_z3
-- end-independent-proof

-- independent-proof mean-second-flow-x3-z2
-- prerequisite second-flow-x3-z2
theorem m15_mean_second_flow_x3_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-2:ℝ)*(o.x t ^ 3 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-2:ℝ)*(o.x t ^ 3 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 2))) ((-2:ℝ)*(o.x t ^ 3 * o.z t ^ 2)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x3_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 2)) = fun u => (-2:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x3_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x3_z2
-- end-independent-proof

-- independent-proof mean-second-boundary-x3-z2
-- prerequisite second-boundary-x3-z2
theorem m15_mean_second_boundary_x3_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 3 * o.z t ^ 2)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 2)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 2))) (o.H t*(o.x t ^ 3 * o.z t ^ 2)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x3_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 2)) = fun u => ((-2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x3_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x3_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x4-z1
-- prerequisite second-flow-x4-z1
theorem m15_mean_second_flow_x4_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (4:ℝ)*(o.x t ^ 4 * o.z t ^ 1)*((-o.x t+2*o.z t)+(4:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (4:ℝ)*(o.x t ^ 4 * o.z t ^ 1)*((-o.x t+2*o.z t)+(4:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 1))) ((4:ℝ)*(o.x t ^ 4 * o.z t ^ 1)*((-o.x t+2*o.z t)+(4:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x4_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 1)) = fun u => (4:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x4_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x4_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x4-z1
-- prerequisite second-boundary-x4-z1
theorem m15_mean_second_boundary_x4_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 4 * o.z t ^ 1)*((4:ℝ)*((4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 1)*((4:ℝ)*((4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 1))) (o.H t*(o.x t ^ 4 * o.z t ^ 1)*((4:ℝ)*((4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x4_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 1)) = fun u => ((4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x4_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x4_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z6
-- prerequisite second-flow-x0-z6
theorem m15_mean_second_flow_x0_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-24:ℝ)*(o.x t ^ 0 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-24:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-24:ℝ)*(o.x t ^ 0 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-24:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 6))) ((-24:ℝ)*(o.x t ^ 0 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-24:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 6)) = fun u => (-24:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z6
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z6
-- prerequisite second-boundary-x0-z6
theorem m15_mean_second_boundary_x0_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 6)*((-24:ℝ)*((-24:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-24:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 6)*((-24:ℝ)*((-24:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-24:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 6))) (o.H t*(o.x t ^ 0 * o.z t ^ 6)*((-24:ℝ)*((-24:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-24:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 6)) = fun u => ((-24:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z6
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z5
-- prerequisite second-flow-x1-z5
theorem m15_mean_second_flow_x1_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-18:ℝ)*(o.x t ^ 1 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-18:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-18:ℝ)*(o.x t ^ 1 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-18:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 5))) ((-18:ℝ)*(o.x t ^ 1 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-18:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 5)) = fun u => (-18:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z5
-- end-independent-proof

-- independent-proof mean-second-boundary-x1-z5
-- prerequisite second-boundary-x1-z5
theorem m15_mean_second_boundary_x1_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 1 * o.z t ^ 5)*((-18:ℝ)*((-18:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-18:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 5)*((-18:ℝ)*((-18:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-18:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 5))) (o.H t*(o.x t ^ 1 * o.z t ^ 5)*((-18:ℝ)*((-18:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-18:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x1_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 5)) = fun u => ((-18:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x1_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x1_z5
-- end-independent-proof

-- independent-proof mean-second-flow-x2-z4
-- prerequisite second-flow-x2-z4
theorem m15_mean_second_flow_x2_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-12:ℝ)*(o.x t ^ 2 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-12:ℝ)*(o.x t ^ 2 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 4))) ((-12:ℝ)*(o.x t ^ 2 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x2_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 4)) = fun u => (-12:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x2_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x2_z4
-- end-independent-proof

-- independent-proof mean-second-boundary-x2-z4
-- prerequisite second-boundary-x2-z4
theorem m15_mean_second_boundary_x2_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 2 * o.z t ^ 4)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 4)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 4))) (o.H t*(o.x t ^ 2 * o.z t ^ 4)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x2_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 4)) = fun u => ((-12:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x2_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x2_z4
-- end-independent-proof

-- independent-proof mean-second-flow-x3-z3
-- prerequisite second-flow-x3-z3
theorem m15_mean_second_flow_x3_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-6:ℝ)*(o.x t ^ 3 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-6:ℝ)*(o.x t ^ 3 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 3))) ((-6:ℝ)*(o.x t ^ 3 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x3_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 3)) = fun u => (-6:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x3_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x3_z3
-- end-independent-proof

-- independent-proof mean-second-boundary-x3-z3
-- prerequisite second-boundary-x3-z3
theorem m15_mean_second_boundary_x3_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 3 * o.z t ^ 3)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 3)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 3))) (o.H t*(o.x t ^ 3 * o.z t ^ 3)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x3_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 3)) = fun u => ((-6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x3_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x3_z3
-- end-independent-proof

-- independent-proof mean-second-flow-x4-z2
-- prerequisite second-flow-x4-z2
theorem m15_mean_second_flow_x4_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (0:ℝ)*(o.x t ^ 4 * o.z t ^ 2)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (0:ℝ)*(o.x t ^ 4 * o.z t ^ 2)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 2))) ((0:ℝ)*(o.x t ^ 4 * o.z t ^ 2)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x4_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 2)) = fun u => (0:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x4_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x4_z2
-- end-independent-proof

-- independent-proof mean-second-boundary-x4-z2
-- prerequisite second-boundary-x4-z2
theorem m15_mean_second_boundary_x4_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 4 * o.z t ^ 2)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 2)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 2))) (o.H t*(o.x t ^ 4 * o.z t ^ 2)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x4_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 2)) = fun u => ((0:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x4_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x4_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x5-z1
-- prerequisite second-flow-x5-z1
theorem m15_mean_second_flow_x5_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (6:ℝ)*(o.x t ^ 5 * o.z t ^ 1)*((-o.x t+2*o.z t)+(6:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (6:ℝ)*(o.x t ^ 5 * o.z t ^ 1)*((-o.x t+2*o.z t)+(6:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 1))) ((6:ℝ)*(o.x t ^ 5 * o.z t ^ 1)*((-o.x t+2*o.z t)+(6:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x5_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 1)) = fun u => (6:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x5_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x5_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x5-z1
-- prerequisite second-boundary-x5-z1
theorem m15_mean_second_boundary_x5_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 5 * o.z t ^ 1)*((6:ℝ)*((6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 1)*((6:ℝ)*((6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 1))) (o.H t*(o.x t ^ 5 * o.z t ^ 1)*((6:ℝ)*((6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x5_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 1)) = fun u => ((6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 5 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x5_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x5_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z7
-- prerequisite second-flow-x0-z7
theorem m15_mean_second_flow_x0_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-28:ℝ)*(o.x t ^ 0 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-28:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-28:ℝ)*(o.x t ^ 0 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-28:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 7))) ((-28:ℝ)*(o.x t ^ 0 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-28:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z7 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 7)) = fun u => (-28:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 7) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z7
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z7
-- prerequisite second-boundary-x0-z7
theorem m15_mean_second_boundary_x0_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 7)*((-28:ℝ)*((-28:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-28:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 7)*((-28:ℝ)*((-28:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-28:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 7))) (o.H t*(o.x t ^ 0 * o.z t ^ 7)*((-28:ℝ)*((-28:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-28:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z7 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 7)) = fun u => ((-28:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 7) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z7
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z6
-- prerequisite second-flow-x1-z6
theorem m15_mean_second_flow_x1_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-22:ℝ)*(o.x t ^ 1 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-22:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-22:ℝ)*(o.x t ^ 1 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-22:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 6))) ((-22:ℝ)*(o.x t ^ 1 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-22:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 6)) = fun u => (-22:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z6
-- end-independent-proof

-- independent-proof mean-second-boundary-x1-z6
-- prerequisite second-boundary-x1-z6
theorem m15_mean_second_boundary_x1_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 1 * o.z t ^ 6)*((-22:ℝ)*((-22:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-22:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 6)*((-22:ℝ)*((-22:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-22:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 6))) (o.H t*(o.x t ^ 1 * o.z t ^ 6)*((-22:ℝ)*((-22:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-22:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x1_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 6)) = fun u => ((-22:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x1_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x1_z6
-- end-independent-proof

-- independent-proof mean-second-flow-x2-z5
-- prerequisite second-flow-x2-z5
theorem m15_mean_second_flow_x2_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-16:ℝ)*(o.x t ^ 2 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-16:ℝ)*(o.x t ^ 2 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 5))) ((-16:ℝ)*(o.x t ^ 2 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x2_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 5)) = fun u => (-16:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x2_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x2_z5
-- end-independent-proof

-- independent-proof mean-second-boundary-x2-z5
-- prerequisite second-boundary-x2-z5
theorem m15_mean_second_boundary_x2_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 2 * o.z t ^ 5)*((-16:ℝ)*((-16:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-16:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 5)*((-16:ℝ)*((-16:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-16:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 5))) (o.H t*(o.x t ^ 2 * o.z t ^ 5)*((-16:ℝ)*((-16:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-16:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x2_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 5)) = fun u => ((-16:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x2_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x2_z5
-- end-independent-proof

-- independent-proof mean-second-flow-x3-z4
-- prerequisite second-flow-x3-z4
theorem m15_mean_second_flow_x3_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-10:ℝ)*(o.x t ^ 3 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-10:ℝ)*(o.x t ^ 3 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 4))) ((-10:ℝ)*(o.x t ^ 3 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x3_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 4)) = fun u => (-10:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x3_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x3_z4
-- end-independent-proof

-- independent-proof mean-second-boundary-x3-z4
-- prerequisite second-boundary-x3-z4
theorem m15_mean_second_boundary_x3_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 3 * o.z t ^ 4)*((-10:ℝ)*((-10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 4)*((-10:ℝ)*((-10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 4))) (o.H t*(o.x t ^ 3 * o.z t ^ 4)*((-10:ℝ)*((-10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x3_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 4)) = fun u => ((-10:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x3_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x3_z4
-- end-independent-proof

-- independent-proof mean-second-flow-x4-z3
-- prerequisite second-flow-x4-z3
theorem m15_mean_second_flow_x4_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-4:ℝ)*(o.x t ^ 4 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-4:ℝ)*(o.x t ^ 4 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 3))) ((-4:ℝ)*(o.x t ^ 4 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x4_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 3)) = fun u => (-4:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x4_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x4_z3
-- end-independent-proof

-- independent-proof mean-second-boundary-x4-z3
-- prerequisite second-boundary-x4-z3
theorem m15_mean_second_boundary_x4_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 4 * o.z t ^ 3)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 3)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 3))) (o.H t*(o.x t ^ 4 * o.z t ^ 3)*((-4:ℝ)*((-4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x4_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 3)) = fun u => ((-4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x4_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x4_z3
-- end-independent-proof

-- independent-proof mean-second-flow-x5-z2
-- prerequisite second-flow-x5-z2
theorem m15_mean_second_flow_x5_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (2:ℝ)*(o.x t ^ 5 * o.z t ^ 2)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (2:ℝ)*(o.x t ^ 5 * o.z t ^ 2)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 2))) ((2:ℝ)*(o.x t ^ 5 * o.z t ^ 2)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x5_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 2)) = fun u => (2:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x5_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x5_z2
-- end-independent-proof

-- independent-proof mean-second-boundary-x5-z2
-- prerequisite second-boundary-x5-z2
theorem m15_mean_second_boundary_x5_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 5 * o.z t ^ 2)*((2:ℝ)*((2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 2)*((2:ℝ)*((2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 2))) (o.H t*(o.x t ^ 5 * o.z t ^ 2)*((2:ℝ)*((2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x5_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 2)) = fun u => ((2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 5 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x5_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x5_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x6-z1
-- prerequisite second-flow-x6-z1
theorem m15_mean_second_flow_x6_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (8:ℝ)*(o.x t ^ 6 * o.z t ^ 1)*((-o.x t+2*o.z t)+(8:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (8:ℝ)*(o.x t ^ 6 * o.z t ^ 1)*((-o.x t+2*o.z t)+(8:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 6 * o.z u ^ 1))) ((8:ℝ)*(o.x t ^ 6 * o.z t ^ 1)*((-o.x t+2*o.z t)+(8:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x6_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 6 * o.z u ^ 1)) = fun u => (8:ℝ)*o.H u*(o.x u ^ 6 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x6_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x6_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x6-z1
-- prerequisite second-boundary-x6-z1
theorem m15_mean_second_boundary_x6_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 6 * o.z t ^ 1)*((8:ℝ)*((8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 1)*((8:ℝ)*((8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 1))) (o.H t*(o.x t ^ 6 * o.z t ^ 1)*((8:ℝ)*((8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x6_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 1)) = fun u => ((8:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 6 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x6_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x6_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z8
-- prerequisite second-flow-x0-z8
theorem m15_mean_second_flow_x0_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-32:ℝ)*(o.x t ^ 0 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-32:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-32:ℝ)*(o.x t ^ 0 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-32:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 8))) ((-32:ℝ)*(o.x t ^ 0 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-32:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z8 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 8)) = fun u => (-32:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 8) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z8
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z8
-- prerequisite second-boundary-x0-z8
theorem m15_mean_second_boundary_x0_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 8)*((-32:ℝ)*((-32:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-32:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 8)*((-32:ℝ)*((-32:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-32:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 8))) (o.H t*(o.x t ^ 0 * o.z t ^ 8)*((-32:ℝ)*((-32:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-32:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z8 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 8)) = fun u => ((-32:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 8) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z8
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z7
-- prerequisite second-flow-x1-z7
theorem m15_mean_second_flow_x1_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-26:ℝ)*(o.x t ^ 1 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-26:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-26:ℝ)*(o.x t ^ 1 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-26:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 7))) ((-26:ℝ)*(o.x t ^ 1 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-26:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z7 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 7)) = fun u => (-26:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 7) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z7
-- end-independent-proof

-- independent-proof mean-second-boundary-x1-z7
-- prerequisite second-boundary-x1-z7
theorem m15_mean_second_boundary_x1_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 1 * o.z t ^ 7)*((-26:ℝ)*((-26:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-26:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 7)*((-26:ℝ)*((-26:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-26:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 7))) (o.H t*(o.x t ^ 1 * o.z t ^ 7)*((-26:ℝ)*((-26:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-26:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x1_z7 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 7)) = fun u => ((-26:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 7) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x1_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x1_z7
-- end-independent-proof

-- independent-proof mean-second-flow-x2-z6
-- prerequisite second-flow-x2-z6
theorem m15_mean_second_flow_x2_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-20:ℝ)*(o.x t ^ 2 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-20:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-20:ℝ)*(o.x t ^ 2 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-20:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 6))) ((-20:ℝ)*(o.x t ^ 2 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-20:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x2_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 6)) = fun u => (-20:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x2_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x2_z6
-- end-independent-proof

-- independent-proof mean-second-boundary-x2-z6
-- prerequisite second-boundary-x2-z6
theorem m15_mean_second_boundary_x2_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 2 * o.z t ^ 6)*((-20:ℝ)*((-20:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-20:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 6)*((-20:ℝ)*((-20:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-20:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 6))) (o.H t*(o.x t ^ 2 * o.z t ^ 6)*((-20:ℝ)*((-20:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-20:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x2_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 6)) = fun u => ((-20:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x2_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x2_z6
-- end-independent-proof

-- independent-proof mean-second-flow-x3-z5
-- prerequisite second-flow-x3-z5
theorem m15_mean_second_flow_x3_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-14:ℝ)*(o.x t ^ 3 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-14:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-14:ℝ)*(o.x t ^ 3 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-14:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 5))) ((-14:ℝ)*(o.x t ^ 3 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-14:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x3_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 5)) = fun u => (-14:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x3_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x3_z5
-- end-independent-proof

-- independent-proof mean-second-boundary-x3-z5
-- prerequisite second-boundary-x3-z5
theorem m15_mean_second_boundary_x3_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 3 * o.z t ^ 5)*((-14:ℝ)*((-14:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-14:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 5)*((-14:ℝ)*((-14:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-14:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 5))) (o.H t*(o.x t ^ 3 * o.z t ^ 5)*((-14:ℝ)*((-14:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-14:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x3_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 5)) = fun u => ((-14:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x3_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x3_z5
-- end-independent-proof

-- independent-proof mean-second-flow-x4-z4
-- prerequisite second-flow-x4-z4
theorem m15_mean_second_flow_x4_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-8:ℝ)*(o.x t ^ 4 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-8:ℝ)*(o.x t ^ 4 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 4))) ((-8:ℝ)*(o.x t ^ 4 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-8:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x4_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 4)) = fun u => (-8:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x4_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x4_z4
-- end-independent-proof

-- independent-proof mean-second-boundary-x4-z4
-- prerequisite second-boundary-x4-z4
theorem m15_mean_second_boundary_x4_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 4 * o.z t ^ 4)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 4)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 4))) (o.H t*(o.x t ^ 4 * o.z t ^ 4)*((-8:ℝ)*((-8:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-8:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x4_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 4)) = fun u => ((-8:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x4_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x4_z4
-- end-independent-proof

-- independent-proof mean-second-flow-x5-z3
-- prerequisite second-flow-x5-z3
theorem m15_mean_second_flow_x5_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-2:ℝ)*(o.x t ^ 5 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-2:ℝ)*(o.x t ^ 5 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 3))) ((-2:ℝ)*(o.x t ^ 5 * o.z t ^ 3)*((-o.x t+2*o.z t)+(-2:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x5_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 3)) = fun u => (-2:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x5_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x5_z3
-- end-independent-proof

-- independent-proof mean-second-boundary-x5-z3
-- prerequisite second-boundary-x5-z3
theorem m15_mean_second_boundary_x5_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 5 * o.z t ^ 3)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 3)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 3))) (o.H t*(o.x t ^ 5 * o.z t ^ 3)*((-2:ℝ)*((-2:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-2:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x5_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 3)) = fun u => ((-2:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 5 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x5_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x5_z3
-- end-independent-proof

-- independent-proof mean-second-flow-x6-z2
-- prerequisite second-flow-x6-z2
theorem m15_mean_second_flow_x6_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (4:ℝ)*(o.x t ^ 6 * o.z t ^ 2)*((-o.x t+2*o.z t)+(4:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (4:ℝ)*(o.x t ^ 6 * o.z t ^ 2)*((-o.x t+2*o.z t)+(4:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 6 * o.z u ^ 2))) ((4:ℝ)*(o.x t ^ 6 * o.z t ^ 2)*((-o.x t+2*o.z t)+(4:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x6_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 6 * o.z u ^ 2)) = fun u => (4:ℝ)*o.H u*(o.x u ^ 6 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x6_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x6_z2
-- end-independent-proof

-- independent-proof mean-second-boundary-x6-z2
-- prerequisite second-boundary-x6-z2
theorem m15_mean_second_boundary_x6_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 6 * o.z t ^ 2)*((4:ℝ)*((4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 2)*((4:ℝ)*((4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 2))) (o.H t*(o.x t ^ 6 * o.z t ^ 2)*((4:ℝ)*((4:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (4:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x6_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 2)) = fun u => ((4:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 6 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x6_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x6_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x7-z1
-- prerequisite second-flow-x7-z1
theorem m15_mean_second_flow_x7_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (10:ℝ)*(o.x t ^ 7 * o.z t ^ 1)*((-o.x t+2*o.z t)+(10:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (10:ℝ)*(o.x t ^ 7 * o.z t ^ 1)*((-o.x t+2*o.z t)+(10:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 7 * o.z u ^ 1))) ((10:ℝ)*(o.x t ^ 7 * o.z t ^ 1)*((-o.x t+2*o.z t)+(10:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x7_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 7 * o.z u ^ 1)) = fun u => (10:ℝ)*o.H u*(o.x u ^ 7 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x7_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x7_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x7-z1
-- prerequisite second-boundary-x7-z1
theorem m15_mean_second_boundary_x7_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 7 * o.z t ^ 1)*((10:ℝ)*((10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 1)*((10:ℝ)*((10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 1))) (o.H t*(o.x t ^ 7 * o.z t ^ 1)*((10:ℝ)*((10:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (10:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x7_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 1)) = fun u => ((10:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 7 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x7_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x7_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z9
-- prerequisite second-flow-x0-z9
theorem m15_mean_second_flow_x0_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-36:ℝ)*(o.x t ^ 0 * o.z t ^ 9)*((-o.x t+2*o.z t)+(-36:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-36:ℝ)*(o.x t ^ 0 * o.z t ^ 9)*((-o.x t+2*o.z t)+(-36:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 9))) ((-36:ℝ)*(o.x t ^ 0 * o.z t ^ 9)*((-o.x t+2*o.z t)+(-36:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z9 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 9)) = fun u => (-36:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 9) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z9 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z9
-- end-independent-proof

-- independent-proof mean-second-boundary-x0-z9
-- prerequisite second-boundary-x0-z9
theorem m15_mean_second_boundary_x0_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 0 * o.z t ^ 9)*((-36:ℝ)*((-36:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-36:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 0 * o.z t ^ 9)*((-36:ℝ)*((-36:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-36:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 9))) (o.H t*(o.x t ^ 0 * o.z t ^ 9)*((-36:ℝ)*((-36:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-36:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x0_z9 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 0 * o.z u ^ 9)) = fun u => ((-36:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 0 * o.z u ^ 9) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x0_z9 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x0_z9
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z8
-- prerequisite second-flow-x1-z8
theorem m15_mean_second_flow_x1_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-30:ℝ)*(o.x t ^ 1 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-30:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-30:ℝ)*(o.x t ^ 1 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-30:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 8))) ((-30:ℝ)*(o.x t ^ 1 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-30:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z8 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 8)) = fun u => (-30:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 8) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z8
-- end-independent-proof

-- independent-proof mean-second-boundary-x1-z8
-- prerequisite second-boundary-x1-z8
theorem m15_mean_second_boundary_x1_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 1 * o.z t ^ 8)*((-30:ℝ)*((-30:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-30:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 1 * o.z t ^ 8)*((-30:ℝ)*((-30:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-30:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 8))) (o.H t*(o.x t ^ 1 * o.z t ^ 8)*((-30:ℝ)*((-30:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-30:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x1_z8 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 1 * o.z u ^ 8)) = fun u => ((-30:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 1 * o.z u ^ 8) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x1_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x1_z8
-- end-independent-proof

-- independent-proof mean-second-flow-x2-z7
-- prerequisite second-flow-x2-z7
theorem m15_mean_second_flow_x2_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-24:ℝ)*(o.x t ^ 2 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-24:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-24:ℝ)*(o.x t ^ 2 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-24:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 7))) ((-24:ℝ)*(o.x t ^ 2 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-24:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x2_z7 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 7)) = fun u => (-24:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 7) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x2_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x2_z7
-- end-independent-proof

-- independent-proof mean-second-boundary-x2-z7
-- prerequisite second-boundary-x2-z7
theorem m15_mean_second_boundary_x2_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 2 * o.z t ^ 7)*((-24:ℝ)*((-24:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-24:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 2 * o.z t ^ 7)*((-24:ℝ)*((-24:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-24:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 7))) (o.H t*(o.x t ^ 2 * o.z t ^ 7)*((-24:ℝ)*((-24:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-24:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x2_z7 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 2 * o.z u ^ 7)) = fun u => ((-24:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 2 * o.z u ^ 7) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x2_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x2_z7
-- end-independent-proof

-- independent-proof mean-second-flow-x3-z6
-- prerequisite second-flow-x3-z6
theorem m15_mean_second_flow_x3_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-18:ℝ)*(o.x t ^ 3 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-18:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-18:ℝ)*(o.x t ^ 3 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-18:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 6))) ((-18:ℝ)*(o.x t ^ 3 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-18:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x3_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 6)) = fun u => (-18:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x3_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x3_z6
-- end-independent-proof

-- independent-proof mean-second-boundary-x3-z6
-- prerequisite second-boundary-x3-z6
theorem m15_mean_second_boundary_x3_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 3 * o.z t ^ 6)*((-18:ℝ)*((-18:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-18:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 3 * o.z t ^ 6)*((-18:ℝ)*((-18:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-18:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 6))) (o.H t*(o.x t ^ 3 * o.z t ^ 6)*((-18:ℝ)*((-18:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-18:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x3_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 3 * o.z u ^ 6)) = fun u => ((-18:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 3 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x3_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x3_z6
-- end-independent-proof

-- independent-proof mean-second-flow-x4-z5
-- prerequisite second-flow-x4-z5
theorem m15_mean_second_flow_x4_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-12:ℝ)*(o.x t ^ 4 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-12:ℝ)*(o.x t ^ 4 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 5))) ((-12:ℝ)*(o.x t ^ 4 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-12:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x4_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 5)) = fun u => (-12:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x4_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x4_z5
-- end-independent-proof

-- independent-proof mean-second-boundary-x4-z5
-- prerequisite second-boundary-x4-z5
theorem m15_mean_second_boundary_x4_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 4 * o.z t ^ 5)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 4 * o.z t ^ 5)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 5))) (o.H t*(o.x t ^ 4 * o.z t ^ 5)*((-12:ℝ)*((-12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x4_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 4 * o.z u ^ 5)) = fun u => ((-12:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 4 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x4_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x4_z5
-- end-independent-proof

-- independent-proof mean-second-flow-x5-z4
-- prerequisite second-flow-x5-z4
theorem m15_mean_second_flow_x5_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-6:ℝ)*(o.x t ^ 5 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-6:ℝ)*(o.x t ^ 5 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 4))) ((-6:ℝ)*(o.x t ^ 5 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-6:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x5_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 4)) = fun u => (-6:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x5_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x5_z4
-- end-independent-proof

-- independent-proof mean-second-boundary-x5-z4
-- prerequisite second-boundary-x5-z4
theorem m15_mean_second_boundary_x5_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 5 * o.z t ^ 4)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 5 * o.z t ^ 4)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 4))) (o.H t*(o.x t ^ 5 * o.z t ^ 4)*((-6:ℝ)*((-6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (-6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x5_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 5 * o.z u ^ 4)) = fun u => ((-6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 5 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x5_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x5_z4
-- end-independent-proof

-- independent-proof mean-second-flow-x6-z3
-- prerequisite second-flow-x6-z3
theorem m15_mean_second_flow_x6_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (0:ℝ)*(o.x t ^ 6 * o.z t ^ 3)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (0:ℝ)*(o.x t ^ 6 * o.z t ^ 3)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 6 * o.z u ^ 3))) ((0:ℝ)*(o.x t ^ 6 * o.z t ^ 3)*((-o.x t+2*o.z t)+(0:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x6_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 6 * o.z u ^ 3)) = fun u => (0:ℝ)*o.H u*(o.x u ^ 6 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x6_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x6_z3
-- end-independent-proof

-- independent-proof mean-second-boundary-x6-z3
-- prerequisite second-boundary-x6-z3
theorem m15_mean_second_boundary_x6_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 6 * o.z t ^ 3)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 6 * o.z t ^ 3)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 3))) (o.H t*(o.x t ^ 6 * o.z t ^ 3)*((0:ℝ)*((0:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (0:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x6_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 6 * o.z u ^ 3)) = fun u => ((0:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 6 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x6_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x6_z3
-- end-independent-proof

-- independent-proof mean-second-flow-x7-z2
-- prerequisite second-flow-x7-z2
theorem m15_mean_second_flow_x7_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (6:ℝ)*(o.x t ^ 7 * o.z t ^ 2)*((-o.x t+2*o.z t)+(6:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (6:ℝ)*(o.x t ^ 7 * o.z t ^ 2)*((-o.x t+2*o.z t)+(6:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 7 * o.z u ^ 2))) ((6:ℝ)*(o.x t ^ 7 * o.z t ^ 2)*((-o.x t+2*o.z t)+(6:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x7_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 7 * o.z u ^ 2)) = fun u => (6:ℝ)*o.H u*(o.x u ^ 7 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x7_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x7_z2
-- end-independent-proof

-- independent-proof mean-second-boundary-x7-z2
-- prerequisite second-boundary-x7-z2
theorem m15_mean_second_boundary_x7_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 7 * o.z t ^ 2)*((6:ℝ)*((6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 7 * o.z t ^ 2)*((6:ℝ)*((6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 2))) (o.H t*(o.x t ^ 7 * o.z t ^ 2)*((6:ℝ)*((6:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (6:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x7_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 7 * o.z u ^ 2)) = fun u => ((6:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 7 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x7_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x7_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x8-z1
-- prerequisite second-flow-x8-z1
theorem m15_mean_second_flow_x8_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (12:ℝ)*(o.x t ^ 8 * o.z t ^ 1)*((-o.x t+2*o.z t)+(12:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (12:ℝ)*(o.x t ^ 8 * o.z t ^ 1)*((-o.x t+2*o.z t)+(12:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 8 * o.z u ^ 1))) ((12:ℝ)*(o.x t ^ 8 * o.z t ^ 1)*((-o.x t+2*o.z t)+(12:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x8_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 8 * o.z u ^ 1)) = fun u => (12:ℝ)*o.H u*(o.x u ^ 8 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x8_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x8_z1
-- end-independent-proof

-- independent-proof mean-second-boundary-x8-z1
-- prerequisite second-boundary-x8-z1
theorem m15_mean_second_boundary_x8_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, o.H t*(o.x t ^ 8 * o.z t ^ 1)*((12:ℝ)*((12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => o.H t*(o.x t ^ 8 * o.z t ^ 1)*((12:ℝ)*((12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => o.H u * (o.x u ^ 8 * o.z u ^ 1))) (o.H t*(o.x t ^ 8 * o.z t ^ 1)*((12:ℝ)*((12:ℝ)*(1-o.x t-o.z t)-o.x t+2*o.z t) + (12:ℝ)*(-2*o.x t+4*o.z t)-2*o.x t-8*o.z t)) t := fun t _ => period_second_boundary_x8_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => o.H u * (o.x u ^ 8 * o.z u ^ 1)) = fun u => ((12:ℝ)*(1-o.x u-o.z u)-o.x u+2*o.z u)*(o.x u ^ 8 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_boundary_x8_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u) o.H (o.dH u) rfl (o.energy u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_boundary_x8_z1
-- end-independent-proof

-- independent-proof mean-second-flow-x0-z10
-- prerequisite second-flow-x0-z10
theorem m15_mean_second_flow_x0_z10 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-40:ℝ)*(o.x t ^ 0 * o.z t ^ 10)*((-o.x t+2*o.z t)+(-40:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-40:ℝ)*(o.x t ^ 0 * o.z t ^ 10)*((-o.x t+2*o.z t)+(-40:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 0 * o.z u ^ 10))) ((-40:ℝ)*(o.x t ^ 0 * o.z t ^ 10)*((-o.x t+2*o.z t)+(-40:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x0_z10 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 0 * o.z u ^ 10)) = fun u => (-40:ℝ)*o.H u*(o.x u ^ 0 * o.z u ^ 10) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x0_z10 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x0_z10
-- end-independent-proof

-- independent-proof mean-second-flow-x1-z9
-- prerequisite second-flow-x1-z9
theorem m15_mean_second_flow_x1_z9 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-34:ℝ)*(o.x t ^ 1 * o.z t ^ 9)*((-o.x t+2*o.z t)+(-34:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-34:ℝ)*(o.x t ^ 1 * o.z t ^ 9)*((-o.x t+2*o.z t)+(-34:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 1 * o.z u ^ 9))) ((-34:ℝ)*(o.x t ^ 1 * o.z t ^ 9)*((-o.x t+2*o.z t)+(-34:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x1_z9 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 1 * o.z u ^ 9)) = fun u => (-34:ℝ)*o.H u*(o.x u ^ 1 * o.z u ^ 9) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x1_z9 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x1_z9
-- end-independent-proof

-- independent-proof mean-second-flow-x2-z8
-- prerequisite second-flow-x2-z8
theorem m15_mean_second_flow_x2_z8 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-28:ℝ)*(o.x t ^ 2 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-28:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-28:ℝ)*(o.x t ^ 2 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-28:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 2 * o.z u ^ 8))) ((-28:ℝ)*(o.x t ^ 2 * o.z t ^ 8)*((-o.x t+2*o.z t)+(-28:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x2_z8 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 2 * o.z u ^ 8)) = fun u => (-28:ℝ)*o.H u*(o.x u ^ 2 * o.z u ^ 8) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x2_z8 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x2_z8
-- end-independent-proof

-- independent-proof mean-second-flow-x3-z7
-- prerequisite second-flow-x3-z7
theorem m15_mean_second_flow_x3_z7 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-22:ℝ)*(o.x t ^ 3 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-22:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-22:ℝ)*(o.x t ^ 3 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-22:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 3 * o.z u ^ 7))) ((-22:ℝ)*(o.x t ^ 3 * o.z t ^ 7)*((-o.x t+2*o.z t)+(-22:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x3_z7 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 3 * o.z u ^ 7)) = fun u => (-22:ℝ)*o.H u*(o.x u ^ 3 * o.z u ^ 7) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x3_z7 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x3_z7
-- end-independent-proof

-- independent-proof mean-second-flow-x4-z6
-- prerequisite second-flow-x4-z6
theorem m15_mean_second_flow_x4_z6 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-16:ℝ)*(o.x t ^ 4 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-16:ℝ)*(o.x t ^ 4 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 4 * o.z u ^ 6))) ((-16:ℝ)*(o.x t ^ 4 * o.z t ^ 6)*((-o.x t+2*o.z t)+(-16:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x4_z6 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 4 * o.z u ^ 6)) = fun u => (-16:ℝ)*o.H u*(o.x u ^ 4 * o.z u ^ 6) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x4_z6 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x4_z6
-- end-independent-proof

-- independent-proof mean-second-flow-x5-z5
-- prerequisite second-flow-x5-z5
theorem m15_mean_second_flow_x5_z5 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-10:ℝ)*(o.x t ^ 5 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-10:ℝ)*(o.x t ^ 5 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 5 * o.z u ^ 5))) ((-10:ℝ)*(o.x t ^ 5 * o.z t ^ 5)*((-o.x t+2*o.z t)+(-10:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x5_z5 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 5 * o.z u ^ 5)) = fun u => (-10:ℝ)*o.H u*(o.x u ^ 5 * o.z u ^ 5) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x5_z5 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x5_z5
-- end-independent-proof

-- independent-proof mean-second-flow-x6-z4
-- prerequisite second-flow-x6-z4
theorem m15_mean_second_flow_x6_z4 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (-4:ℝ)*(o.x t ^ 6 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (-4:ℝ)*(o.x t ^ 6 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 6 * o.z u ^ 4))) ((-4:ℝ)*(o.x t ^ 6 * o.z t ^ 4)*((-o.x t+2*o.z t)+(-4:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x6_z4 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 6 * o.z u ^ 4)) = fun u => (-4:ℝ)*o.H u*(o.x u ^ 6 * o.z u ^ 4) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x6_z4 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x6_z4
-- end-independent-proof

-- independent-proof mean-second-flow-x7-z3
-- prerequisite second-flow-x7-z3
theorem m15_mean_second_flow_x7_z3 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (2:ℝ)*(o.x t ^ 7 * o.z t ^ 3)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (2:ℝ)*(o.x t ^ 7 * o.z t ^ 3)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 7 * o.z u ^ 3))) ((2:ℝ)*(o.x t ^ 7 * o.z t ^ 3)*((-o.x t+2*o.z t)+(2:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x7_z3 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 7 * o.z u ^ 3)) = fun u => (2:ℝ)*o.H u*(o.x u ^ 7 * o.z u ^ 3) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x7_z3 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x7_z3
-- end-independent-proof

-- independent-proof mean-second-flow-x8-z2
-- prerequisite second-flow-x8-z2
theorem m15_mean_second_flow_x8_z2 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (8:ℝ)*(o.x t ^ 8 * o.z t ^ 2)*((-o.x t+2*o.z t)+(8:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (8:ℝ)*(o.x t ^ 8 * o.z t ^ 2)*((-o.x t+2*o.z t)+(8:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 8 * o.z u ^ 2))) ((8:ℝ)*(o.x t ^ 8 * o.z t ^ 2)*((-o.x t+2*o.z t)+(8:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x8_z2 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 8 * o.z u ^ 2)) = fun u => (8:ℝ)*o.H u*(o.x u ^ 8 * o.z u ^ 2) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x8_z2 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x8_z2
-- end-independent-proof

-- independent-proof mean-second-flow-x9-z1
-- prerequisite second-flow-x9-z1
theorem m15_mean_second_flow_x9_z1 (o : Orbit) :
    (∫ t in (0:ℝ)..o.T, (14:ℝ)*(o.x t ^ 9 * o.z t ^ 1)*((-o.x t+2*o.z t)+(14:ℝ)*(o.H t)^2)) = 0 := by
  have cx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
  have cz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
  have ch : Continuous o.H := continuous_iff_continuousAt.mpr fun t => (o.dH t).continuousAt
  have hi : IntervalIntegrable (fun t => (14:ℝ)*(o.x t ^ 9 * o.z t ^ 1)*((-o.x t+2*o.z t)+(14:ℝ)*(o.H t)^2)) volume 0 o.T := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (deriv (fun u => (o.x u ^ 9 * o.z u ^ 1))) ((14:ℝ)*(o.x t ^ 9 * o.z t ^ 1)*((-o.x t+2*o.z t)+(14:ℝ)*(o.H t)^2)) t := fun t _ => period_second_flow_x9_z1 o t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e : deriv (fun u => (o.x u ^ 9 * o.z u ^ 1)) = fun u => (14:ℝ)*o.H u*(o.x u ^ 9 * o.z u ^ 1) := by
    funext u
    exact (Manuscript15.PeriodicJetsV4.jet_flow_x9_z1 o.x o.z u (o.H u) (o.dx u) (o.dz u)).deriv
  simpa only [e, o.px, o.pz, o.ph, sub_self] using he

#print axioms Manuscript15.OrbitClosureV4.m15_mean_second_flow_x9_z1
-- end-independent-proof

-- independent-proof weighted-tail-order-21
-- prerequisite tail-order-21
theorem m15_weighted_tail_order_21 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 1 * p 20 + p 2 * p 19 + p 3 * p 18 + p 4 * p 17 + p 5 * p 16 + p 6 * p 15 + p 7 * p 14 + p 8 * p 13 + p 9 * p 12 + p 10 * p 11 + p 11 * p 10 + p 12 * p 9 + p 13 * p 8 + p 14 * p 7 + p 15 * p 6 + p 16 * p 5 + p 17 * p 4 + p 18 * p 3 + p 19 * p 2 + p 20 * p 1) * r^21| ≤ 20*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^21 ≤ |r|^20 := by
    rw [show 21 = 20 + 1 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_21 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_21
-- end-independent-proof

-- independent-proof weighted-tail-order-22
-- prerequisite tail-order-22
theorem m15_weighted_tail_order_22 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 2 * p 20 + p 3 * p 19 + p 4 * p 18 + p 5 * p 17 + p 6 * p 16 + p 7 * p 15 + p 8 * p 14 + p 9 * p 13 + p 10 * p 12 + p 11 * p 11 + p 12 * p 10 + p 13 * p 9 + p 14 * p 8 + p 15 * p 7 + p 16 * p 6 + p 17 * p 5 + p 18 * p 4 + p 19 * p 3 + p 20 * p 2) * r^22| ≤ 19*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^22 ≤ |r|^20 := by
    rw [show 22 = 20 + 2 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_22 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_22
-- end-independent-proof

-- independent-proof weighted-tail-order-23
-- prerequisite tail-order-23
theorem m15_weighted_tail_order_23 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 3 * p 20 + p 4 * p 19 + p 5 * p 18 + p 6 * p 17 + p 7 * p 16 + p 8 * p 15 + p 9 * p 14 + p 10 * p 13 + p 11 * p 12 + p 12 * p 11 + p 13 * p 10 + p 14 * p 9 + p 15 * p 8 + p 16 * p 7 + p 17 * p 6 + p 18 * p 5 + p 19 * p 4 + p 20 * p 3) * r^23| ≤ 18*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^23 ≤ |r|^20 := by
    rw [show 23 = 20 + 3 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_23 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_23
-- end-independent-proof

-- independent-proof weighted-tail-order-24
-- prerequisite tail-order-24
theorem m15_weighted_tail_order_24 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 4 * p 20 + p 5 * p 19 + p 6 * p 18 + p 7 * p 17 + p 8 * p 16 + p 9 * p 15 + p 10 * p 14 + p 11 * p 13 + p 12 * p 12 + p 13 * p 11 + p 14 * p 10 + p 15 * p 9 + p 16 * p 8 + p 17 * p 7 + p 18 * p 6 + p 19 * p 5 + p 20 * p 4) * r^24| ≤ 17*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^24 ≤ |r|^20 := by
    rw [show 24 = 20 + 4 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_24 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_24
-- end-independent-proof

-- independent-proof weighted-tail-order-25
-- prerequisite tail-order-25
theorem m15_weighted_tail_order_25 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 5 * p 20 + p 6 * p 19 + p 7 * p 18 + p 8 * p 17 + p 9 * p 16 + p 10 * p 15 + p 11 * p 14 + p 12 * p 13 + p 13 * p 12 + p 14 * p 11 + p 15 * p 10 + p 16 * p 9 + p 17 * p 8 + p 18 * p 7 + p 19 * p 6 + p 20 * p 5) * r^25| ≤ 16*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^25 ≤ |r|^20 := by
    rw [show 25 = 20 + 5 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_25 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_25
-- end-independent-proof

-- independent-proof weighted-tail-order-26
-- prerequisite tail-order-26
theorem m15_weighted_tail_order_26 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 6 * p 20 + p 7 * p 19 + p 8 * p 18 + p 9 * p 17 + p 10 * p 16 + p 11 * p 15 + p 12 * p 14 + p 13 * p 13 + p 14 * p 12 + p 15 * p 11 + p 16 * p 10 + p 17 * p 9 + p 18 * p 8 + p 19 * p 7 + p 20 * p 6) * r^26| ≤ 15*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^26 ≤ |r|^20 := by
    rw [show 26 = 20 + 6 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_26 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_26
-- end-independent-proof

-- independent-proof weighted-tail-order-27
-- prerequisite tail-order-27
theorem m15_weighted_tail_order_27 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 7 * p 20 + p 8 * p 19 + p 9 * p 18 + p 10 * p 17 + p 11 * p 16 + p 12 * p 15 + p 13 * p 14 + p 14 * p 13 + p 15 * p 12 + p 16 * p 11 + p 17 * p 10 + p 18 * p 9 + p 19 * p 8 + p 20 * p 7) * r^27| ≤ 14*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^27 ≤ |r|^20 := by
    rw [show 27 = 20 + 7 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_27 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_27
-- end-independent-proof

-- independent-proof weighted-tail-order-28
-- prerequisite tail-order-28
theorem m15_weighted_tail_order_28 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 8 * p 20 + p 9 * p 19 + p 10 * p 18 + p 11 * p 17 + p 12 * p 16 + p 13 * p 15 + p 14 * p 14 + p 15 * p 13 + p 16 * p 12 + p 17 * p 11 + p 18 * p 10 + p 19 * p 9 + p 20 * p 8) * r^28| ≤ 13*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^28 ≤ |r|^20 := by
    rw [show 28 = 20 + 8 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_28 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_28
-- end-independent-proof

-- independent-proof weighted-tail-order-29
-- prerequisite tail-order-29
theorem m15_weighted_tail_order_29 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 9 * p 20 + p 10 * p 19 + p 11 * p 18 + p 12 * p 17 + p 13 * p 16 + p 14 * p 15 + p 15 * p 14 + p 16 * p 13 + p 17 * p 12 + p 18 * p 11 + p 19 * p 10 + p 20 * p 9) * r^29| ≤ 12*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^29 ≤ |r|^20 := by
    rw [show 29 = 20 + 9 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_29 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_29
-- end-independent-proof

-- independent-proof weighted-tail-order-30
-- prerequisite tail-order-30
theorem m15_weighted_tail_order_30 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 10 * p 20 + p 11 * p 19 + p 12 * p 18 + p 13 * p 17 + p 14 * p 16 + p 15 * p 15 + p 16 * p 14 + p 17 * p 13 + p 18 * p 12 + p 19 * p 11 + p 20 * p 10) * r^30| ≤ 11*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^30 ≤ |r|^20 := by
    rw [show 30 = 20 + 10 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_30 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_30
-- end-independent-proof

-- independent-proof weighted-tail-order-31
-- prerequisite tail-order-31
theorem m15_weighted_tail_order_31 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 11 * p 20 + p 12 * p 19 + p 13 * p 18 + p 14 * p 17 + p 15 * p 16 + p 16 * p 15 + p 17 * p 14 + p 18 * p 13 + p 19 * p 12 + p 20 * p 11) * r^31| ≤ 10*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^31 ≤ |r|^20 := by
    rw [show 31 = 20 + 11 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_31 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_31
-- end-independent-proof

-- independent-proof weighted-tail-order-32
-- prerequisite tail-order-32
theorem m15_weighted_tail_order_32 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 12 * p 20 + p 13 * p 19 + p 14 * p 18 + p 15 * p 17 + p 16 * p 16 + p 17 * p 15 + p 18 * p 14 + p 19 * p 13 + p 20 * p 12) * r^32| ≤ 9*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^32 ≤ |r|^20 := by
    rw [show 32 = 20 + 12 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_32 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_32
-- end-independent-proof

-- independent-proof weighted-tail-order-33
-- prerequisite tail-order-33
theorem m15_weighted_tail_order_33 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 13 * p 20 + p 14 * p 19 + p 15 * p 18 + p 16 * p 17 + p 17 * p 16 + p 18 * p 15 + p 19 * p 14 + p 20 * p 13) * r^33| ≤ 8*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^33 ≤ |r|^20 := by
    rw [show 33 = 20 + 13 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_33 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_33
-- end-independent-proof

-- independent-proof weighted-tail-order-34
-- prerequisite tail-order-34
theorem m15_weighted_tail_order_34 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 14 * p 20 + p 15 * p 19 + p 16 * p 18 + p 17 * p 17 + p 18 * p 16 + p 19 * p 15 + p 20 * p 14) * r^34| ≤ 7*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^34 ≤ |r|^20 := by
    rw [show 34 = 20 + 14 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_34 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_34
-- end-independent-proof

-- independent-proof weighted-tail-order-35
-- prerequisite tail-order-35
theorem m15_weighted_tail_order_35 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 15 * p 20 + p 16 * p 19 + p 17 * p 18 + p 18 * p 17 + p 19 * p 16 + p 20 * p 15) * r^35| ≤ 6*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^35 ≤ |r|^20 := by
    rw [show 35 = 20 + 15 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_35 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_35
-- end-independent-proof

-- independent-proof weighted-tail-order-36
-- prerequisite tail-order-36
theorem m15_weighted_tail_order_36 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 16 * p 20 + p 17 * p 19 + p 18 * p 18 + p 19 * p 17 + p 20 * p 16) * r^36| ≤ 5*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^36 ≤ |r|^20 := by
    rw [show 36 = 20 + 16 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_36 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_36
-- end-independent-proof

-- independent-proof weighted-tail-order-37
-- prerequisite tail-order-37
theorem m15_weighted_tail_order_37 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 17 * p 20 + p 18 * p 19 + p 19 * p 18 + p 20 * p 17) * r^37| ≤ 4*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^37 ≤ |r|^20 := by
    rw [show 37 = 20 + 17 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_37 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_37
-- end-independent-proof

-- independent-proof weighted-tail-order-38
-- prerequisite tail-order-38
theorem m15_weighted_tail_order_38 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 18 * p 20 + p 19 * p 19 + p 20 * p 18) * r^38| ≤ 3*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^38 ≤ |r|^20 := by
    rw [show 38 = 20 + 18 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_38 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_38
-- end-independent-proof

-- independent-proof weighted-tail-order-39
-- prerequisite tail-order-39
theorem m15_weighted_tail_order_39 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 19 * p 20 + p 20 * p 19) * r^39| ≤ 2*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^39 ≤ |r|^20 := by
    rw [show 39 = 20 + 19 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_39 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_39
-- end-independent-proof

-- independent-proof weighted-tail-order-40
-- prerequisite tail-order-40
theorem m15_weighted_tail_order_40 (p : ℕ → ℝ) (B r : ℝ) (h : ∀ i, |p i| ≤ B) (hr : |r| ≤ 1) :
    |(p 20 * p 20) * r^40| ≤ 1*B^2*|r|^20 := by
  rw [abs_mul,abs_pow]
  have he : |r|^40 ≤ |r|^20 := by
    rw [show 40 = 20 + 20 by rfl, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
  exact mul_le_mul (period_tail_order_40 p B h) he (by positivity) (by positivity)

#print axioms Manuscript15.OrbitClosureV4.m15_weighted_tail_order_40
-- end-independent-proof

-- independent-proof positive-static-defect-1
-- prerequisite static-defect-1
theorem m15_positive_static_defect_1 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1)^2 - (1-5*t) := by
  rw [period_static_defect_1]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_1
-- end-independent-proof

-- independent-proof positive-static-defect-2
-- prerequisite static-defect-2
theorem m15_positive_static_defect_2 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2)^2 - (1-5*t) := by
  rw [period_static_defect_2]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_2
-- end-independent-proof

-- independent-proof positive-static-defect-3
-- prerequisite static-defect-3
theorem m15_positive_static_defect_3 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3)^2 - (1-5*t) := by
  rw [period_static_defect_3]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_3
-- end-independent-proof

-- independent-proof positive-static-defect-4
-- prerequisite static-defect-4
theorem m15_positive_static_defect_4 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4)^2 - (1-5*t) := by
  rw [period_static_defect_4]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_4
-- end-independent-proof

-- independent-proof positive-static-defect-5
-- prerequisite static-defect-5
theorem m15_positive_static_defect_5 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5)^2 - (1-5*t) := by
  rw [period_static_defect_5]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_5
-- end-independent-proof

-- independent-proof positive-static-defect-6
-- prerequisite static-defect-6
theorem m15_positive_static_defect_6 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6)^2 - (1-5*t) := by
  rw [period_static_defect_6]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_6
-- end-independent-proof

-- independent-proof positive-static-defect-7
-- prerequisite static-defect-7
theorem m15_positive_static_defect_7 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6 - (2578125/2048)*t^7)^2 - (1-5*t) := by
  rw [period_static_defect_7]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_7
-- end-independent-proof

-- independent-proof positive-static-defect-8
-- prerequisite static-defect-8
theorem m15_positive_static_defect_8 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6 - (2578125/2048)*t^7 - (167578125/32768)*t^8)^2 - (1-5*t) := by
  rw [period_static_defect_8]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_8
-- end-independent-proof

-- independent-proof positive-static-defect-9
-- prerequisite static-defect-9
theorem m15_positive_static_defect_9 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6 - (2578125/2048)*t^7 - (167578125/32768)*t^8 - (1396484375/65536)*t^9)^2 - (1-5*t) := by
  rw [period_static_defect_9]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_9
-- end-independent-proof

-- independent-proof positive-static-defect-10
-- prerequisite static-defect-10
theorem m15_positive_static_defect_10 (t : ℝ) (ht : 0 < t) :
    0 < (1 - (5/2)*t^1 - (25/8)*t^2 - (125/16)*t^3 - (3125/128)*t^4 - (21875/256)*t^5 - (328125/1024)*t^6 - (2578125/2048)*t^7 - (167578125/32768)*t^8 - (1396484375/65536)*t^9 - (23740234375/262144)*t^10)^2 - (1-5*t) := by
  rw [period_static_defect_10]
  positivity

#print axioms Manuscript15.OrbitClosureV4.m15_positive_static_defect_10
-- end-independent-proof

end Manuscript15.OrbitClosureV4
