import Mathlib

set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
namespace Manuscript15.PeriodicJetsV4

-- independent-proof flow-x0-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x t ^ 0 * z t ^ 1)) t := by
  convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z1
-- end-independent-proof

-- independent-proof boundary-x0-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 1))
      ((((-4:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x t ^ 0 * z t ^ 1)) t := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z1
-- end-independent-proof

-- independent-proof flow-x0-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x t ^ 0 * z t ^ 2)) t := by
  convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z2
-- end-independent-proof

-- independent-proof boundary-x0-z2
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 2))
      ((((-8:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 2)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x t ^ 0 * z t ^ 2)) t := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z2
-- end-independent-proof

-- independent-proof flow-x1-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x t ^ 1 * z t ^ 1)) t := by
  convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z1
-- end-independent-proof

-- independent-proof boundary-x1-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x1_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 1 * z u ^ 1))
      ((((-2:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 1 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x t ^ 1 * z t ^ 1)) t := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x1_z1
-- end-independent-proof

-- independent-proof flow-x0-z3
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x t ^ 0 * z t ^ 3)) t := by
  convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z3
-- end-independent-proof

-- independent-proof boundary-x0-z3
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 3))
      ((((-12:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 3)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x t ^ 0 * z t ^ 3)) t := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z3
-- end-independent-proof

-- independent-proof flow-x1-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x t ^ 1 * z t ^ 2)) t := by
  convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z2
-- end-independent-proof

-- independent-proof boundary-x1-z2
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x1_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 1 * z u ^ 2))
      ((((-6:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 1 * z t ^ 2)) t := by
  have hm : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x t ^ 1 * z t ^ 2)) t := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x1_z2
-- end-independent-proof

-- independent-proof flow-x2-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x2_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 2 * z u ^ 1) ((0:ℝ)*H*(x t ^ 2 * z t ^ 1)) t := by
  convert (hx.pow 2).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x2_z1
-- end-independent-proof

-- independent-proof boundary-x2-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x2_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 2 * z u ^ 1))
      ((((0:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 2 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 2 * z u ^ 1) ((0:ℝ)*H*(x t ^ 2 * z t ^ 1)) t := by
    convert (hx.pow 2).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x2_z1
-- end-independent-proof

-- independent-proof flow-x0-z4
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x t ^ 0 * z t ^ 4)) t := by
  convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z4
-- end-independent-proof

-- independent-proof boundary-x0-z4
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 4))
      ((((-16:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 4)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x t ^ 0 * z t ^ 4)) t := by
    convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z4
-- end-independent-proof

-- independent-proof flow-x1-z3
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x t ^ 1 * z t ^ 3)) t := by
  convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z3
-- end-independent-proof

-- independent-proof boundary-x1-z3
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x1_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 1 * z u ^ 3))
      ((((-10:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 1 * z t ^ 3)) t := by
  have hm : HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x t ^ 1 * z t ^ 3)) t := by
    convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x1_z3
-- end-independent-proof

-- independent-proof flow-x2-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x2_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x t ^ 2 * z t ^ 2)) t := by
  convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x2_z2
-- end-independent-proof

-- independent-proof boundary-x2-z2
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x2_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 2 * z u ^ 2))
      ((((-4:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 2 * z t ^ 2)) t := by
  have hm : HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x t ^ 2 * z t ^ 2)) t := by
    convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x2_z2
-- end-independent-proof

-- independent-proof flow-x3-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x3_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 3 * z u ^ 1) ((2:ℝ)*H*(x t ^ 3 * z t ^ 1)) t := by
  convert (hx.pow 3).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x3_z1
-- end-independent-proof

-- independent-proof boundary-x3-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x3_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 3 * z u ^ 1))
      ((((2:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 3 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 3 * z u ^ 1) ((2:ℝ)*H*(x t ^ 3 * z t ^ 1)) t := by
    convert (hx.pow 3).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x3_z1
-- end-independent-proof

-- independent-proof flow-x0-z5
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 5) ((-20:ℝ)*H*(x t ^ 0 * z t ^ 5)) t := by
  convert (hx.pow 0).mul (hz.pow 5) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z5
-- end-independent-proof

-- independent-proof boundary-x0-z5
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 5))
      ((((-20:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 5)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 5) ((-20:ℝ)*H*(x t ^ 0 * z t ^ 5)) t := by
    convert (hx.pow 0).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z5
-- end-independent-proof

-- independent-proof flow-x1-z4
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 4) ((-14:ℝ)*H*(x t ^ 1 * z t ^ 4)) t := by
  convert (hx.pow 1).mul (hz.pow 4) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z4
-- end-independent-proof

-- independent-proof boundary-x1-z4
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x1_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 1 * z u ^ 4))
      ((((-14:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 1 * z t ^ 4)) t := by
  have hm : HasDerivAt (fun u => x u ^ 1 * z u ^ 4) ((-14:ℝ)*H*(x t ^ 1 * z t ^ 4)) t := by
    convert (hx.pow 1).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x1_z4
-- end-independent-proof

-- independent-proof flow-x2-z3
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x2_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 2 * z u ^ 3) ((-8:ℝ)*H*(x t ^ 2 * z t ^ 3)) t := by
  convert (hx.pow 2).mul (hz.pow 3) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x2_z3
-- end-independent-proof

-- independent-proof boundary-x2-z3
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x2_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 2 * z u ^ 3))
      ((((-8:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 2 * z t ^ 3)) t := by
  have hm : HasDerivAt (fun u => x u ^ 2 * z u ^ 3) ((-8:ℝ)*H*(x t ^ 2 * z t ^ 3)) t := by
    convert (hx.pow 2).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x2_z3
-- end-independent-proof

-- independent-proof flow-x3-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x3_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 3 * z u ^ 2) ((-2:ℝ)*H*(x t ^ 3 * z t ^ 2)) t := by
  convert (hx.pow 3).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x3_z2
-- end-independent-proof

-- independent-proof boundary-x3-z2
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x3_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 3 * z u ^ 2))
      ((((-2:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 3 * z t ^ 2)) t := by
  have hm : HasDerivAt (fun u => x u ^ 3 * z u ^ 2) ((-2:ℝ)*H*(x t ^ 3 * z t ^ 2)) t := by
    convert (hx.pow 3).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x3_z2
-- end-independent-proof

-- independent-proof flow-x4-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x4_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 4 * z u ^ 1) ((4:ℝ)*H*(x t ^ 4 * z t ^ 1)) t := by
  convert (hx.pow 4).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x4_z1
-- end-independent-proof

-- independent-proof boundary-x4-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x4_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 4 * z u ^ 1))
      ((((4:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 4 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 4 * z u ^ 1) ((4:ℝ)*H*(x t ^ 4 * z t ^ 1)) t := by
    convert (hx.pow 4).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x4_z1
-- end-independent-proof

-- independent-proof flow-x0-z6
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 6) ((-24:ℝ)*H*(x t ^ 0 * z t ^ 6)) t := by
  convert (hx.pow 0).mul (hz.pow 6) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z6
-- end-independent-proof

-- independent-proof boundary-x0-z6
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 6))
      ((((-24:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 6)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 6) ((-24:ℝ)*H*(x t ^ 0 * z t ^ 6)) t := by
    convert (hx.pow 0).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z6
-- end-independent-proof

-- independent-proof flow-x1-z5
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 5) ((-18:ℝ)*H*(x t ^ 1 * z t ^ 5)) t := by
  convert (hx.pow 1).mul (hz.pow 5) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z5
-- end-independent-proof

-- independent-proof boundary-x1-z5
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x1_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 1 * z u ^ 5))
      ((((-18:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 1 * z t ^ 5)) t := by
  have hm : HasDerivAt (fun u => x u ^ 1 * z u ^ 5) ((-18:ℝ)*H*(x t ^ 1 * z t ^ 5)) t := by
    convert (hx.pow 1).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x1_z5
-- end-independent-proof

-- independent-proof flow-x2-z4
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x2_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 2 * z u ^ 4) ((-12:ℝ)*H*(x t ^ 2 * z t ^ 4)) t := by
  convert (hx.pow 2).mul (hz.pow 4) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x2_z4
-- end-independent-proof

-- independent-proof boundary-x2-z4
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x2_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 2 * z u ^ 4))
      ((((-12:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 2 * z t ^ 4)) t := by
  have hm : HasDerivAt (fun u => x u ^ 2 * z u ^ 4) ((-12:ℝ)*H*(x t ^ 2 * z t ^ 4)) t := by
    convert (hx.pow 2).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x2_z4
-- end-independent-proof

-- independent-proof flow-x3-z3
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x3_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 3 * z u ^ 3) ((-6:ℝ)*H*(x t ^ 3 * z t ^ 3)) t := by
  convert (hx.pow 3).mul (hz.pow 3) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x3_z3
-- end-independent-proof

-- independent-proof boundary-x3-z3
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x3_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 3 * z u ^ 3))
      ((((-6:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 3 * z t ^ 3)) t := by
  have hm : HasDerivAt (fun u => x u ^ 3 * z u ^ 3) ((-6:ℝ)*H*(x t ^ 3 * z t ^ 3)) t := by
    convert (hx.pow 3).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x3_z3
-- end-independent-proof

-- independent-proof flow-x4-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x4_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 4 * z u ^ 2) ((0:ℝ)*H*(x t ^ 4 * z t ^ 2)) t := by
  convert (hx.pow 4).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x4_z2
-- end-independent-proof

-- independent-proof boundary-x4-z2
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x4_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 4 * z u ^ 2))
      ((((0:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 4 * z t ^ 2)) t := by
  have hm : HasDerivAt (fun u => x u ^ 4 * z u ^ 2) ((0:ℝ)*H*(x t ^ 4 * z t ^ 2)) t := by
    convert (hx.pow 4).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x4_z2
-- end-independent-proof

-- independent-proof flow-x5-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x5_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 5 * z u ^ 1) ((6:ℝ)*H*(x t ^ 5 * z t ^ 1)) t := by
  convert (hx.pow 5).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x5_z1
-- end-independent-proof

-- independent-proof boundary-x5-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x5_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 5 * z u ^ 1))
      ((((6:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 5 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 5 * z u ^ 1) ((6:ℝ)*H*(x t ^ 5 * z t ^ 1)) t := by
    convert (hx.pow 5).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x5_z1
-- end-independent-proof

-- independent-proof flow-x0-z7
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z7 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 7) ((-28:ℝ)*H*(x t ^ 0 * z t ^ 7)) t := by
  convert (hx.pow 0).mul (hz.pow 7) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z7
-- end-independent-proof

-- independent-proof boundary-x0-z7
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z7 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 7))
      ((((-28:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 7)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 7) ((-28:ℝ)*H*(x t ^ 0 * z t ^ 7)) t := by
    convert (hx.pow 0).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z7
-- end-independent-proof

-- independent-proof flow-x1-z6
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 6) ((-22:ℝ)*H*(x t ^ 1 * z t ^ 6)) t := by
  convert (hx.pow 1).mul (hz.pow 6) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z6
-- end-independent-proof

-- independent-proof boundary-x1-z6
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x1_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 1 * z u ^ 6))
      ((((-22:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 1 * z t ^ 6)) t := by
  have hm : HasDerivAt (fun u => x u ^ 1 * z u ^ 6) ((-22:ℝ)*H*(x t ^ 1 * z t ^ 6)) t := by
    convert (hx.pow 1).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x1_z6
-- end-independent-proof

-- independent-proof flow-x2-z5
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x2_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 2 * z u ^ 5) ((-16:ℝ)*H*(x t ^ 2 * z t ^ 5)) t := by
  convert (hx.pow 2).mul (hz.pow 5) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x2_z5
-- end-independent-proof

-- independent-proof boundary-x2-z5
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x2_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 2 * z u ^ 5))
      ((((-16:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 2 * z t ^ 5)) t := by
  have hm : HasDerivAt (fun u => x u ^ 2 * z u ^ 5) ((-16:ℝ)*H*(x t ^ 2 * z t ^ 5)) t := by
    convert (hx.pow 2).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x2_z5
-- end-independent-proof

-- independent-proof flow-x3-z4
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x3_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 3 * z u ^ 4) ((-10:ℝ)*H*(x t ^ 3 * z t ^ 4)) t := by
  convert (hx.pow 3).mul (hz.pow 4) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x3_z4
-- end-independent-proof

-- independent-proof boundary-x3-z4
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x3_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 3 * z u ^ 4))
      ((((-10:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 3 * z t ^ 4)) t := by
  have hm : HasDerivAt (fun u => x u ^ 3 * z u ^ 4) ((-10:ℝ)*H*(x t ^ 3 * z t ^ 4)) t := by
    convert (hx.pow 3).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x3_z4
-- end-independent-proof

-- independent-proof flow-x4-z3
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x4_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 4 * z u ^ 3) ((-4:ℝ)*H*(x t ^ 4 * z t ^ 3)) t := by
  convert (hx.pow 4).mul (hz.pow 3) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x4_z3
-- end-independent-proof

-- independent-proof boundary-x4-z3
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x4_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 4 * z u ^ 3))
      ((((-4:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 4 * z t ^ 3)) t := by
  have hm : HasDerivAt (fun u => x u ^ 4 * z u ^ 3) ((-4:ℝ)*H*(x t ^ 4 * z t ^ 3)) t := by
    convert (hx.pow 4).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x4_z3
-- end-independent-proof

-- independent-proof flow-x5-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x5_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 5 * z u ^ 2) ((2:ℝ)*H*(x t ^ 5 * z t ^ 2)) t := by
  convert (hx.pow 5).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x5_z2
-- end-independent-proof

-- independent-proof boundary-x5-z2
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x5_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 5 * z u ^ 2))
      ((((2:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 5 * z t ^ 2)) t := by
  have hm : HasDerivAt (fun u => x u ^ 5 * z u ^ 2) ((2:ℝ)*H*(x t ^ 5 * z t ^ 2)) t := by
    convert (hx.pow 5).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x5_z2
-- end-independent-proof

-- independent-proof flow-x6-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x6_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 6 * z u ^ 1) ((8:ℝ)*H*(x t ^ 6 * z t ^ 1)) t := by
  convert (hx.pow 6).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x6_z1
-- end-independent-proof

-- independent-proof boundary-x6-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x6_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 6 * z u ^ 1))
      ((((8:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 6 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 6 * z u ^ 1) ((8:ℝ)*H*(x t ^ 6 * z t ^ 1)) t := by
    convert (hx.pow 6).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x6_z1
-- end-independent-proof

-- independent-proof flow-x0-z8
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z8 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 8) ((-32:ℝ)*H*(x t ^ 0 * z t ^ 8)) t := by
  convert (hx.pow 0).mul (hz.pow 8) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z8
-- end-independent-proof

-- independent-proof boundary-x0-z8
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z8 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 8))
      ((((-32:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 8)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 8) ((-32:ℝ)*H*(x t ^ 0 * z t ^ 8)) t := by
    convert (hx.pow 0).mul (hz.pow 8) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z8
-- end-independent-proof

-- independent-proof flow-x1-z7
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z7 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 7) ((-26:ℝ)*H*(x t ^ 1 * z t ^ 7)) t := by
  convert (hx.pow 1).mul (hz.pow 7) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z7
-- end-independent-proof

-- independent-proof boundary-x1-z7
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x1_z7 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 1 * z u ^ 7))
      ((((-26:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 1 * z t ^ 7)) t := by
  have hm : HasDerivAt (fun u => x u ^ 1 * z u ^ 7) ((-26:ℝ)*H*(x t ^ 1 * z t ^ 7)) t := by
    convert (hx.pow 1).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x1_z7
-- end-independent-proof

-- independent-proof flow-x2-z6
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x2_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 2 * z u ^ 6) ((-20:ℝ)*H*(x t ^ 2 * z t ^ 6)) t := by
  convert (hx.pow 2).mul (hz.pow 6) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x2_z6
-- end-independent-proof

-- independent-proof boundary-x2-z6
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x2_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 2 * z u ^ 6))
      ((((-20:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 2 * z t ^ 6)) t := by
  have hm : HasDerivAt (fun u => x u ^ 2 * z u ^ 6) ((-20:ℝ)*H*(x t ^ 2 * z t ^ 6)) t := by
    convert (hx.pow 2).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x2_z6
-- end-independent-proof

-- independent-proof flow-x3-z5
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x3_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 3 * z u ^ 5) ((-14:ℝ)*H*(x t ^ 3 * z t ^ 5)) t := by
  convert (hx.pow 3).mul (hz.pow 5) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x3_z5
-- end-independent-proof

-- independent-proof boundary-x3-z5
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x3_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 3 * z u ^ 5))
      ((((-14:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 3 * z t ^ 5)) t := by
  have hm : HasDerivAt (fun u => x u ^ 3 * z u ^ 5) ((-14:ℝ)*H*(x t ^ 3 * z t ^ 5)) t := by
    convert (hx.pow 3).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x3_z5
-- end-independent-proof

-- independent-proof flow-x4-z4
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x4_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 4 * z u ^ 4) ((-8:ℝ)*H*(x t ^ 4 * z t ^ 4)) t := by
  convert (hx.pow 4).mul (hz.pow 4) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x4_z4
-- end-independent-proof

-- independent-proof boundary-x4-z4
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x4_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 4 * z u ^ 4))
      ((((-8:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 4 * z t ^ 4)) t := by
  have hm : HasDerivAt (fun u => x u ^ 4 * z u ^ 4) ((-8:ℝ)*H*(x t ^ 4 * z t ^ 4)) t := by
    convert (hx.pow 4).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x4_z4
-- end-independent-proof

-- independent-proof flow-x5-z3
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x5_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 5 * z u ^ 3) ((-2:ℝ)*H*(x t ^ 5 * z t ^ 3)) t := by
  convert (hx.pow 5).mul (hz.pow 3) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x5_z3
-- end-independent-proof

-- independent-proof boundary-x5-z3
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x5_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 5 * z u ^ 3))
      ((((-2:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 5 * z t ^ 3)) t := by
  have hm : HasDerivAt (fun u => x u ^ 5 * z u ^ 3) ((-2:ℝ)*H*(x t ^ 5 * z t ^ 3)) t := by
    convert (hx.pow 5).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x5_z3
-- end-independent-proof

-- independent-proof flow-x6-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x6_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 6 * z u ^ 2) ((4:ℝ)*H*(x t ^ 6 * z t ^ 2)) t := by
  convert (hx.pow 6).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x6_z2
-- end-independent-proof

-- independent-proof boundary-x6-z2
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x6_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 6 * z u ^ 2))
      ((((4:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 6 * z t ^ 2)) t := by
  have hm : HasDerivAt (fun u => x u ^ 6 * z u ^ 2) ((4:ℝ)*H*(x t ^ 6 * z t ^ 2)) t := by
    convert (hx.pow 6).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x6_z2
-- end-independent-proof

-- independent-proof flow-x7-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x7_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 7 * z u ^ 1) ((10:ℝ)*H*(x t ^ 7 * z t ^ 1)) t := by
  convert (hx.pow 7).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x7_z1
-- end-independent-proof

-- independent-proof boundary-x7-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x7_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 7 * z u ^ 1))
      ((((10:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 7 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 7 * z u ^ 1) ((10:ℝ)*H*(x t ^ 7 * z t ^ 1)) t := by
    convert (hx.pow 7).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x7_z1
-- end-independent-proof

-- independent-proof flow-x0-z9
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z9 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 9) ((-36:ℝ)*H*(x t ^ 0 * z t ^ 9)) t := by
  convert (hx.pow 0).mul (hz.pow 9) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z9
-- end-independent-proof

-- independent-proof boundary-x0-z9
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x0_z9 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 0 * z u ^ 9))
      ((((-36:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 0 * z t ^ 9)) t := by
  have hm : HasDerivAt (fun u => x u ^ 0 * z u ^ 9) ((-36:ℝ)*H*(x t ^ 0 * z t ^ 9)) t := by
    convert (hx.pow 0).mul (hz.pow 9) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x0_z9
-- end-independent-proof

-- independent-proof flow-x1-z8
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z8 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 8) ((-30:ℝ)*H*(x t ^ 1 * z t ^ 8)) t := by
  convert (hx.pow 1).mul (hz.pow 8) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z8
-- end-independent-proof

-- independent-proof boundary-x1-z8
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x1_z8 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 1 * z u ^ 8))
      ((((-30:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 1 * z t ^ 8)) t := by
  have hm : HasDerivAt (fun u => x u ^ 1 * z u ^ 8) ((-30:ℝ)*H*(x t ^ 1 * z t ^ 8)) t := by
    convert (hx.pow 1).mul (hz.pow 8) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x1_z8
-- end-independent-proof

-- independent-proof flow-x2-z7
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x2_z7 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 2 * z u ^ 7) ((-24:ℝ)*H*(x t ^ 2 * z t ^ 7)) t := by
  convert (hx.pow 2).mul (hz.pow 7) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x2_z7
-- end-independent-proof

-- independent-proof boundary-x2-z7
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x2_z7 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 2 * z u ^ 7))
      ((((-24:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 2 * z t ^ 7)) t := by
  have hm : HasDerivAt (fun u => x u ^ 2 * z u ^ 7) ((-24:ℝ)*H*(x t ^ 2 * z t ^ 7)) t := by
    convert (hx.pow 2).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x2_z7
-- end-independent-proof

-- independent-proof flow-x3-z6
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x3_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 3 * z u ^ 6) ((-18:ℝ)*H*(x t ^ 3 * z t ^ 6)) t := by
  convert (hx.pow 3).mul (hz.pow 6) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x3_z6
-- end-independent-proof

-- independent-proof boundary-x3-z6
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x3_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 3 * z u ^ 6))
      ((((-18:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 3 * z t ^ 6)) t := by
  have hm : HasDerivAt (fun u => x u ^ 3 * z u ^ 6) ((-18:ℝ)*H*(x t ^ 3 * z t ^ 6)) t := by
    convert (hx.pow 3).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x3_z6
-- end-independent-proof

-- independent-proof flow-x4-z5
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x4_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 4 * z u ^ 5) ((-12:ℝ)*H*(x t ^ 4 * z t ^ 5)) t := by
  convert (hx.pow 4).mul (hz.pow 5) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x4_z5
-- end-independent-proof

-- independent-proof boundary-x4-z5
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x4_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 4 * z u ^ 5))
      ((((-12:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 4 * z t ^ 5)) t := by
  have hm : HasDerivAt (fun u => x u ^ 4 * z u ^ 5) ((-12:ℝ)*H*(x t ^ 4 * z t ^ 5)) t := by
    convert (hx.pow 4).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x4_z5
-- end-independent-proof

-- independent-proof flow-x5-z4
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x5_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 5 * z u ^ 4) ((-6:ℝ)*H*(x t ^ 5 * z t ^ 4)) t := by
  convert (hx.pow 5).mul (hz.pow 4) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x5_z4
-- end-independent-proof

-- independent-proof boundary-x5-z4
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x5_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 5 * z u ^ 4))
      ((((-6:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 5 * z t ^ 4)) t := by
  have hm : HasDerivAt (fun u => x u ^ 5 * z u ^ 4) ((-6:ℝ)*H*(x t ^ 5 * z t ^ 4)) t := by
    convert (hx.pow 5).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x5_z4
-- end-independent-proof

-- independent-proof flow-x6-z3
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x6_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 6 * z u ^ 3) ((0:ℝ)*H*(x t ^ 6 * z t ^ 3)) t := by
  convert (hx.pow 6).mul (hz.pow 3) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x6_z3
-- end-independent-proof

-- independent-proof boundary-x6-z3
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x6_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 6 * z u ^ 3))
      ((((0:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 6 * z t ^ 3)) t := by
  have hm : HasDerivAt (fun u => x u ^ 6 * z u ^ 3) ((0:ℝ)*H*(x t ^ 6 * z t ^ 3)) t := by
    convert (hx.pow 6).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x6_z3
-- end-independent-proof

-- independent-proof flow-x7-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x7_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 7 * z u ^ 2) ((6:ℝ)*H*(x t ^ 7 * z t ^ 2)) t := by
  convert (hx.pow 7).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x7_z2
-- end-independent-proof

-- independent-proof boundary-x7-z2
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x7_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 7 * z u ^ 2))
      ((((6:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 7 * z t ^ 2)) t := by
  have hm : HasDerivAt (fun u => x u ^ 7 * z u ^ 2) ((6:ℝ)*H*(x t ^ 7 * z t ^ 2)) t := by
    convert (hx.pow 7).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x7_z2
-- end-independent-proof

-- independent-proof flow-x8-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x8_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 8 * z u ^ 1) ((12:ℝ)*H*(x t ^ 8 * z t ^ 1)) t := by
  convert (hx.pow 8).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x8_z1
-- end-independent-proof

-- independent-proof boundary-x8-z1
-- Eq. 1482. Differentiate the boundary primitive and eliminate the squared Hubble rate.
theorem jet_boundary_x8_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t)
    (f : ℝ → ℝ) (hf : HasDerivAt f (-x t+2*z t) t) (he : f t=H)
    (hh : H^2=1-x t-z t) :
    HasDerivAt (fun u => f u * (x u ^ 8 * z u ^ 1))
      ((((12:ℝ)*(1-x t-z t))-x t+2*z t)*(x t ^ 8 * z t ^ 1)) t := by
  have hm : HasDerivAt (fun u => x u ^ 8 * z u ^ 1) ((12:ℝ)*H*(x t ^ 8 * z t ^ 1)) t := by
    convert (hx.pow 8).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [← hh]
  convert hf.mul hm using 1 <;> rw [he] <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_boundary_x8_z1
-- end-independent-proof

-- independent-proof flow-x0-z10
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x0_z10 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 0 * z u ^ 10) ((-40:ℝ)*H*(x t ^ 0 * z t ^ 10)) t := by
  convert (hx.pow 0).mul (hz.pow 10) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x0_z10
-- end-independent-proof

-- independent-proof flow-x1-z9
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x1_z9 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 1 * z u ^ 9) ((-34:ℝ)*H*(x t ^ 1 * z t ^ 9)) t := by
  convert (hx.pow 1).mul (hz.pow 9) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x1_z9
-- end-independent-proof

-- independent-proof flow-x2-z8
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x2_z8 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 2 * z u ^ 8) ((-28:ℝ)*H*(x t ^ 2 * z t ^ 8)) t := by
  convert (hx.pow 2).mul (hz.pow 8) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x2_z8
-- end-independent-proof

-- independent-proof flow-x3-z7
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x3_z7 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 3 * z u ^ 7) ((-22:ℝ)*H*(x t ^ 3 * z t ^ 7)) t := by
  convert (hx.pow 3).mul (hz.pow 7) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x3_z7
-- end-independent-proof

-- independent-proof flow-x4-z6
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x4_z6 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 4 * z u ^ 6) ((-16:ℝ)*H*(x t ^ 4 * z t ^ 6)) t := by
  convert (hx.pow 4).mul (hz.pow 6) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x4_z6
-- end-independent-proof

-- independent-proof flow-x5-z5
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x5_z5 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 5 * z u ^ 5) ((-10:ℝ)*H*(x t ^ 5 * z t ^ 5)) t := by
  convert (hx.pow 5).mul (hz.pow 5) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x5_z5
-- end-independent-proof

-- independent-proof flow-x6-z4
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x6_z4 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 6 * z u ^ 4) ((-4:ℝ)*H*(x t ^ 6 * z t ^ 4)) t := by
  convert (hx.pow 6).mul (hz.pow 4) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x6_z4
-- end-independent-proof

-- independent-proof flow-x7-z3
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x7_z3 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 7 * z u ^ 3) ((2:ℝ)*H*(x t ^ 7 * z t ^ 3)) t := by
  convert (hx.pow 7).mul (hz.pow 3) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x7_z3
-- end-independent-proof

-- independent-proof flow-x8-z2
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x8_z2 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 8 * z u ^ 2) ((8:ℝ)*H*(x t ^ 8 * z t ^ 2)) t := by
  convert (hx.pow 8).mul (hz.pow 2) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x8_z2
-- end-independent-proof

-- independent-proof flow-x9-z1
-- Prop. 15.16. Differentiate a basis monomial along the background.
theorem jet_flow_x9_z1 (x z : ℝ → ℝ) (t H : ℝ)
    (hx : HasDerivAt x (2*H*x t) t) (hz : HasDerivAt z (-4*H*z t) t) :
    HasDerivAt (fun u => x u ^ 9 * z u ^ 1) ((14:ℝ)*H*(x t ^ 9 * z t ^ 1)) t := by
  convert (hx.pow 9).mul (hz.pow 1) using 1 <;> norm_num <;> ring

#print axioms Manuscript15.PeriodicJetsV4.jet_flow_x9_z1
-- end-independent-proof

-- independent-proof leading-heat
-- Eqs. 1513 and 1477. Substitution of the linear heat moment after the gamma ratio derivative.
theorem jet_leading_heat (I V C : ℝ) (hv : V= -15*I) (hc : C=V/2) :
    C= -15/2*I := by
  rw [hc,hv]; ring

#print axioms Manuscript15.PeriodicJetsV4.jet_leading_heat
-- end-independent-proof

-- independent-proof density-p3
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p3 (x z : ℝ) :
    ((135/2)*x^1*z^1 + (1143/8)*z^2 + (-102)*z^1) -
      ((-12)*z^1 +
      (63/8)*z^2) =
      (45/2)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p3
-- end-independent-proof

-- independent-proof density-p5
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p5 (x z : ℝ) :
    ((1107/2)*x^1*z^1 + (-8055/4)*x^1*z^2 + (6417/2)*z^2 + (-43695/16)*z^3 + (-696)*z^1 + (-135/4)*x^2*z^1) -
      ((-48)*z^1 +
      (1251/14)*z^2 +
      (-5265/112)*z^3) =
      (-135/4)*((-2:ℝ)*(1-x-z)-x+2*z)*x^1*z^1 +
      (162)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 +
      (-7515/28)*((-8:ℝ)*(1-x-z)-x+2*z)*x^0*z^2 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p5
-- end-independent-proof

-- independent-proof density-p7
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p7 (x z : ℝ) :
    ((6723/2)*x^1*z^1 + (-163611/4)*x^1*z^2 + (40878)*z^2 + (-92628)*z^3 + (-3936)*z^1 + (915813/16)*x^1*z^3 + (7293483/128)*z^4 + (-1107/4)*x^2*z^1 + (15525/2)*x^2*z^2) -
      ((-192)*z^1 +
      (2988/7)*z^2 +
      (-58941/308)*z^3 +
      (-86103/1408)*z^4) =
      (-1107/4)*((-2:ℝ)*(1-x-z)-x+2*z)*x^1*z^1 +
      (3105/2)*((-6:ℝ)*(1-x-z)-x+2*z)*x^1*z^2 +
      (936)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 +
      (-121923/28)*((-8:ℝ)*(1-x-z)-x+2*z)*x^0*z^2 +
      (717093/176)*((-12:ℝ)*(1-x-z)-x+2*z)*x^0*z^3 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p7
-- end-independent-proof

-- independent-proof density-p9
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p9 (x z : ℝ) :
    ((36099/2)*x^1*z^1 + (-2209059/4)*x^1*z^2 + (431208)*z^2 + (-1996839)*z^3 + (-20352)*z^1 + (35462205/16)*x^1*z^3 + (49820103/16)*z^4 + (-63497115/32)*x^1*z^4 + (-394180425/256)*z^5 + (-6723/4)*x^2*z^1 + (710775/4)*x^2*z^2 + (-17529615/32)*x^2*z^3 + (-22275/2)*x^3*z^2) -
      ((-768)*z^1 +
      (11790/7)*z^2 +
      (-1053/77)*z^3 +
      (-260631/176)*z^4 +
      (136647/256)*z^5) =
      (-7425/2)*((-4:ℝ)*(1-x-z)-x+2*z)*x^2*z^2 +
      (-6723/4)*((-2:ℝ)*(1-x-z)-x+2*z)*x^1*z^1 +
      (130275/4)*((-6:ℝ)*(1-x-z)-x+2*z)*x^1*z^2 +
      (-1868535/32)*((-10:ℝ)*(1-x-z)-x+2*z)*x^1*z^3 +
      (4896)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 +
      (-1400517/28)*((-8:ℝ)*(1-x-z)-x+2*z)*x^0*z^2 +
      (10975365/88)*((-12:ℝ)*(1-x-z)-x+2*z)*x^0*z^3 +
      (-2738313/32)*((-16:ℝ)*(1-x-z)-x+2*z)*x^0*z^4 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p9
-- end-independent-proof

-- independent-proof density-p11
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p11 (x z : ℝ) :
    ((181251/2)*x^1*z^1 + (-27671931/4)*x^1*z^2 + (4537440)*z^2 + (-43073136)*z^3 + (-99840)*z^1 + (1084517829/16)*x^1*z^3 + (1113130269/8)*z^4 + (-5503886091/32)*x^1*z^4 + (-11336128767/64)*z^5 + (30916570293/256)*x^1*z^5 + (78765846579/1024)*z^6 + (-36099/4)*x^2*z^1 + (2977317)*x^2*z^2 + (-1019402091/32)*x^2*z^3 + (1607129505/32)*x^2*z^4 + (-338580)*x^3*z^2 + (68298795/16)*x^3*z^3 + (123525/32)*x^4*z^2) -
      ((-3072)*z^1 +
      (190926/35)*z^2 +
      (3205656/385)*z^3 +
      (-849278277/40040)*z^4 +
      (66246417/4940)*z^5 +
      (-5496074613/1770496)*z^6) =
      (123525/32)*((-2:ℝ)*(1-x-z)-x+2*z)*x^3*z^2 +
      (-1764585/16)*((-4:ℝ)*(1-x-z)-x+2*z)*x^2*z^2 +
      (68051745/112)*((-8:ℝ)*(1-x-z)-x+2*z)*x^2*z^3 +
      (-36099/4)*((-2:ℝ)*(1-x-z)-x+2*z)*x^1*z^1 +
      (10144683/20)*((-6:ℝ)*(1-x-z)-x+2*z)*x^1*z^2 +
      (-655417953/224)*((-10:ℝ)*(1-x-z)-x+2*z)*x^1*z^3 +
      (9888871635/2912)*((-14:ℝ)*(1-x-z)-x+2*z)*x^1*z^4 +
      (24192)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 +
      (-76769577/140)*((-8:ℝ)*(1-x-z)-x+2*z)*x^0*z^2 +
      (9650133099/3080)*((-12:ℝ)*(1-x-z)-x+2*z)*x^0*z^3 +
      (-86721410241/14560)*((-16:ℝ)*(1-x-z)-x+2*z)*x^0*z^4 +
      (1547632327383/442624)*((-20:ℝ)*(1-x-z)-x+2*z)*x^0*z^5 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p11
-- end-independent-proof

-- independent-proof density-p13
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p13 (x z : ℝ) :
    ((872451/2)*x^1*z^1 + (-367762131/4)*x^1*z^2 + (53288064)*z^2 + (-1141634160)*z^3 + (-473088)*z^1 + (36336418749/16)*x^1*z^3 + (7410289536)*z^4 + (-425195585739/32)*x^1*z^4 + (-153231624369/8)*z^5 + (6529516881201/256)*x^1*z^5 + (5398517050731/256)*z^6 + (-7714676761785/512)*x^1*z^6 + (-16940625659055/2048)*z^7 + (-181251/4)*x^2*z^1 + (189063585/4)*x^2*z^2 + (-48116986551/32)*x^2*z^3 + (59672348379/8)*x^2*z^4 + (-4183453560825/512)*x^2*z^5 + (-14279571/2)*x^3*z^2 + (1487639925/4)*x^3*z^3 + (-41137009515/32)*x^3*z^4 + (2260305/16)*x^4*z^2 + (-1669914225/64)*x^4*z^3) -
      ((-12288)*z^1 +
      (418158/35)*z^2 +
      (35260488/385)*z^3 +
      (-3947314923/20020)*z^4 +
      (561180215043/3695120)*z^5 +
      (-109048820902821/1903725824)*z^6 +
      (103556582325/8808448)*z^7) =
      (2260305/16)*((-2:ℝ)*(1-x-z)-x+2*z)*x^3*z^2 +
      (-333982845/64)*((-6:ℝ)*(1-x-z)-x+2*z)*x^3*z^3 +
      (-18285993/8)*((-4:ℝ)*(1-x-z)-x+2*z)*x^2*z^2 +
      (10881088425/224)*((-8:ℝ)*(1-x-z)-x+2*z)*x^2*z^3 +
      (-39801078135/352)*((-12:ℝ)*(1-x-z)-x+2*z)*x^2*z^4 +
      (-181251/4)*((-2:ℝ)*(1-x-z)-x+2*z)*x^1*z^1 +
      (152491599/20)*((-6:ℝ)*(1-x-z)-x+2*z)*x^1*z^2 +
      (-27410905737/224)*((-10:ℝ)*(1-x-z)-x+2*z)*x^1*z^3 +
      (6919436505321/16016)*((-14:ℝ)*(1-x-z)-x+2*z)*x^1*z^4 +
      (-37102547666835/95744)*((-18:ℝ)*(1-x-z)-x+2*z)*x^1*z^5 +
      (115200)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 +
      (-920236041/140)*((-8:ℝ)*(1-x-z)-x+2*z)*x^0*z^2 +
      (276171947307/3080)*((-12:ℝ)*(1-x-z)-x+2*z)*x^0*z^3 +
      (-61613148310353/160160)*((-16:ℝ)*(1-x-z)-x+2*z)*x^0*z^4 +
      (1581637954909455/2586584)*((-20:ℝ)*(1-x-z)-x+2*z)*x^0*z^5 +
      (-700593601117095/2202112)*((-24:ℝ)*(1-x-z)-x+2*z)*x^0*z^6 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p13
-- end-independent-proof

-- independent-proof density-p15
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p15 (x z : ℝ) :
    ((4079619/2)*x^1*z^1 + (-5323348971/4)*x^1*z^2 + (716004864)*z^2 + (-36191840256)*z^3 + (-2187264)*z^1 + (1331499438837/16)*x^1*z^3 + (451991098782)*z^4 + (-32601811236507/32)*x^1*z^4 + (-4238429174829/2)*z^5 + (1034285804132769/256)*x^1*z^5 + (142030648654929/32)*z^6 + (-3125147813342541/512)*x^1*z^6 + (-1081107504261207/256)*z^7 + (6286681604862369/2048)*x^1*z^7 + (48780080812094643/32768)*z^8 + (-872451/4)*x^2*z^1 + (1510160679/2)*x^2*z^2 + (-2140076726163/32)*x^2*z^3 + (25627995371223/32)*x^2*z^4 + (-1256976241754445/512)*x^2*z^5 + (130299527481507/64)*x^2*z^6 + (-131468994)*x^3*z^2 + (353646805707/16)*x^3*z^3 + (-254388054546)*x^3*z^4 + (60222310573725/128)*x^3*z^5 + (105114591/32)*x^4*z^2 + (-85854834225/32)*x^4*z^3 + (6806445059925/256)*x^4*z^4 + (4761700425/64)*x^5*z^3) -
      ((-49152)*z^1 +
      (-373266/35)*z^2 +
      (268933284/385)*z^3 +
      (-4086735957/2860)*z^4 +
      (1126378241091/923780)*z^5 +
      (-49289064212871/67990208)*z^6 +
      (1145296383417/2202112)*z^7 +
      (-7857738477/32768)*z^8) =
      (1587233475/64)*((-4:ℝ)*(1-x-z)-x+2*z)*x^4*z^3 +
      (105114591/32)*((-2:ℝ)*(1-x-z)-x+2*z)*x^3*z^2 +
      (-16536073455/32)*((-6:ℝ)*(1-x-z)-x+2*z)*x^3*z^3 +
      (752039050725/256)*((-10:ℝ)*(1-x-z)-x+2*z)*x^3*z^4 +
      (-666129771/16)*((-4:ℝ)*(1-x-z)-x+2*z)*x^2*z^2 +
      (2712753180)*((-8:ℝ)*(1-x-z)-x+2*z)*x^2*z^3 +
      (-28272321377703/1408)*((-12:ℝ)*(1-x-z)-x+2*z)*x^2*z^4 +
      (3714005084625/128)*((-16:ℝ)*(1-x-z)-x+2*z)*x^2*z^5 +
      (-872451/4)*((-2:ℝ)*(1-x-z)-x+2*z)*x^1*z^1 +
      (2354191587/20)*((-6:ℝ)*(1-x-z)-x+2*z)*x^1*z^2 +
      (-159735372759/32)*((-10:ℝ)*(1-x-z)-x+2*z)*x^1*z^3 +
      (23442761719593/572)*((-14:ℝ)*(1-x-z)-x+2*z)*x^1*z^4 +
      (-9628829082571527/95744)*((-18:ℝ)*(1-x-z)-x+2*z)*x^1*z^5 +
      (2306511469521/32)*((-22:ℝ)*(1-x-z)-x+2*z)*x^1*z^6 +
      (534528)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 +
      (-12474146313/140)*((-8:ℝ)*(1-x-z)-x+2*z)*x^0*z^2 +
      (1294389372213/440)*((-12:ℝ)*(1-x-z)-x+2*z)*x^0*z^3 +
      (-587454598190547/22880)*((-16:ℝ)*(1-x-z)-x+2*z)*x^0*z^4 +
      (244921047792804459/2956096)*((-20:ℝ)*(1-x-z)-x+2*z)*x^0*z^5 +
      (-240002248473874323/2202112)*((-24:ℝ)*(1-x-z)-x+2*z)*x^0*z^6 +
      (101625184728819/2048)*((-28:ℝ)*(1-x-z)-x+2*z)*x^0*z^7 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p15
-- end-independent-proof

-- independent-proof density-p17
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p17 (x z : ℝ) :
    ((18677763/2)*x^1*z^1 + (-81682786755/4)*x^1*z^2 + (10576668672)*z^2 + (-1246189600512)*z^3 + (-9928704)*z^1 + (50105605778541/16)*x^1*z^3 + (28763786839824)*z^4 + (-2414379453854571/32)*x^1*z^4 + (-229413331905255)*z^5 + (141083464203889137/256)*x^1*z^5 + (6502879966553685/8)*z^6 + (-819654111229222341/512)*x^1*z^6 + (-11262268496330145/8)*z^7 + (4030748816472492273/2048)*x^1*z^7 + (2391881319843439635/2048)*z^8 + (-3503344192020310275/4096)*x^1*z^8 + (-24329938743394892325/65536)*z^9 + (-4079619/4)*x^2*z^1 + (48690319131/4)*x^2*z^2 + (-90342720372015/32)*x^2*z^3 + (1166871708045801/16)*x^2*z^4 + (-241584963898265829/512)*x^2*z^5 + (519899041333830591/512)*x^2*z^6 + (-2748714897128061015/4096)*x^2*z^7 + (-4544449515/2)*x^3*z^2 + (1095895052712)*x^3*z^3 + (-1013326124904819/32)*x^3*z^4 + (2698008861728565/16)*x^3*z^5 + (-26380023412379805/128)*x^3*z^6 + (507402387/8)*x^4*z^2 + (-10989549331335/64)*x^4*z^3 + (760476278334015/128)*x^4*z^4 + (-10686083949294975/512)*x^4*z^5 + (509925129975/64)*x^5*z^3 + (-46227784033125/128)*x^5*z^4 + (-4709212425/128)*x^6*z^3) -
      ((-196608)*z^1 +
      (-12331026/35)*z^2 +
      (156361104/35)*z^3 +
      (-174717270459/20020)*z^4 +
      (7620781924341/923780)*z^5 +
      (-697830746013711/67990208)*z^6 +
      (51280125427386/2860165)*z^7 +
      (-776304767028447/42219520)*z^8 +
      (1478566157293179/193003520)*z^9) =
      (-4709212425/128)*((-2:ℝ)*(1-x-z)-x+2*z)*x^5*z^3 +
      (84202652925/32)*((-4:ℝ)*(1-x-z)-x+2*z)*x^4*z^3 +
      (-46208947183425/896)*((-8:ℝ)*(1-x-z)-x+2*z)*x^4*z^4 +
      (507402387/8)*((-2:ℝ)*(1-x-z)-x+2*z)*x^3*z^2 +
      (-2063185621587/64)*((-6:ℝ)*(1-x-z)-x+2*z)*x^3*z^3 +
      (548835147242145/896)*((-10:ℝ)*(1-x-z)-x+2*z)*x^3*z^4 +
      (-5611863827517525/3584)*((-14:ℝ)*(1-x-z)-x+2*z)*x^3*z^5 +
      (-2860498881/4)*((-4:ℝ)*(1-x-z)-x+2*z)*x^2*z^2 +
      (28870966383831/224)*((-8:ℝ)*(1-x-z)-x+2*z)*x^2*z^3 +
      (-11326851617647869/4928)*((-12:ℝ)*(1-x-z)-x+2*z)*x^2*z^4 +
      (16648126812477675/1792)*((-16:ℝ)*(1-x-z)-x+2*z)*x^2*z^5 +
      (-162212708576588535/17024)*((-20:ℝ)*(1-x-z)-x+2*z)*x^2*z^6 +
      (-4079619/4)*((-2:ℝ)*(1-x-z)-x+2*z)*x^1*z^1 +
      (37248323607/20)*((-6:ℝ)*(1-x-z)-x+2*z)*x^1*z^2 +
      (-44496687101049/224)*((-10:ℝ)*(1-x-z)-x+2*z)*x^1*z^3 +
      (54280663515472365/16016)*((-14:ℝ)*(1-x-z)-x+2*z)*x^1*z^4 +
      (-11473294200997765905/670208)*((-18:ℝ)*(1-x-z)-x+2*z)*x^1*z^5 +
      (2132487479597031243/68096)*((-22:ℝ)*(1-x-z)-x+2*z)*x^1*z^6 +
      (-50276266896022757271/2723840)*((-26:ℝ)*(1-x-z)-x+2*z)*x^1*z^7 +
      (2433024)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 +
      (-184842399753/140)*((-8:ℝ)*(1-x-z)-x+2*z)*x^0*z^2 +
      (28769790919761/280)*((-12:ℝ)*(1-x-z)-x+2*z)*x^0*z^3 +
      (-273526313269933089/160160)*((-16:ℝ)*(1-x-z)-x+2*z)*x^0*z^4 +
      (205553110305376775241/20692672)*((-20:ℝ)*(1-x-z)-x+2*z)*x^0*z^5 +
      (-7252712112940651265409/292880896)*((-24:ℝ)*(1-x-z)-x+2*z)*x^0*z^6 +
      (18578935242580305933/680960)*((-28:ℝ)*(1-x-z)-x+2*z)*x^0*z^7 +
      (-131712630657838447041/12062720)*((-32:ℝ)*(1-x-z)-x+2*z)*x^0*z^8 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p17
-- end-independent-proof

-- independent-proof density-p19
-- Prop. 15.16. Pointwise odd density minus the printed moment polynomial as a sum of boundary derivatives.
theorem jet_density_p19 (x z : ℝ) :
    ((84148227/2)*x^1*z^1 + (-1288971777627/4)*x^1*z^2 + (163931185152)*z^2 + (-44173130821632)*z^3 + (-44433408)*z^1 + (1880288333561637/16)*x^1*z^3 + (1844681307496992)*z^4 + (-172315547912072763/32)*x^1*z^4 + (-24180926819383044)*z^5 + (17510123416705675713/256)*x^1*z^5 + (546252184442970765/4)*z^6 + (-174834328114307684637/512)*x^1*z^6 + (-6145878122960113125/16)*z^7 + (1583022626674446194073/2048)*x^1*z^7 + (577668353751837336771/1024)*z^8 + (-3266149733189820451899/4096)*x^1*z^8 + (-6776840463287994807525/16384)*z^9 + (19944824461958300403573/65536)*x^1*z^9 + (31313213464921521996969/262144)*z^10 + (-18677763/4)*x^2*z^1 + (196689652866)*x^2*z^2 + (-3644996284110987/32)*x^2*z^3 + (191389243345047837/32)*x^2*z^4 + (-37438472889613698525/512)*x^2*z^5 + (78877878385620950559/256)*x^2*z^6 + (-2065732159196107615635/4096)*x^2*z^7 + (1130393433882742570143/4096)*x^2*z^8 + (-37982338236)*x^3*z^2 + (780019956845235/16)*x^3*z^3 + (-25188905840584941/8)*x^3*z^4 + (4665357450194249133/128)*x^3*z^5 + (-7555167226013780169/64)*x^3*z^6 + (217559699839358567865/2048)*x^3*z^7 + (35833417065/32)*x^4*z^2 + (-8814590974719)*x^4*z^3 + (203497102565141463/256)*x^4*z^4 + (-2129091078268424925/256)*x^4*z^5 + (65744026303397704515/4096)*x^4*z^6 + (16614401262165/32)*x^5*z^3 + (-10910315459562795/128)*x^5*z^4 + (346426311311241525/512)*x^5*z^5 + (-507623531175/128)*x^6*z^3 + (85735900031625/32)*x^6*z^4) -
      ((-786432)*z^1 +
      (-103292946/35)*z^2 +
      (9828312444/385)*z^3 +
      (-942562038699/20020)*z^4 +
      (56356040722851/923780)*z^5 +
      (-91806873429270177/475931456)*z^6 +
      (20871597271679829/38630800)*z^7 +
      (-1923279978334722072201/2222661708800)*z^8 +
      (148403828377562311394001/195594230374400)*z^9 +
      (-47215471353048375651/163484794880)*z^10) =
      (-507623531175/128)*((-2:ℝ)*(1-x-z)-x+2*z)*x^5*z^3 +
      (17147180006325/32)*((-6:ℝ)*(1-x-z)-x+2*z)*x^5*z^4 +
      (10907059664385/64)*((-4:ℝ)*(1-x-z)-x+2*z)*x^4*z^3 +
      (-10496752645286295/896)*((-8:ℝ)*(1-x-z)-x+2*z)*x^4*z^4 +
      (344231472270431925/5632)*((-12:ℝ)*(1-x-z)-x+2*z)*x^4*z^5 +
      (35833417065/32)*((-2:ℝ)*(1-x-z)-x+2*z)*x^3*z^2 +
      (-130126395931119/80)*((-6:ℝ)*(1-x-z)-x+2*z)*x^3*z^3 +
      (139411032178643649/1792)*((-10:ℝ)*(1-x-z)-x+2*z)*x^3*z^4 +
      (-147173005609347593475/256256)*((-14:ℝ)*(1-x-z)-x+2*z)*x^3*z^5 +
      (684630364443086374065/765952)*((-18:ℝ)*(1-x-z)-x+2*z)*x^3*z^6 +
      (-190627998237/16)*((-4:ℝ)*(1-x-z)-x+2*z)*x^2*z^2 +
      (3118983074468811/560)*((-8:ℝ)*(1-x-z)-x+2*z)*x^2*z^3 +
      (-10562214840884334423/49280)*((-12:ℝ)*(1-x-z)-x+2*z)*x^2*z^4 +
      (586699517128288996161/320320)*((-16:ℝ)*(1-x-z)-x+2*z)*x^2*z^5 +
      (-3233160253237619804587101/662165504)*((-20:ℝ)*(1-x-z)-x+2*z)*x^2*z^6 +
      (33837360225529188450105/8808448)*((-24:ℝ)*(1-x-z)-x+2*z)*x^2*z^7 +
      (-18677763/4)*((-2:ℝ)*(1-x-z)-x+2*z)*x^1*z^1 +
      (596130613227/20)*((-6:ℝ)*(1-x-z)-x+2*z)*x^1*z^2 +
      (-8621230777013781/1120)*((-10:ℝ)*(1-x-z)-x+2*z)*x^1*z^3 +
      (10328009472201818889/40040)*((-14:ℝ)*(1-x-z)-x+2*z)*x^1*z^4 +
      (-104592726215931774149073/43563520)*((-18:ℝ)*(1-x-z)-x+2*z)*x^1*z^5 +
      (6995845164815702527226553/827706880)*((-22:ℝ)*(1-x-z)-x+2*z)*x^1*z^6 +
      (-9281482158764961709935707043/761490329600)*((-26:ℝ)*(1-x-z)-x+2*z)*x^1*z^7 +
      (3102279427402157994779583/510889984)*((-30:ℝ)*(1-x-z)-x+2*z)*x^1*z^8 +
      (10911744)*((-4:ℝ)*(1-x-z)-x+2*z)*x^0*z^1 +
      (-2867701653513/140)*((-8:ℝ)*(1-x-z)-x+2*z)*x^0*z^2 +
      (11285202266112771/3080)*((-12:ℝ)*(1-x-z)-x+2*z)*x^0*z^3 +
      (-17951783656217778189/160160)*((-16:ℝ)*(1-x-z)-x+2*z)*x^0*z^4 +
      (114654830130242954772273/103463360)*((-20:ℝ)*(1-x-z)-x+2*z)*x^0*z^5 +
      (-12712281108073141117687407/2719608320)*((-24:ℝ)*(1-x-z)-x+2*z)*x^0*z^6 +
      (255046258023652838052531207/27196083200)*((-28:ℝ)*(1-x-z)-x+2*z)*x^0*z^7 +
      (-864244474345644159134361773187/97797115187200)*((-32:ℝ)*(1-x-z)-x+2*z)*x^0*z^8 +
      (128475849069384565387158603/40871198720)*((-36:ℝ)*(1-x-z)-x+2*z)*x^0*z^9 := by
  ring

#print axioms Manuscript15.PeriodicJetsV4.jet_density_p19
-- end-independent-proof

-- independent-proof primitive-p2
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p2 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (15/4)*(x u ^ 0 * z u ^ 1))
      (H*((-15)*z s ^1)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [show H*((-15)*z s ^1) =
      (15/4)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) by ring]
  exact (m0.const_mul (15/4:ℝ))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p2
-- end-independent-proof

-- independent-proof primitive-p4
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p4 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-135/4)*(x u ^ 1 * z u ^ 1) +
      (-459/8)*(x u ^ 0 * z u ^ 2) +
      (51)*(x u ^ 0 * z u ^ 1))
      (H*((135/2)*x s ^1*z s ^1 + (459)*z s ^2 + (-204)*z s ^1)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [show H*((135/2)*x s ^1*z s ^1 + (459)*z s ^2 + (-204)*z s ^1) =
      (-135/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (-459/8)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (51)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) by ring]
  exact (((m0.const_mul (-135/4:ℝ)).add (m1.const_mul (-459/8:ℝ))).add (m2.const_mul (51:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p4
-- end-independent-proof

-- independent-proof primitive-p6
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p6 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-1107/4)*(x u ^ 1 * z u ^ 1) +
      (3015/4)*(x u ^ 1 * z u ^ 2) +
      (-4887/4)*(x u ^ 0 * z u ^ 2) +
      (900)*(x u ^ 0 * z u ^ 3) +
      (348)*(x u ^ 0 * z u ^ 1))
      (H*((1107/2)*x s ^1*z s ^1 + (-9045/2)*x s ^1*z s ^2 + (9774)*z s ^2 + (-10800)*z s ^3 + (-1392)*z s ^1)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) s := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m3 : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) s := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m4 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  rw [show H*((1107/2)*x s ^1*z s ^1 + (-9045/2)*x s ^1*z s ^2 + (9774)*z s ^2 + (-10800)*z s ^3 + (-1392)*z s ^1) =
      (-1107/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (3015/4)*((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) +
      (-4887/4)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (900)*((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) +
      (348)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) by ring]
  exact (((((m0.const_mul (-1107/4:ℝ)).add (m1.const_mul (3015/4:ℝ))).add (m2.const_mul (-4887/4:ℝ))).add (m3.const_mul (900:ℝ))).add (m4.const_mul (348:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p6
-- end-independent-proof

-- independent-proof primitive-p8
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p8 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-6723/4)*(x u ^ 1 * z u ^ 1) +
      (59733/4)*(x u ^ 1 * z u ^ 2) +
      (-15228)*(x u ^ 0 * z u ^ 2) +
      (119457/4)*(x u ^ 0 * z u ^ 3) +
      (1968)*(x u ^ 0 * z u ^ 1) +
      (-18144)*(x u ^ 1 * z u ^ 3) +
      (-268299/16)*(x u ^ 0 * z u ^ 4) +
      (-20925/8)*(x u ^ 2 * z u ^ 2))
      (H*((6723/2)*x s ^1*z s ^1 + (-179199/2)*x s ^1*z s ^2 + (121824)*z s ^2 + (-358371)*z s ^3 + (-7872)*z s ^1 + (181440)*x s ^1*z s ^3 + (268299)*z s ^4 + (20925/2)*x s ^2*z s ^2)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) s := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m3 : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) s := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m4 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m5 : HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) s := by
    convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m6 : HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) s := by
    convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m7 : HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) s := by
    convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [show H*((6723/2)*x s ^1*z s ^1 + (-179199/2)*x s ^1*z s ^2 + (121824)*z s ^2 + (-358371)*z s ^3 + (-7872)*z s ^1 + (181440)*x s ^1*z s ^3 + (268299)*z s ^4 + (20925/2)*x s ^2*z s ^2) =
      (-6723/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (59733/4)*((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) +
      (-15228)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (119457/4)*((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) +
      (1968)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) +
      (-18144)*((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) +
      (-268299/16)*((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) +
      (-20925/8)*((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) by ring]
  exact ((((((((m0.const_mul (-6723/4:ℝ)).add (m1.const_mul (59733/4:ℝ))).add (m2.const_mul (-15228:ℝ))).add (m3.const_mul (119457/4:ℝ))).add (m4.const_mul (1968:ℝ))).add (m5.const_mul (-18144:ℝ))).add (m6.const_mul (-268299/16:ℝ))).add (m7.const_mul (-20925/8:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p8
-- end-independent-proof

-- independent-proof primitive-p10
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p10 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-36099/4)*(x u ^ 1 * z u ^ 1) +
      (847233/4)*(x u ^ 1 * z u ^ 2) +
      (-165348)*(x u ^ 0 * z u ^ 2) +
      (690363)*(x u ^ 0 * z u ^ 3) +
      (10176)*(x u ^ 0 * z u ^ 1) +
      (-1542969/2)*(x u ^ 1 * z u ^ 3) +
      (-1019061)*(x u ^ 0 * z u ^ 4) +
      (2624805/4)*(x u ^ 1 * z u ^ 4) +
      (1946835/4)*(x u ^ 0 * z u ^ 5) +
      (-1078515/16)*(x u ^ 2 * z u ^ 2) +
      (3079215/16)*(x u ^ 2 * z u ^ 3) +
      (70875/16)*(x u ^ 3 * z u ^ 2))
      (H*((36099/2)*x s ^1*z s ^1 + (-2541699/2)*x s ^1*z s ^2 + (1322784)*z s ^2 + (-8284356)*z s ^3 + (-40704)*z s ^1 + (7714845)*x s ^1*z s ^3 + (16304976)*z s ^4 + (-18373635/2)*x s ^1*z s ^4 + (-9734175)*z s ^5 + (1078515/4)*x s ^2*z s ^2 + (-3079215/2)*x s ^2*z s ^3 + (-70875/8)*x s ^3*z s ^2)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) s := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m3 : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) s := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m4 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m5 : HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) s := by
    convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m6 : HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) s := by
    convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m7 : HasDerivAt (fun u => x u ^ 1 * z u ^ 4) ((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) s := by
    convert (hx.pow 1).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m8 : HasDerivAt (fun u => x u ^ 0 * z u ^ 5) ((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) s := by
    convert (hx.pow 0).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m9 : HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) s := by
    convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m10 : HasDerivAt (fun u => x u ^ 2 * z u ^ 3) ((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) s := by
    convert (hx.pow 2).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m11 : HasDerivAt (fun u => x u ^ 3 * z u ^ 2) ((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) s := by
    convert (hx.pow 3).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  rw [show H*((36099/2)*x s ^1*z s ^1 + (-2541699/2)*x s ^1*z s ^2 + (1322784)*z s ^2 + (-8284356)*z s ^3 + (-40704)*z s ^1 + (7714845)*x s ^1*z s ^3 + (16304976)*z s ^4 + (-18373635/2)*x s ^1*z s ^4 + (-9734175)*z s ^5 + (1078515/4)*x s ^2*z s ^2 + (-3079215/2)*x s ^2*z s ^3 + (-70875/8)*x s ^3*z s ^2) =
      (-36099/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (847233/4)*((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) +
      (-165348)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (690363)*((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) +
      (10176)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) +
      (-1542969/2)*((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) +
      (-1019061)*((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) +
      (2624805/4)*((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) +
      (1946835/4)*((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) +
      (-1078515/16)*((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) +
      (3079215/16)*((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) +
      (70875/16)*((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) by ring]
  exact ((((((((((((m0.const_mul (-36099/4:ℝ)).add (m1.const_mul (847233/4:ℝ))).add (m2.const_mul (-165348:ℝ))).add (m3.const_mul (690363:ℝ))).add (m4.const_mul (10176:ℝ))).add (m5.const_mul (-1542969/2:ℝ))).add (m6.const_mul (-1019061:ℝ))).add (m7.const_mul (2624805/4:ℝ))).add (m8.const_mul (1946835/4:ℝ))).add (m9.const_mul (-1078515/16:ℝ))).add (m10.const_mul (3079215/16:ℝ))).add (m11.const_mul (70875/16:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p10
-- end-independent-proof

-- independent-proof primitive-p12
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p12 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-181251/4)*(x u ^ 1 * z u ^ 1) +
      (11577645/4)*(x u ^ 1 * z u ^ 2) +
      (-1870560)*(x u ^ 0 * z u ^ 2) +
      (17257032)*(x u ^ 0 * z u ^ 3) +
      (49920)*(x u ^ 0 * z u ^ 1) +
      (-110988387/4)*(x u ^ 1 * z u ^ 3) +
      (-443374155/8)*(x u ^ 0 * z u ^ 4) +
      (139854843/2)*(x u ^ 1 * z u ^ 4) +
      (281644695/4)*(x u ^ 0 * z u ^ 5) +
      (-97777125/2)*(x u ^ 1 * z u ^ 5) +
      (-61079427/2)*(x u ^ 0 * z u ^ 6) +
      (-5065821/4)*(x u ^ 2 * z u ^ 2) +
      (214406595/16)*(x u ^ 2 * z u ^ 3) +
      (-334576575/16)*(x u ^ 2 * z u ^ 4) +
      (1204875/8)*(x u ^ 3 * z u ^ 2) +
      (-29839185/16)*(x u ^ 3 * z u ^ 3))
      (H*((181251/2)*x s ^1*z s ^1 + (-34732935/2)*x s ^1*z s ^2 + (14964480)*z s ^2 + (-207084384)*z s ^3 + (-199680)*z s ^1 + (554941935/2)*x s ^1*z s ^3 + (886748310)*z s ^4 + (-978983901)*x s ^1*z s ^4 + (-1408223475)*z s ^5 + (879994125)*x s ^1*z s ^5 + (732953124)*z s ^6 + (5065821)*x s ^2*z s ^2 + (-214406595/2)*x s ^2*z s ^3 + (1003729725/4)*x s ^2*z s ^4 + (-1204875/4)*x s ^3*z s ^2 + (89517555/8)*x s ^3*z s ^3)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) s := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m3 : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) s := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m4 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m5 : HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) s := by
    convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m6 : HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) s := by
    convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m7 : HasDerivAt (fun u => x u ^ 1 * z u ^ 4) ((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) s := by
    convert (hx.pow 1).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m8 : HasDerivAt (fun u => x u ^ 0 * z u ^ 5) ((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) s := by
    convert (hx.pow 0).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m9 : HasDerivAt (fun u => x u ^ 1 * z u ^ 5) ((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) s := by
    convert (hx.pow 1).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m10 : HasDerivAt (fun u => x u ^ 0 * z u ^ 6) ((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) s := by
    convert (hx.pow 0).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m11 : HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) s := by
    convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m12 : HasDerivAt (fun u => x u ^ 2 * z u ^ 3) ((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) s := by
    convert (hx.pow 2).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m13 : HasDerivAt (fun u => x u ^ 2 * z u ^ 4) ((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) s := by
    convert (hx.pow 2).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m14 : HasDerivAt (fun u => x u ^ 3 * z u ^ 2) ((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) s := by
    convert (hx.pow 3).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m15 : HasDerivAt (fun u => x u ^ 3 * z u ^ 3) ((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) s := by
    convert (hx.pow 3).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [show H*((181251/2)*x s ^1*z s ^1 + (-34732935/2)*x s ^1*z s ^2 + (14964480)*z s ^2 + (-207084384)*z s ^3 + (-199680)*z s ^1 + (554941935/2)*x s ^1*z s ^3 + (886748310)*z s ^4 + (-978983901)*x s ^1*z s ^4 + (-1408223475)*z s ^5 + (879994125)*x s ^1*z s ^5 + (732953124)*z s ^6 + (5065821)*x s ^2*z s ^2 + (-214406595/2)*x s ^2*z s ^3 + (1003729725/4)*x s ^2*z s ^4 + (-1204875/4)*x s ^3*z s ^2 + (89517555/8)*x s ^3*z s ^3) =
      (-181251/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (11577645/4)*((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) +
      (-1870560)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (17257032)*((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) +
      (49920)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) +
      (-110988387/4)*((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) +
      (-443374155/8)*((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) +
      (139854843/2)*((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) +
      (281644695/4)*((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) +
      (-97777125/2)*((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) +
      (-61079427/2)*((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) +
      (-5065821/4)*((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) +
      (214406595/16)*((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) +
      (-334576575/16)*((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) +
      (1204875/8)*((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) +
      (-29839185/16)*((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) by ring]
  exact ((((((((((((((((m0.const_mul (-181251/4:ℝ)).add (m1.const_mul (11577645/4:ℝ))).add (m2.const_mul (-1870560:ℝ))).add (m3.const_mul (17257032:ℝ))).add (m4.const_mul (49920:ℝ))).add (m5.const_mul (-110988387/4:ℝ))).add (m6.const_mul (-443374155/8:ℝ))).add (m7.const_mul (139854843/2:ℝ))).add (m8.const_mul (281644695/4:ℝ))).add (m9.const_mul (-97777125/2:ℝ))).add (m10.const_mul (-61079427/2:ℝ))).add (m11.const_mul (-5065821/4:ℝ))).add (m12.const_mul (214406595/16:ℝ))).add (m13.const_mul (-334576575/16:ℝ))).add (m14.const_mul (1204875/8:ℝ))).add (m15.const_mul (-29839185/16:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p12
-- end-independent-proof

-- independent-proof primitive-p14
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p14 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-872451/4)*(x u ^ 1 * z u ^ 1) +
      (167055705/4)*(x u ^ 1 * z u ^ 2) +
      (-23861952)*(x u ^ 0 * z u ^ 2) +
      (518836896)*(x u ^ 0 * z u ^ 3) +
      (236544)*(x u ^ 0 * z u ^ 1) +
      (-1046291904)*(x u ^ 1 * z u ^ 3) +
      (-3388189041)*(x u ^ 0 * z u ^ 4) +
      (24550611165/4)*(x u ^ 1 * z u ^ 4) +
      (35061580053/4)*(x u ^ 0 * z u ^ 5) +
      (-47046699531/4)*(x u ^ 1 * z u ^ 5) +
      (-9640595214)*(x u ^ 0 * z u ^ 6) +
      (27715915395/4)*(x u ^ 1 * z u ^ 6) +
      (26427123585/7)*(x u ^ 0 * z u ^ 7) +
      (-348979077/16)*(x u ^ 2 * z u ^ 2) +
      (11250556317/16)*(x u ^ 2 * z u ^ 3) +
      (-13930370685/4)*(x u ^ 2 * z u ^ 4) +
      (15189991965/4)*(x u ^ 2 * z u ^ 5) +
      (54077625/16)*(x u ^ 3 * z u ^ 2) +
      (-2828424015/16)*(x u ^ 3 * z u ^ 3) +
      (9712205775/16)*(x u ^ 3 * z u ^ 4) +
      (201696075/16)*(x u ^ 4 * z u ^ 3))
      (H*((872451/2)*x s ^1*z s ^1 + (-501167115/2)*x s ^1*z s ^2 + (190895616)*z s ^2 + (-6226042752)*z s ^3 + (-946176)*z s ^1 + (10462919040)*x s ^1*z s ^3 + (54211024656)*z s ^4 + (-171854278155/2)*x s ^1*z s ^4 + (-175307900265)*z s ^5 + (423420295779/2)*x s ^1*z s ^5 + (231374285136)*z s ^6 + (-304875069345/2)*x s ^1*z s ^6 + (-105708494340)*z s ^7 + (348979077/4)*x s ^2*z s ^2 + (-11250556317/2)*x s ^2*z s ^3 + (41791112055)*x s ^2*z s ^4 + (-60759967860)*x s ^2*z s ^5 + (-54077625/8)*x s ^3*z s ^2 + (8485272045/8)*x s ^3*z s ^3 + (-48561028875/8)*x s ^3*z s ^4 + (-201696075/4)*x s ^4*z s ^3)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) s := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m3 : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) s := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m4 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m5 : HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) s := by
    convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m6 : HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) s := by
    convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m7 : HasDerivAt (fun u => x u ^ 1 * z u ^ 4) ((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) s := by
    convert (hx.pow 1).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m8 : HasDerivAt (fun u => x u ^ 0 * z u ^ 5) ((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) s := by
    convert (hx.pow 0).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m9 : HasDerivAt (fun u => x u ^ 1 * z u ^ 5) ((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) s := by
    convert (hx.pow 1).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m10 : HasDerivAt (fun u => x u ^ 0 * z u ^ 6) ((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) s := by
    convert (hx.pow 0).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m11 : HasDerivAt (fun u => x u ^ 1 * z u ^ 6) ((-22:ℝ)*H*(x s ^ 1 * z s ^ 6)) s := by
    convert (hx.pow 1).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m12 : HasDerivAt (fun u => x u ^ 0 * z u ^ 7) ((-28:ℝ)*H*(x s ^ 0 * z s ^ 7)) s := by
    convert (hx.pow 0).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m13 : HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) s := by
    convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m14 : HasDerivAt (fun u => x u ^ 2 * z u ^ 3) ((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) s := by
    convert (hx.pow 2).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m15 : HasDerivAt (fun u => x u ^ 2 * z u ^ 4) ((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) s := by
    convert (hx.pow 2).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m16 : HasDerivAt (fun u => x u ^ 2 * z u ^ 5) ((-16:ℝ)*H*(x s ^ 2 * z s ^ 5)) s := by
    convert (hx.pow 2).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m17 : HasDerivAt (fun u => x u ^ 3 * z u ^ 2) ((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) s := by
    convert (hx.pow 3).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m18 : HasDerivAt (fun u => x u ^ 3 * z u ^ 3) ((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) s := by
    convert (hx.pow 3).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m19 : HasDerivAt (fun u => x u ^ 3 * z u ^ 4) ((-10:ℝ)*H*(x s ^ 3 * z s ^ 4)) s := by
    convert (hx.pow 3).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m20 : HasDerivAt (fun u => x u ^ 4 * z u ^ 3) ((-4:ℝ)*H*(x s ^ 4 * z s ^ 3)) s := by
    convert (hx.pow 4).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [show H*((872451/2)*x s ^1*z s ^1 + (-501167115/2)*x s ^1*z s ^2 + (190895616)*z s ^2 + (-6226042752)*z s ^3 + (-946176)*z s ^1 + (10462919040)*x s ^1*z s ^3 + (54211024656)*z s ^4 + (-171854278155/2)*x s ^1*z s ^4 + (-175307900265)*z s ^5 + (423420295779/2)*x s ^1*z s ^5 + (231374285136)*z s ^6 + (-304875069345/2)*x s ^1*z s ^6 + (-105708494340)*z s ^7 + (348979077/4)*x s ^2*z s ^2 + (-11250556317/2)*x s ^2*z s ^3 + (41791112055)*x s ^2*z s ^4 + (-60759967860)*x s ^2*z s ^5 + (-54077625/8)*x s ^3*z s ^2 + (8485272045/8)*x s ^3*z s ^3 + (-48561028875/8)*x s ^3*z s ^4 + (-201696075/4)*x s ^4*z s ^3) =
      (-872451/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (167055705/4)*((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) +
      (-23861952)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (518836896)*((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) +
      (236544)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) +
      (-1046291904)*((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) +
      (-3388189041)*((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) +
      (24550611165/4)*((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) +
      (35061580053/4)*((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) +
      (-47046699531/4)*((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) +
      (-9640595214)*((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) +
      (27715915395/4)*((-22:ℝ)*H*(x s ^ 1 * z s ^ 6)) +
      (26427123585/7)*((-28:ℝ)*H*(x s ^ 0 * z s ^ 7)) +
      (-348979077/16)*((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) +
      (11250556317/16)*((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) +
      (-13930370685/4)*((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) +
      (15189991965/4)*((-16:ℝ)*H*(x s ^ 2 * z s ^ 5)) +
      (54077625/16)*((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) +
      (-2828424015/16)*((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) +
      (9712205775/16)*((-10:ℝ)*H*(x s ^ 3 * z s ^ 4)) +
      (201696075/16)*((-4:ℝ)*H*(x s ^ 4 * z s ^ 3)) by ring]
  exact (((((((((((((((((((((m0.const_mul (-872451/4:ℝ)).add (m1.const_mul (167055705/4:ℝ))).add (m2.const_mul (-23861952:ℝ))).add (m3.const_mul (518836896:ℝ))).add (m4.const_mul (236544:ℝ))).add (m5.const_mul (-1046291904:ℝ))).add (m6.const_mul (-3388189041:ℝ))).add (m7.const_mul (24550611165/4:ℝ))).add (m8.const_mul (35061580053/4:ℝ))).add (m9.const_mul (-47046699531/4:ℝ))).add (m10.const_mul (-9640595214:ℝ))).add (m11.const_mul (27715915395/4:ℝ))).add (m12.const_mul (26427123585/7:ℝ))).add (m13.const_mul (-348979077/16:ℝ))).add (m14.const_mul (11250556317/16:ℝ))).add (m15.const_mul (-13930370685/4:ℝ))).add (m16.const_mul (15189991965/4:ℝ))).add (m17.const_mul (54077625/16:ℝ))).add (m18.const_mul (-2828424015/16:ℝ))).add (m19.const_mul (9712205775/16:ℝ))).add (m20.const_mul (201696075/16:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p14
-- end-independent-proof

-- independent-proof primitive-p16
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p16 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-4079619/4)*(x u ^ 1 * z u ^ 1) +
      (2549048805/4)*(x u ^ 1 * z u ^ 2) +
      (-340180992)*(x u ^ 0 * z u ^ 2) +
      (17478493632)*(x u ^ 0 * z u ^ 3) +
      (1093632)*(x u ^ 0 * z u ^ 1) +
      (-161611003413/4)*(x u ^ 1 * z u ^ 3) +
      (-218345237820)*(x u ^ 0 * z u ^ 4) +
      (987804550305/2)*(x u ^ 1 * z u ^ 4) +
      (1020436500447)*(x u ^ 0 * z u ^ 5) +
      (-1950166077615)*(x u ^ 1 * z u ^ 5) +
      (-17034027019551/8)*(x u ^ 0 * z u ^ 6) +
      (5866434166527/2)*(x u ^ 1 * z u ^ 6) +
      (8075539391013/4)*(x u ^ 0 * z u ^ 7) +
      (-1469299543740)*(x u ^ 1 * z u ^ 7) +
      (-22702980748059/32)*(x u ^ 0 * z u ^ 8) +
      (-2916466155/8)*(x u ^ 2 * z u ^ 2) +
      (522361999575/16)*(x u ^ 2 * z u ^ 3) +
      (-1558816381485/4)*(x u ^ 2 * z u ^ 4) +
      (9504923420385/8)*(x u ^ 2 * z u ^ 5) +
      (-15682877000883/16)*(x u ^ 2 * z u ^ 6) +
      (256780125/4)*(x u ^ 3 * z u ^ 2) +
      (-86803280235/8)*(x u ^ 3 * z u ^ 3) +
      (994189003353/8)*(x u ^ 3 * z u ^ 4) +
      (-3653340587415/16)*(x u ^ 3 * z u ^ 5) +
      (42374163825/32)*(x u ^ 4 * z u ^ 3) +
      (-417338156925/32)*(x u ^ 4 * z u ^ 4) +
      (-1181472075/32)*(x u ^ 5 * z u ^ 3))
      (H*((4079619/2)*x s ^1*z s ^1 + (-7647146415/2)*x s ^1*z s ^2 + (2721447936)*z s ^2 + (-209741923584)*z s ^3 + (-4374528)*z s ^1 + (808055017065/2)*x s ^1*z s ^3 + (3493523805120)*z s ^4 + (-6914631852135)*x s ^1*z s ^4 + (-20408730008940)*z s ^5 + (35102989397070)*x s ^1*z s ^5 + (51102081058653)*z s ^6 + (-64530775831797)*x s ^1*z s ^6 + (-56528775737091)*z s ^7 + (38201788137240)*x s ^1*z s ^7 + (22702980748059)*z s ^8 + (2916466155/2)*x s ^2*z s ^2 + (-522361999575/2)*x s ^2*z s ^3 + (4676449144455)*x s ^2*z s ^4 + (-19009846840770)*x s ^2*z s ^5 + (78414385004415/4)*x s ^2*z s ^6 + (-256780125/2)*x s ^3*z s ^2 + (260409840705/4)*x s ^3*z s ^3 + (-4970945016765/4)*x s ^3*z s ^4 + (25573384111905/8)*x s ^3*z s ^5 + (-42374163825/8)*x s ^4*z s ^3 + (417338156925/4)*x s ^4*z s ^4 + (1181472075/16)*x s ^5*z s ^3)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) s := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m3 : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) s := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m4 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m5 : HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) s := by
    convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m6 : HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) s := by
    convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m7 : HasDerivAt (fun u => x u ^ 1 * z u ^ 4) ((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) s := by
    convert (hx.pow 1).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m8 : HasDerivAt (fun u => x u ^ 0 * z u ^ 5) ((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) s := by
    convert (hx.pow 0).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m9 : HasDerivAt (fun u => x u ^ 1 * z u ^ 5) ((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) s := by
    convert (hx.pow 1).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m10 : HasDerivAt (fun u => x u ^ 0 * z u ^ 6) ((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) s := by
    convert (hx.pow 0).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m11 : HasDerivAt (fun u => x u ^ 1 * z u ^ 6) ((-22:ℝ)*H*(x s ^ 1 * z s ^ 6)) s := by
    convert (hx.pow 1).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m12 : HasDerivAt (fun u => x u ^ 0 * z u ^ 7) ((-28:ℝ)*H*(x s ^ 0 * z s ^ 7)) s := by
    convert (hx.pow 0).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m13 : HasDerivAt (fun u => x u ^ 1 * z u ^ 7) ((-26:ℝ)*H*(x s ^ 1 * z s ^ 7)) s := by
    convert (hx.pow 1).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m14 : HasDerivAt (fun u => x u ^ 0 * z u ^ 8) ((-32:ℝ)*H*(x s ^ 0 * z s ^ 8)) s := by
    convert (hx.pow 0).mul (hz.pow 8) using 1 <;> norm_num <;> ring
  have m15 : HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) s := by
    convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m16 : HasDerivAt (fun u => x u ^ 2 * z u ^ 3) ((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) s := by
    convert (hx.pow 2).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m17 : HasDerivAt (fun u => x u ^ 2 * z u ^ 4) ((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) s := by
    convert (hx.pow 2).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m18 : HasDerivAt (fun u => x u ^ 2 * z u ^ 5) ((-16:ℝ)*H*(x s ^ 2 * z s ^ 5)) s := by
    convert (hx.pow 2).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m19 : HasDerivAt (fun u => x u ^ 2 * z u ^ 6) ((-20:ℝ)*H*(x s ^ 2 * z s ^ 6)) s := by
    convert (hx.pow 2).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m20 : HasDerivAt (fun u => x u ^ 3 * z u ^ 2) ((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) s := by
    convert (hx.pow 3).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m21 : HasDerivAt (fun u => x u ^ 3 * z u ^ 3) ((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) s := by
    convert (hx.pow 3).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m22 : HasDerivAt (fun u => x u ^ 3 * z u ^ 4) ((-10:ℝ)*H*(x s ^ 3 * z s ^ 4)) s := by
    convert (hx.pow 3).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m23 : HasDerivAt (fun u => x u ^ 3 * z u ^ 5) ((-14:ℝ)*H*(x s ^ 3 * z s ^ 5)) s := by
    convert (hx.pow 3).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m24 : HasDerivAt (fun u => x u ^ 4 * z u ^ 3) ((-4:ℝ)*H*(x s ^ 4 * z s ^ 3)) s := by
    convert (hx.pow 4).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m25 : HasDerivAt (fun u => x u ^ 4 * z u ^ 4) ((-8:ℝ)*H*(x s ^ 4 * z s ^ 4)) s := by
    convert (hx.pow 4).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m26 : HasDerivAt (fun u => x u ^ 5 * z u ^ 3) ((-2:ℝ)*H*(x s ^ 5 * z s ^ 3)) s := by
    convert (hx.pow 5).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  rw [show H*((4079619/2)*x s ^1*z s ^1 + (-7647146415/2)*x s ^1*z s ^2 + (2721447936)*z s ^2 + (-209741923584)*z s ^3 + (-4374528)*z s ^1 + (808055017065/2)*x s ^1*z s ^3 + (3493523805120)*z s ^4 + (-6914631852135)*x s ^1*z s ^4 + (-20408730008940)*z s ^5 + (35102989397070)*x s ^1*z s ^5 + (51102081058653)*z s ^6 + (-64530775831797)*x s ^1*z s ^6 + (-56528775737091)*z s ^7 + (38201788137240)*x s ^1*z s ^7 + (22702980748059)*z s ^8 + (2916466155/2)*x s ^2*z s ^2 + (-522361999575/2)*x s ^2*z s ^3 + (4676449144455)*x s ^2*z s ^4 + (-19009846840770)*x s ^2*z s ^5 + (78414385004415/4)*x s ^2*z s ^6 + (-256780125/2)*x s ^3*z s ^2 + (260409840705/4)*x s ^3*z s ^3 + (-4970945016765/4)*x s ^3*z s ^4 + (25573384111905/8)*x s ^3*z s ^5 + (-42374163825/8)*x s ^4*z s ^3 + (417338156925/4)*x s ^4*z s ^4 + (1181472075/16)*x s ^5*z s ^3) =
      (-4079619/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (2549048805/4)*((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) +
      (-340180992)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (17478493632)*((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) +
      (1093632)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) +
      (-161611003413/4)*((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) +
      (-218345237820)*((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) +
      (987804550305/2)*((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) +
      (1020436500447)*((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) +
      (-1950166077615)*((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) +
      (-17034027019551/8)*((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) +
      (5866434166527/2)*((-22:ℝ)*H*(x s ^ 1 * z s ^ 6)) +
      (8075539391013/4)*((-28:ℝ)*H*(x s ^ 0 * z s ^ 7)) +
      (-1469299543740)*((-26:ℝ)*H*(x s ^ 1 * z s ^ 7)) +
      (-22702980748059/32)*((-32:ℝ)*H*(x s ^ 0 * z s ^ 8)) +
      (-2916466155/8)*((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) +
      (522361999575/16)*((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) +
      (-1558816381485/4)*((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) +
      (9504923420385/8)*((-16:ℝ)*H*(x s ^ 2 * z s ^ 5)) +
      (-15682877000883/16)*((-20:ℝ)*H*(x s ^ 2 * z s ^ 6)) +
      (256780125/4)*((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) +
      (-86803280235/8)*((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) +
      (994189003353/8)*((-10:ℝ)*H*(x s ^ 3 * z s ^ 4)) +
      (-3653340587415/16)*((-14:ℝ)*H*(x s ^ 3 * z s ^ 5)) +
      (42374163825/32)*((-4:ℝ)*H*(x s ^ 4 * z s ^ 3)) +
      (-417338156925/32)*((-8:ℝ)*H*(x s ^ 4 * z s ^ 4)) +
      (-1181472075/32)*((-2:ℝ)*H*(x s ^ 5 * z s ^ 3)) by ring]
  exact (((((((((((((((((((((((((((m0.const_mul (-4079619/4:ℝ)).add (m1.const_mul (2549048805/4:ℝ))).add (m2.const_mul (-340180992:ℝ))).add (m3.const_mul (17478493632:ℝ))).add (m4.const_mul (1093632:ℝ))).add (m5.const_mul (-161611003413/4:ℝ))).add (m6.const_mul (-218345237820:ℝ))).add (m7.const_mul (987804550305/2:ℝ))).add (m8.const_mul (1020436500447:ℝ))).add (m9.const_mul (-1950166077615:ℝ))).add (m10.const_mul (-17034027019551/8:ℝ))).add (m11.const_mul (5866434166527/2:ℝ))).add (m12.const_mul (8075539391013/4:ℝ))).add (m13.const_mul (-1469299543740:ℝ))).add (m14.const_mul (-22702980748059/32:ℝ))).add (m15.const_mul (-2916466155/8:ℝ))).add (m16.const_mul (522361999575/16:ℝ))).add (m17.const_mul (-1558816381485/4:ℝ))).add (m18.const_mul (9504923420385/8:ℝ))).add (m19.const_mul (-15682877000883/16:ℝ))).add (m20.const_mul (256780125/4:ℝ))).add (m21.const_mul (-86803280235/8:ℝ))).add (m22.const_mul (994189003353/8:ℝ))).add (m23.const_mul (-3653340587415/16:ℝ))).add (m24.const_mul (42374163825/32:ℝ))).add (m25.const_mul (-417338156925/32:ℝ))).add (m26.const_mul (-1181472075/32:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p16
-- end-independent-proof

-- independent-proof primitive-p18
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p18 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-18677763/4)*(x u ^ 1 * z u ^ 1) +
      (40142353617/4)*(x u ^ 1 * z u ^ 2) +
      (-5181207552)*(x u ^ 0 * z u ^ 2) +
      (615350009088)*(x u ^ 0 * z u ^ 3) +
      (4964352)*(x u ^ 0 * z u ^ 1) +
      (-3098418012225/2)*(x u ^ 1 * z u ^ 3) +
      (-14163162527808)*(x u ^ 0 * z u ^ 4) +
      (148814723044863/4)*(x u ^ 1 * z u ^ 4) +
      (112487782340628)*(x u ^ 0 * z u ^ 5) +
      (-1082040172719093/4)*(x u ^ 1 * z u ^ 5) +
      (-396970745640813)*(x u ^ 0 * z u ^ 6) +
      (3129641741750247/4)*(x u ^ 1 * z u ^ 6) +
      (685084854070737)*(x u ^ 0 * z u ^ 7) +
      (-1916569256529159/2)*(x u ^ 1 * z u ^ 7) +
      (-1133248373979939/2)*(x u ^ 0 * z u ^ 8) +
      (415108604983590)*(x u ^ 1 * z u ^ 8) +
      (718568349212205/4)*(x u ^ 0 * z u ^ 9) +
      (-96033148263/16)*(x u ^ 2 * z u ^ 2) +
      (22389107445657/16)*(x u ^ 2 * z u ^ 3) +
      (-288141347043261/8)*(x u ^ 2 * z u ^ 4) +
      (1855096029810639/8)*(x u ^ 2 * z u ^ 5) +
      (-496718157199914)*(x u ^ 2 * z u ^ 6) +
      (2615596246870965/8)*(x u ^ 2 * z u ^ 7) +
      (18003738375/16)*(x u ^ 3 * z u ^ 2) +
      (-4353743316123/8)*(x u ^ 3 * z u ^ 3) +
      (125328893613849/8)*(x u ^ 3 * z u ^ 4) +
      (-1327797204511185/16)*(x u ^ 3 * z u ^ 5) +
      (1614738666025575/16)*(x u ^ 3 * z u ^ 6) +
      (2733737698125/32)*(x u ^ 4 * z u ^ 3) +
      (-11778797886255/4)*(x u ^ 4 * z u ^ 4) +
      (329226599603025/32)*(x u ^ 4 * z u ^ 5) +
      (-127092638925/32)*(x u ^ 5 * z u ^ 3) +
      (5738925781575/32)*(x u ^ 5 * z u ^ 4))
      (H*((18677763/2)*x s ^1*z s ^1 + (-120427060851/2)*x s ^1*z s ^2 + (41449660416)*z s ^2 + (-7384200109056)*z s ^3 + (-19857408)*z s ^1 + (15492090061125)*x s ^1*z s ^3 + (226610600444928)*z s ^4 + (-1041703061314041/2)*x s ^1*z s ^4 + (-2249755646812560)*z s ^5 + (9738361554471837/2)*x s ^1*z s ^5 + (9527297895379512)*z s ^6 + (-34426059159252717/2)*x s ^1*z s ^6 + (-19182375913980636)*z s ^7 + (24915400334879067)*x s ^1*z s ^7 + (18131973983679024)*z s ^8 + (-12453258149507700)*x s ^1*z s ^8 + (-6467115142909845)*z s ^9 + (96033148263/4)*x s ^2*z s ^2 + (-22389107445657/2)*x s ^2*z s ^3 + (864424041129783/2)*x s ^2*z s ^4 + (-3710192059621278)*x s ^2*z s ^5 + (9934363143998280)*x s ^2*z s ^6 + (-7846788740612895)*x s ^2*z s ^7 + (-18003738375/8)*x s ^3*z s ^2 + (13061229948369/4)*x s ^3*z s ^3 + (-626644468069245/4)*x s ^3*z s ^4 + (9294580431578295/8)*x s ^3*z s ^5 + (-14532647994230175/8)*x s ^3*z s ^6 + (-2733737698125/8)*x s ^4*z s ^3 + (23557595772510)*x s ^4*z s ^4 + (-987679798809075/8)*x s ^4*z s ^5 + (127092638925/16)*x s ^5*z s ^3 + (-17216777344725/16)*x s ^5*z s ^4)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) s := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m3 : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) s := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m4 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m5 : HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) s := by
    convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m6 : HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) s := by
    convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m7 : HasDerivAt (fun u => x u ^ 1 * z u ^ 4) ((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) s := by
    convert (hx.pow 1).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m8 : HasDerivAt (fun u => x u ^ 0 * z u ^ 5) ((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) s := by
    convert (hx.pow 0).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m9 : HasDerivAt (fun u => x u ^ 1 * z u ^ 5) ((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) s := by
    convert (hx.pow 1).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m10 : HasDerivAt (fun u => x u ^ 0 * z u ^ 6) ((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) s := by
    convert (hx.pow 0).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m11 : HasDerivAt (fun u => x u ^ 1 * z u ^ 6) ((-22:ℝ)*H*(x s ^ 1 * z s ^ 6)) s := by
    convert (hx.pow 1).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m12 : HasDerivAt (fun u => x u ^ 0 * z u ^ 7) ((-28:ℝ)*H*(x s ^ 0 * z s ^ 7)) s := by
    convert (hx.pow 0).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m13 : HasDerivAt (fun u => x u ^ 1 * z u ^ 7) ((-26:ℝ)*H*(x s ^ 1 * z s ^ 7)) s := by
    convert (hx.pow 1).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m14 : HasDerivAt (fun u => x u ^ 0 * z u ^ 8) ((-32:ℝ)*H*(x s ^ 0 * z s ^ 8)) s := by
    convert (hx.pow 0).mul (hz.pow 8) using 1 <;> norm_num <;> ring
  have m15 : HasDerivAt (fun u => x u ^ 1 * z u ^ 8) ((-30:ℝ)*H*(x s ^ 1 * z s ^ 8)) s := by
    convert (hx.pow 1).mul (hz.pow 8) using 1 <;> norm_num <;> ring
  have m16 : HasDerivAt (fun u => x u ^ 0 * z u ^ 9) ((-36:ℝ)*H*(x s ^ 0 * z s ^ 9)) s := by
    convert (hx.pow 0).mul (hz.pow 9) using 1 <;> norm_num <;> ring
  have m17 : HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) s := by
    convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m18 : HasDerivAt (fun u => x u ^ 2 * z u ^ 3) ((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) s := by
    convert (hx.pow 2).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m19 : HasDerivAt (fun u => x u ^ 2 * z u ^ 4) ((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) s := by
    convert (hx.pow 2).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m20 : HasDerivAt (fun u => x u ^ 2 * z u ^ 5) ((-16:ℝ)*H*(x s ^ 2 * z s ^ 5)) s := by
    convert (hx.pow 2).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m21 : HasDerivAt (fun u => x u ^ 2 * z u ^ 6) ((-20:ℝ)*H*(x s ^ 2 * z s ^ 6)) s := by
    convert (hx.pow 2).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m22 : HasDerivAt (fun u => x u ^ 2 * z u ^ 7) ((-24:ℝ)*H*(x s ^ 2 * z s ^ 7)) s := by
    convert (hx.pow 2).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m23 : HasDerivAt (fun u => x u ^ 3 * z u ^ 2) ((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) s := by
    convert (hx.pow 3).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m24 : HasDerivAt (fun u => x u ^ 3 * z u ^ 3) ((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) s := by
    convert (hx.pow 3).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m25 : HasDerivAt (fun u => x u ^ 3 * z u ^ 4) ((-10:ℝ)*H*(x s ^ 3 * z s ^ 4)) s := by
    convert (hx.pow 3).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m26 : HasDerivAt (fun u => x u ^ 3 * z u ^ 5) ((-14:ℝ)*H*(x s ^ 3 * z s ^ 5)) s := by
    convert (hx.pow 3).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m27 : HasDerivAt (fun u => x u ^ 3 * z u ^ 6) ((-18:ℝ)*H*(x s ^ 3 * z s ^ 6)) s := by
    convert (hx.pow 3).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m28 : HasDerivAt (fun u => x u ^ 4 * z u ^ 3) ((-4:ℝ)*H*(x s ^ 4 * z s ^ 3)) s := by
    convert (hx.pow 4).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m29 : HasDerivAt (fun u => x u ^ 4 * z u ^ 4) ((-8:ℝ)*H*(x s ^ 4 * z s ^ 4)) s := by
    convert (hx.pow 4).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m30 : HasDerivAt (fun u => x u ^ 4 * z u ^ 5) ((-12:ℝ)*H*(x s ^ 4 * z s ^ 5)) s := by
    convert (hx.pow 4).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m31 : HasDerivAt (fun u => x u ^ 5 * z u ^ 3) ((-2:ℝ)*H*(x s ^ 5 * z s ^ 3)) s := by
    convert (hx.pow 5).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m32 : HasDerivAt (fun u => x u ^ 5 * z u ^ 4) ((-6:ℝ)*H*(x s ^ 5 * z s ^ 4)) s := by
    convert (hx.pow 5).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  rw [show H*((18677763/2)*x s ^1*z s ^1 + (-120427060851/2)*x s ^1*z s ^2 + (41449660416)*z s ^2 + (-7384200109056)*z s ^3 + (-19857408)*z s ^1 + (15492090061125)*x s ^1*z s ^3 + (226610600444928)*z s ^4 + (-1041703061314041/2)*x s ^1*z s ^4 + (-2249755646812560)*z s ^5 + (9738361554471837/2)*x s ^1*z s ^5 + (9527297895379512)*z s ^6 + (-34426059159252717/2)*x s ^1*z s ^6 + (-19182375913980636)*z s ^7 + (24915400334879067)*x s ^1*z s ^7 + (18131973983679024)*z s ^8 + (-12453258149507700)*x s ^1*z s ^8 + (-6467115142909845)*z s ^9 + (96033148263/4)*x s ^2*z s ^2 + (-22389107445657/2)*x s ^2*z s ^3 + (864424041129783/2)*x s ^2*z s ^4 + (-3710192059621278)*x s ^2*z s ^5 + (9934363143998280)*x s ^2*z s ^6 + (-7846788740612895)*x s ^2*z s ^7 + (-18003738375/8)*x s ^3*z s ^2 + (13061229948369/4)*x s ^3*z s ^3 + (-626644468069245/4)*x s ^3*z s ^4 + (9294580431578295/8)*x s ^3*z s ^5 + (-14532647994230175/8)*x s ^3*z s ^6 + (-2733737698125/8)*x s ^4*z s ^3 + (23557595772510)*x s ^4*z s ^4 + (-987679798809075/8)*x s ^4*z s ^5 + (127092638925/16)*x s ^5*z s ^3 + (-17216777344725/16)*x s ^5*z s ^4) =
      (-18677763/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (40142353617/4)*((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) +
      (-5181207552)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (615350009088)*((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) +
      (4964352)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) +
      (-3098418012225/2)*((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) +
      (-14163162527808)*((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) +
      (148814723044863/4)*((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) +
      (112487782340628)*((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) +
      (-1082040172719093/4)*((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) +
      (-396970745640813)*((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) +
      (3129641741750247/4)*((-22:ℝ)*H*(x s ^ 1 * z s ^ 6)) +
      (685084854070737)*((-28:ℝ)*H*(x s ^ 0 * z s ^ 7)) +
      (-1916569256529159/2)*((-26:ℝ)*H*(x s ^ 1 * z s ^ 7)) +
      (-1133248373979939/2)*((-32:ℝ)*H*(x s ^ 0 * z s ^ 8)) +
      (415108604983590)*((-30:ℝ)*H*(x s ^ 1 * z s ^ 8)) +
      (718568349212205/4)*((-36:ℝ)*H*(x s ^ 0 * z s ^ 9)) +
      (-96033148263/16)*((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) +
      (22389107445657/16)*((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) +
      (-288141347043261/8)*((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) +
      (1855096029810639/8)*((-16:ℝ)*H*(x s ^ 2 * z s ^ 5)) +
      (-496718157199914)*((-20:ℝ)*H*(x s ^ 2 * z s ^ 6)) +
      (2615596246870965/8)*((-24:ℝ)*H*(x s ^ 2 * z s ^ 7)) +
      (18003738375/16)*((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) +
      (-4353743316123/8)*((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) +
      (125328893613849/8)*((-10:ℝ)*H*(x s ^ 3 * z s ^ 4)) +
      (-1327797204511185/16)*((-14:ℝ)*H*(x s ^ 3 * z s ^ 5)) +
      (1614738666025575/16)*((-18:ℝ)*H*(x s ^ 3 * z s ^ 6)) +
      (2733737698125/32)*((-4:ℝ)*H*(x s ^ 4 * z s ^ 3)) +
      (-11778797886255/4)*((-8:ℝ)*H*(x s ^ 4 * z s ^ 4)) +
      (329226599603025/32)*((-12:ℝ)*H*(x s ^ 4 * z s ^ 5)) +
      (-127092638925/32)*((-2:ℝ)*H*(x s ^ 5 * z s ^ 3)) +
      (5738925781575/32)*((-6:ℝ)*H*(x s ^ 5 * z s ^ 4)) by ring]
  exact (((((((((((((((((((((((((((((((((m0.const_mul (-18677763/4:ℝ)).add (m1.const_mul (40142353617/4:ℝ))).add (m2.const_mul (-5181207552:ℝ))).add (m3.const_mul (615350009088:ℝ))).add (m4.const_mul (4964352:ℝ))).add (m5.const_mul (-3098418012225/2:ℝ))).add (m6.const_mul (-14163162527808:ℝ))).add (m7.const_mul (148814723044863/4:ℝ))).add (m8.const_mul (112487782340628:ℝ))).add (m9.const_mul (-1082040172719093/4:ℝ))).add (m10.const_mul (-396970745640813:ℝ))).add (m11.const_mul (3129641741750247/4:ℝ))).add (m12.const_mul (685084854070737:ℝ))).add (m13.const_mul (-1916569256529159/2:ℝ))).add (m14.const_mul (-1133248373979939/2:ℝ))).add (m15.const_mul (415108604983590:ℝ))).add (m16.const_mul (718568349212205/4:ℝ))).add (m17.const_mul (-96033148263/16:ℝ))).add (m18.const_mul (22389107445657/16:ℝ))).add (m19.const_mul (-288141347043261/8:ℝ))).add (m20.const_mul (1855096029810639/8:ℝ))).add (m21.const_mul (-496718157199914:ℝ))).add (m22.const_mul (2615596246870965/8:ℝ))).add (m23.const_mul (18003738375/16:ℝ))).add (m24.const_mul (-4353743316123/8:ℝ))).add (m25.const_mul (125328893613849/8:ℝ))).add (m26.const_mul (-1327797204511185/16:ℝ))).add (m27.const_mul (1614738666025575/16:ℝ))).add (m28.const_mul (2733737698125/32:ℝ))).add (m29.const_mul (-11778797886255/4:ℝ))).add (m30.const_mul (329226599603025/32:ℝ))).add (m31.const_mul (-127092638925/32:ℝ))).add (m32.const_mul (5738925781575/32:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p18
-- end-independent-proof

-- independent-proof primitive-p20
-- Prop. 15.16. Explicit local primitive for the even Riccati coefficient.
theorem jet_primitive_p20 (x z : ℝ → ℝ) (s H : ℝ)
    (hx : HasDerivAt x (2*H*x s) s) (hz : HasDerivAt z (-4*H*z s) s) :
    HasDerivAt (fun u => (-84148227/4)*(x u ^ 1 * z u ^ 1) +
      (640384154397/4)*(x u ^ 1 * z u ^ 2) +
      (-81352138752)*(x u ^ 0 * z u ^ 2) +
      (21980821929984)*(x u ^ 0 * z u ^ 3) +
      (22216704)*(x u ^ 0 * z u ^ 1) +
      (-234075984451335/4)*(x u ^ 1 * z u ^ 3) +
      (-915226570888992)*(x u ^ 0 * z u ^ 4) +
      (2673660088462113)*(x u ^ 1 * z u ^ 4) +
      (59768702298283536/5)*(x u ^ 0 * z u ^ 5) +
      (-135339744300846957/4)*(x u ^ 1 * z u ^ 5) +
      (-67278017659653567)*(x u ^ 0 * z u ^ 6) +
      (168313754037954204)*(x u ^ 1 * z u ^ 6) +
      (188661375482796954)*(x u ^ 0 * z u ^ 7) +
      (-1519141799719771587/4)*(x u ^ 1 * z u ^ 7) +
      (-552687143401203849/2)*(x u ^ 0 * z u ^ 8) +
      (1562850641126242197/4)*(x u ^ 1 * z u ^ 8) +
      (404308790630053353/2)*(x u ^ 0 * z u ^ 9) +
      (-595052411384037195/4)*(x u ^ 1 * z u ^ 9) +
      (-2330554163941520379/40)*(x u ^ 0 * z u ^ 10) +
      (-195668225127/2)*(x u ^ 2 * z u ^ 2) +
      (908185448704995/16)*(x u ^ 2 * z u ^ 3) +
      (-23776826548162959/8)*(x u ^ 2 * z u ^ 4) +
      (72398490824741715/2)*(x u ^ 2 * z u ^ 5) +
      (-1215724823523432333/8)*(x u ^ 2 * z u ^ 6) +
      (991636456365597195/4)*(x u ^ 2 * z u ^ 7) +
      (-2164254801713434305/16)*(x u ^ 2 * z u ^ 8) +
      (151368233625/8)*(x u ^ 3 * z u ^ 2) +
      (-388977895709487/16)*(x u ^ 3 * z u ^ 3) +
      (25057484555695587/16)*(x u ^ 3 * z u ^ 4) +
      (-288960618602455965/16)*(x u ^ 3 * z u ^ 5) +
      (932254173159439365/16)*(x u ^ 3 * z u ^ 6) +
      (-835962149509964145/16)*(x u ^ 3 * z u ^ 7) +
      (70378775534025/16)*(x u ^ 4 * z u ^ 3) +
      (-50658591184196535/128)*(x u ^ 4 * z u ^ 4) +
      (264017395900143765/64)*(x u ^ 4 * z u ^ 5) +
      (-1014938228330113995/128)*(x u ^ 4 * z u ^ 6) +
      (-4148486018775/16)*(x u ^ 5 * z u ^ 3) +
      (2718692265753135/64)*(x u ^ 5 * z u ^ 4) +
      (-21504775555028925/64)*(x u ^ 5 * z u ^ 5) +
      (-171075026595375/128)*(x u ^ 6 * z u ^ 4))
      (H*((84148227/2)*x s ^1*z s ^1 + (-1921152463191/2)*x s ^1*z s ^2 + (650817110016)*z s ^2 + (-263769863159808)*z s ^3 + (-88866816)*z s ^1 + (1170379922256675/2)*x s ^1*z s ^3 + (14643625134223872)*z s ^4 + (-37431241238469582)*x s ^1*z s ^4 + (-239074809193134144)*z s ^5 + (1218057698707622613/2)*x s ^1*z s ^5 + (1614672423831685608)*z s ^6 + (-3702902588834992488)*x s ^1*z s ^6 + (-5282518513518314712)*z s ^7 + (19748843396357030631/2)*x s ^1*z s ^7 + (8842994294419261584)*z s ^8 + (-23442759616893632955/2)*x s ^1*z s ^8 + (-7277558231340960354)*z s ^9 + (10115890993528632315/2)*x s ^1*z s ^9 + (2330554163941520379)*z s ^10 + (391336450254)*x s ^2*z s ^2 + (-908185448704995/2)*x s ^2*z s ^3 + (71330479644488877/2)*x s ^2*z s ^4 + (-579187926597933720)*x s ^2*z s ^5 + (6078624117617161665/2)*x s ^2*z s ^6 + (-5949818738193583170)*x s ^2*z s ^7 + (15149783611994040135/4)*x s ^2*z s ^8 + (-151368233625/4)*x s ^3*z s ^2 + (1166933687128461/8)*x s ^3*z s ^3 + (-125287422778477935/8)*x s ^3*z s ^4 + (2022724330217191755/8)*x s ^3*z s ^5 + (-8390287558434954285/8)*x s ^3*z s ^6 + (9195583644609605595/8)*x s ^3*z s ^7 + (-70378775534025/4)*x s ^4*z s ^3 + (50658591184196535/16)*x s ^4*z s ^4 + (-792052187700431295/16)*x s ^4*z s ^5 + (1014938228330113995/8)*x s ^4*z s ^6 + (4148486018775/8)*x s ^5*z s ^3 + (-8156076797259405/32)*x s ^5*z s ^4 + (107523877775144625/32)*x s ^5*z s ^5 + (171075026595375/32)*x s ^6*z s ^4)) s := by
  have m0 : HasDerivAt (fun u => x u ^ 1 * z u ^ 1) ((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) s := by
    convert (hx.pow 1).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m1 : HasDerivAt (fun u => x u ^ 1 * z u ^ 2) ((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) s := by
    convert (hx.pow 1).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m2 : HasDerivAt (fun u => x u ^ 0 * z u ^ 2) ((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) s := by
    convert (hx.pow 0).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m3 : HasDerivAt (fun u => x u ^ 0 * z u ^ 3) ((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) s := by
    convert (hx.pow 0).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m4 : HasDerivAt (fun u => x u ^ 0 * z u ^ 1) ((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) s := by
    convert (hx.pow 0).mul (hz.pow 1) using 1 <;> norm_num <;> ring
  have m5 : HasDerivAt (fun u => x u ^ 1 * z u ^ 3) ((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) s := by
    convert (hx.pow 1).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m6 : HasDerivAt (fun u => x u ^ 0 * z u ^ 4) ((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) s := by
    convert (hx.pow 0).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m7 : HasDerivAt (fun u => x u ^ 1 * z u ^ 4) ((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) s := by
    convert (hx.pow 1).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m8 : HasDerivAt (fun u => x u ^ 0 * z u ^ 5) ((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) s := by
    convert (hx.pow 0).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m9 : HasDerivAt (fun u => x u ^ 1 * z u ^ 5) ((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) s := by
    convert (hx.pow 1).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m10 : HasDerivAt (fun u => x u ^ 0 * z u ^ 6) ((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) s := by
    convert (hx.pow 0).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m11 : HasDerivAt (fun u => x u ^ 1 * z u ^ 6) ((-22:ℝ)*H*(x s ^ 1 * z s ^ 6)) s := by
    convert (hx.pow 1).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m12 : HasDerivAt (fun u => x u ^ 0 * z u ^ 7) ((-28:ℝ)*H*(x s ^ 0 * z s ^ 7)) s := by
    convert (hx.pow 0).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m13 : HasDerivAt (fun u => x u ^ 1 * z u ^ 7) ((-26:ℝ)*H*(x s ^ 1 * z s ^ 7)) s := by
    convert (hx.pow 1).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m14 : HasDerivAt (fun u => x u ^ 0 * z u ^ 8) ((-32:ℝ)*H*(x s ^ 0 * z s ^ 8)) s := by
    convert (hx.pow 0).mul (hz.pow 8) using 1 <;> norm_num <;> ring
  have m15 : HasDerivAt (fun u => x u ^ 1 * z u ^ 8) ((-30:ℝ)*H*(x s ^ 1 * z s ^ 8)) s := by
    convert (hx.pow 1).mul (hz.pow 8) using 1 <;> norm_num <;> ring
  have m16 : HasDerivAt (fun u => x u ^ 0 * z u ^ 9) ((-36:ℝ)*H*(x s ^ 0 * z s ^ 9)) s := by
    convert (hx.pow 0).mul (hz.pow 9) using 1 <;> norm_num <;> ring
  have m17 : HasDerivAt (fun u => x u ^ 1 * z u ^ 9) ((-34:ℝ)*H*(x s ^ 1 * z s ^ 9)) s := by
    convert (hx.pow 1).mul (hz.pow 9) using 1 <;> norm_num <;> ring
  have m18 : HasDerivAt (fun u => x u ^ 0 * z u ^ 10) ((-40:ℝ)*H*(x s ^ 0 * z s ^ 10)) s := by
    convert (hx.pow 0).mul (hz.pow 10) using 1 <;> norm_num <;> ring
  have m19 : HasDerivAt (fun u => x u ^ 2 * z u ^ 2) ((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) s := by
    convert (hx.pow 2).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m20 : HasDerivAt (fun u => x u ^ 2 * z u ^ 3) ((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) s := by
    convert (hx.pow 2).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m21 : HasDerivAt (fun u => x u ^ 2 * z u ^ 4) ((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) s := by
    convert (hx.pow 2).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m22 : HasDerivAt (fun u => x u ^ 2 * z u ^ 5) ((-16:ℝ)*H*(x s ^ 2 * z s ^ 5)) s := by
    convert (hx.pow 2).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m23 : HasDerivAt (fun u => x u ^ 2 * z u ^ 6) ((-20:ℝ)*H*(x s ^ 2 * z s ^ 6)) s := by
    convert (hx.pow 2).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m24 : HasDerivAt (fun u => x u ^ 2 * z u ^ 7) ((-24:ℝ)*H*(x s ^ 2 * z s ^ 7)) s := by
    convert (hx.pow 2).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m25 : HasDerivAt (fun u => x u ^ 2 * z u ^ 8) ((-28:ℝ)*H*(x s ^ 2 * z s ^ 8)) s := by
    convert (hx.pow 2).mul (hz.pow 8) using 1 <;> norm_num <;> ring
  have m26 : HasDerivAt (fun u => x u ^ 3 * z u ^ 2) ((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) s := by
    convert (hx.pow 3).mul (hz.pow 2) using 1 <;> norm_num <;> ring
  have m27 : HasDerivAt (fun u => x u ^ 3 * z u ^ 3) ((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) s := by
    convert (hx.pow 3).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m28 : HasDerivAt (fun u => x u ^ 3 * z u ^ 4) ((-10:ℝ)*H*(x s ^ 3 * z s ^ 4)) s := by
    convert (hx.pow 3).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m29 : HasDerivAt (fun u => x u ^ 3 * z u ^ 5) ((-14:ℝ)*H*(x s ^ 3 * z s ^ 5)) s := by
    convert (hx.pow 3).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m30 : HasDerivAt (fun u => x u ^ 3 * z u ^ 6) ((-18:ℝ)*H*(x s ^ 3 * z s ^ 6)) s := by
    convert (hx.pow 3).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m31 : HasDerivAt (fun u => x u ^ 3 * z u ^ 7) ((-22:ℝ)*H*(x s ^ 3 * z s ^ 7)) s := by
    convert (hx.pow 3).mul (hz.pow 7) using 1 <;> norm_num <;> ring
  have m32 : HasDerivAt (fun u => x u ^ 4 * z u ^ 3) ((-4:ℝ)*H*(x s ^ 4 * z s ^ 3)) s := by
    convert (hx.pow 4).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m33 : HasDerivAt (fun u => x u ^ 4 * z u ^ 4) ((-8:ℝ)*H*(x s ^ 4 * z s ^ 4)) s := by
    convert (hx.pow 4).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m34 : HasDerivAt (fun u => x u ^ 4 * z u ^ 5) ((-12:ℝ)*H*(x s ^ 4 * z s ^ 5)) s := by
    convert (hx.pow 4).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m35 : HasDerivAt (fun u => x u ^ 4 * z u ^ 6) ((-16:ℝ)*H*(x s ^ 4 * z s ^ 6)) s := by
    convert (hx.pow 4).mul (hz.pow 6) using 1 <;> norm_num <;> ring
  have m36 : HasDerivAt (fun u => x u ^ 5 * z u ^ 3) ((-2:ℝ)*H*(x s ^ 5 * z s ^ 3)) s := by
    convert (hx.pow 5).mul (hz.pow 3) using 1 <;> norm_num <;> ring
  have m37 : HasDerivAt (fun u => x u ^ 5 * z u ^ 4) ((-6:ℝ)*H*(x s ^ 5 * z s ^ 4)) s := by
    convert (hx.pow 5).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  have m38 : HasDerivAt (fun u => x u ^ 5 * z u ^ 5) ((-10:ℝ)*H*(x s ^ 5 * z s ^ 5)) s := by
    convert (hx.pow 5).mul (hz.pow 5) using 1 <;> norm_num <;> ring
  have m39 : HasDerivAt (fun u => x u ^ 6 * z u ^ 4) ((-4:ℝ)*H*(x s ^ 6 * z s ^ 4)) s := by
    convert (hx.pow 6).mul (hz.pow 4) using 1 <;> norm_num <;> ring
  rw [show H*((84148227/2)*x s ^1*z s ^1 + (-1921152463191/2)*x s ^1*z s ^2 + (650817110016)*z s ^2 + (-263769863159808)*z s ^3 + (-88866816)*z s ^1 + (1170379922256675/2)*x s ^1*z s ^3 + (14643625134223872)*z s ^4 + (-37431241238469582)*x s ^1*z s ^4 + (-239074809193134144)*z s ^5 + (1218057698707622613/2)*x s ^1*z s ^5 + (1614672423831685608)*z s ^6 + (-3702902588834992488)*x s ^1*z s ^6 + (-5282518513518314712)*z s ^7 + (19748843396357030631/2)*x s ^1*z s ^7 + (8842994294419261584)*z s ^8 + (-23442759616893632955/2)*x s ^1*z s ^8 + (-7277558231340960354)*z s ^9 + (10115890993528632315/2)*x s ^1*z s ^9 + (2330554163941520379)*z s ^10 + (391336450254)*x s ^2*z s ^2 + (-908185448704995/2)*x s ^2*z s ^3 + (71330479644488877/2)*x s ^2*z s ^4 + (-579187926597933720)*x s ^2*z s ^5 + (6078624117617161665/2)*x s ^2*z s ^6 + (-5949818738193583170)*x s ^2*z s ^7 + (15149783611994040135/4)*x s ^2*z s ^8 + (-151368233625/4)*x s ^3*z s ^2 + (1166933687128461/8)*x s ^3*z s ^3 + (-125287422778477935/8)*x s ^3*z s ^4 + (2022724330217191755/8)*x s ^3*z s ^5 + (-8390287558434954285/8)*x s ^3*z s ^6 + (9195583644609605595/8)*x s ^3*z s ^7 + (-70378775534025/4)*x s ^4*z s ^3 + (50658591184196535/16)*x s ^4*z s ^4 + (-792052187700431295/16)*x s ^4*z s ^5 + (1014938228330113995/8)*x s ^4*z s ^6 + (4148486018775/8)*x s ^5*z s ^3 + (-8156076797259405/32)*x s ^5*z s ^4 + (107523877775144625/32)*x s ^5*z s ^5 + (171075026595375/32)*x s ^6*z s ^4) =
      (-84148227/4)*((-2:ℝ)*H*(x s ^ 1 * z s ^ 1)) +
      (640384154397/4)*((-6:ℝ)*H*(x s ^ 1 * z s ^ 2)) +
      (-81352138752)*((-8:ℝ)*H*(x s ^ 0 * z s ^ 2)) +
      (21980821929984)*((-12:ℝ)*H*(x s ^ 0 * z s ^ 3)) +
      (22216704)*((-4:ℝ)*H*(x s ^ 0 * z s ^ 1)) +
      (-234075984451335/4)*((-10:ℝ)*H*(x s ^ 1 * z s ^ 3)) +
      (-915226570888992)*((-16:ℝ)*H*(x s ^ 0 * z s ^ 4)) +
      (2673660088462113)*((-14:ℝ)*H*(x s ^ 1 * z s ^ 4)) +
      (59768702298283536/5)*((-20:ℝ)*H*(x s ^ 0 * z s ^ 5)) +
      (-135339744300846957/4)*((-18:ℝ)*H*(x s ^ 1 * z s ^ 5)) +
      (-67278017659653567)*((-24:ℝ)*H*(x s ^ 0 * z s ^ 6)) +
      (168313754037954204)*((-22:ℝ)*H*(x s ^ 1 * z s ^ 6)) +
      (188661375482796954)*((-28:ℝ)*H*(x s ^ 0 * z s ^ 7)) +
      (-1519141799719771587/4)*((-26:ℝ)*H*(x s ^ 1 * z s ^ 7)) +
      (-552687143401203849/2)*((-32:ℝ)*H*(x s ^ 0 * z s ^ 8)) +
      (1562850641126242197/4)*((-30:ℝ)*H*(x s ^ 1 * z s ^ 8)) +
      (404308790630053353/2)*((-36:ℝ)*H*(x s ^ 0 * z s ^ 9)) +
      (-595052411384037195/4)*((-34:ℝ)*H*(x s ^ 1 * z s ^ 9)) +
      (-2330554163941520379/40)*((-40:ℝ)*H*(x s ^ 0 * z s ^ 10)) +
      (-195668225127/2)*((-4:ℝ)*H*(x s ^ 2 * z s ^ 2)) +
      (908185448704995/16)*((-8:ℝ)*H*(x s ^ 2 * z s ^ 3)) +
      (-23776826548162959/8)*((-12:ℝ)*H*(x s ^ 2 * z s ^ 4)) +
      (72398490824741715/2)*((-16:ℝ)*H*(x s ^ 2 * z s ^ 5)) +
      (-1215724823523432333/8)*((-20:ℝ)*H*(x s ^ 2 * z s ^ 6)) +
      (991636456365597195/4)*((-24:ℝ)*H*(x s ^ 2 * z s ^ 7)) +
      (-2164254801713434305/16)*((-28:ℝ)*H*(x s ^ 2 * z s ^ 8)) +
      (151368233625/8)*((-2:ℝ)*H*(x s ^ 3 * z s ^ 2)) +
      (-388977895709487/16)*((-6:ℝ)*H*(x s ^ 3 * z s ^ 3)) +
      (25057484555695587/16)*((-10:ℝ)*H*(x s ^ 3 * z s ^ 4)) +
      (-288960618602455965/16)*((-14:ℝ)*H*(x s ^ 3 * z s ^ 5)) +
      (932254173159439365/16)*((-18:ℝ)*H*(x s ^ 3 * z s ^ 6)) +
      (-835962149509964145/16)*((-22:ℝ)*H*(x s ^ 3 * z s ^ 7)) +
      (70378775534025/16)*((-4:ℝ)*H*(x s ^ 4 * z s ^ 3)) +
      (-50658591184196535/128)*((-8:ℝ)*H*(x s ^ 4 * z s ^ 4)) +
      (264017395900143765/64)*((-12:ℝ)*H*(x s ^ 4 * z s ^ 5)) +
      (-1014938228330113995/128)*((-16:ℝ)*H*(x s ^ 4 * z s ^ 6)) +
      (-4148486018775/16)*((-2:ℝ)*H*(x s ^ 5 * z s ^ 3)) +
      (2718692265753135/64)*((-6:ℝ)*H*(x s ^ 5 * z s ^ 4)) +
      (-21504775555028925/64)*((-10:ℝ)*H*(x s ^ 5 * z s ^ 5)) +
      (-171075026595375/128)*((-4:ℝ)*H*(x s ^ 6 * z s ^ 4)) by ring]
  exact ((((((((((((((((((((((((((((((((((((((((m0.const_mul (-84148227/4:ℝ)).add (m1.const_mul (640384154397/4:ℝ))).add (m2.const_mul (-81352138752:ℝ))).add (m3.const_mul (21980821929984:ℝ))).add (m4.const_mul (22216704:ℝ))).add (m5.const_mul (-234075984451335/4:ℝ))).add (m6.const_mul (-915226570888992:ℝ))).add (m7.const_mul (2673660088462113:ℝ))).add (m8.const_mul (59768702298283536/5:ℝ))).add (m9.const_mul (-135339744300846957/4:ℝ))).add (m10.const_mul (-67278017659653567:ℝ))).add (m11.const_mul (168313754037954204:ℝ))).add (m12.const_mul (188661375482796954:ℝ))).add (m13.const_mul (-1519141799719771587/4:ℝ))).add (m14.const_mul (-552687143401203849/2:ℝ))).add (m15.const_mul (1562850641126242197/4:ℝ))).add (m16.const_mul (404308790630053353/2:ℝ))).add (m17.const_mul (-595052411384037195/4:ℝ))).add (m18.const_mul (-2330554163941520379/40:ℝ))).add (m19.const_mul (-195668225127/2:ℝ))).add (m20.const_mul (908185448704995/16:ℝ))).add (m21.const_mul (-23776826548162959/8:ℝ))).add (m22.const_mul (72398490824741715/2:ℝ))).add (m23.const_mul (-1215724823523432333/8:ℝ))).add (m24.const_mul (991636456365597195/4:ℝ))).add (m25.const_mul (-2164254801713434305/16:ℝ))).add (m26.const_mul (151368233625/8:ℝ))).add (m27.const_mul (-388977895709487/16:ℝ))).add (m28.const_mul (25057484555695587/16:ℝ))).add (m29.const_mul (-288960618602455965/16:ℝ))).add (m30.const_mul (932254173159439365/16:ℝ))).add (m31.const_mul (-835962149509964145/16:ℝ))).add (m32.const_mul (70378775534025/16:ℝ))).add (m33.const_mul (-50658591184196535/128:ℝ))).add (m34.const_mul (264017395900143765/64:ℝ))).add (m35.const_mul (-1014938228330113995/128:ℝ))).add (m36.const_mul (-4148486018775/16:ℝ))).add (m37.const_mul (2718692265753135/64:ℝ))).add (m38.const_mul (-21504775555028925/64:ℝ))).add (m39.const_mul (-171075026595375/128:ℝ)))

#print axioms Manuscript15.PeriodicJetsV4.jet_primitive_p20
-- end-independent-proof

end Manuscript15.PeriodicJetsV4
