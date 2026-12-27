import M15_V607M_ConnectorPicard
import M15_V607L_TriangularTransport
import M15_V607F_ActualRadialCoefficients
import M15_V607I_TransferDenominators

/-! Interaction picture on the true vertical connector. Removing the
free evolution exactly leaves a linear kernel with radial size D^-2.
The ray seed is normalized projectively, not set equal to an asymptotic
value. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Interval
namespace M15.Threshold
open M15.CentralODE

def interactionKernel (D E F : ℂ) : State→L[ℂ] State :=
  (-D/2) • fstL.smulRight (1,0) + (-D*E/4) • sndL.smulRight (1,0) +
  (D*F) • fstL.smulRight (0,1) + (D/2) • sndL.smulRight (0,1)

theorem interactionKernel_apply (D E F : ℂ) (h : E*F=1) (z : State) :
    interactionKernel D E F z =
      (-D/2*(z.1+E*z.2/2),D*F*(z.1+E*z.2/2)) := by
  apply Prod.ext <;> simp [interactionKernel,fstL,sndL,smul_eq_mul]
  · ring
  · linear_combination -(D*z.2/2)*h

theorem interactionKernel_continuousOn {D E F : ℝ→ℂ} {s : Set ℝ}
    (hD : ContinuousOn D s) (hE : ContinuousOn E s) (hF : ContinuousOn F s) :
    ContinuousOn (fun v => interactionKernel (D v) (E v) (F v)) s := by
  unfold interactionKernel
  exact (((hD.neg.div_const 2).smul continuousOn_const).add
    (((hD.neg.mul hE).div_const 4).smul continuousOn_const)).add
    ((hD.mul hF).smul continuousOn_const) |>.add ((hD.div_const 2).smul continuousOn_const)

theorem interactionKernel_bound (D E F : ℂ) (h : E*F=1) {C : ℝ}
    (hC : 1≤C) (hE : ‖E‖≤C) (hF : ‖F‖≤C) :
    ‖interactionKernel D E F‖≤‖D‖*C*(1+C) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hs : ‖z.1+E*z.2/2‖≤(1+C)*‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_mul,Complex.norm_ofNat]
    have h := mul_le_mul hE (norm_snd_le z) (norm_nonneg _) (by positivity : 0≤C)
    nlinarith [norm_fst_le z,mul_nonneg (show 0≤C by linarith) (norm_nonneg z)]
  rw [interactionKernel_apply D E F h]
  apply norm_prod_le_iff.mpr
  constructor
  · rw [norm_mul,norm_div,norm_neg,Complex.norm_ofNat]
    calc
      _ ≤ ‖D‖/2*((1+C)*‖z‖) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ ‖D‖*C*(1+C)*‖z‖ := by
        rw [show ‖D‖/2*((1+C)*‖z‖)=‖D‖*(1/2)*(1+C)*‖z‖ by ring]
        gcongr
        linarith
  · rw [norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hF (norm_nonneg _)) hs (norm_nonneg _) (by positivity)).trans_eq (by ring)

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

def arcE (x v : ℝ) : ℂ := Complex.exp (2*g.movingR x*m.distState x v)
def arcF (x v : ℝ) : ℂ := Complex.exp (-(2*g.movingR x*m.distState x v))
def arcD (x v : ℝ) : ℂ := m.J x v*m.V x v/g.movingR x

theorem arcEF (x v : ℝ) : m.arcE x v*m.arcF x v=1 := by
  simp [arcE,arcF,← Complex.exp_add]

def interactionState (x v : ℝ) : State :=
  ((m.S x v-m.U x v/2)/m.S x (turnShift k n j),
    m.arcF x v*m.U x v/m.S x (turnShift k n j))

def arcInteraction (x v : ℝ) : State→L[ℂ] State :=
  interactionKernel (m.arcD x v) (m.arcE x v) (m.arcF x v)

def interactionRecover (x v : ℝ) (z : State) : State :=
  (z.1+m.arcE x v*z.2/2,m.arcE x v*z.2)

theorem interactionRecover_exact (x v : ℝ) :
    m.interactionRecover x v (m.interactionState x v) =
      (m.S x v/m.S x (turnShift k n j),m.U x v/m.S x (turnShift k n j)) := by
  have h := m.arcEF x v
  apply Prod.ext <;> simp only [interactionRecover,interactionState]
  · calc
      _ = (m.S x v-m.U x v/2)/m.S x (turnShift k n j)+
          (m.arcE x v*m.arcF x v)*m.U x v/m.S x (turnShift k n j)/2 := by ring
      _ = _ := by rw [h]; ring
  · calc
      _ = (m.arcE x v*m.arcF x v)*m.U x v/m.S x (turnShift k n j) := by ring
      _ = _ := by rw [h,one_mul]

theorem interactionState_deriv {x v : ℝ} (hx : m.cutoff<x) (hv : |v|<m.T) :
    HasDerivAt (m.interactionState x) (m.arcInteraction x v (m.interactionState x v)) v := by
  let s := m.S x (turnShift k n j)
  have hS := m.S_deriv hx hv
  have hU := m.U_deriv hx hv
  have hD := m.distState_deriv hx hv
  have hF : HasDerivAt (m.arcF x)
      (-(2*g.movingR x*m.J x v)*m.arcF x v) v := by
    convert ((hD.const_mul (-(2*g.movingR x))).cexp) using 1
    · funext t
      simp only [arcF]
      congr 1
      ring
    · rw [arcF,show -(2*g.movingR x)*m.distState x v=-(2*g.movingR x*m.distState x v) by ring]
      ring
  have h := ((hS.sub (hU.div_const 2)).div_const s).prodMk ((hF.mul hU).div_const s)
  apply h.congr_deriv
  rw [arcInteraction,interactionKernel_apply _ _ _ (m.arcEF x v)]
  have hr := congrArg Prod.fst (m.interactionRecover_exact x v)
  change (m.interactionState x v).1+m.arcE x v*(m.interactionState x v).2/2=m.S x v/s at hr
  rw [hr]
  apply Prod.ext <;> simp [arcD,s] <;> ring

theorem arcInteraction_continuousOn {x : ℝ} (hx : m.cutoff<x) :
    ContinuousOn (m.arcInteraction x) (uIcc (turnShift k n j) 0) := by
  let y := turnShift k n j
  have hv (v : ℝ) (hv : v∈uIcc y 0) : |v|<m.T :=
    (abs_le_of_uIcc_zero (by rwa [uIcc_comm] at hv)).trans_lt m.inside
  have hJ : ContinuousOn (m.J x) (uIcc y 0) := by
    intro v h
    have hcont := (Jplus_analytic k n
        (m.endGeom.regular (m.endGeom.shifted_mem (m.end_lt hx) (hv v h))).2).continuousAt
    exact (continuousAt_const.mul (hcont.comp (f:=fun t : ℝ => shifted t x) (x:=v)
      (shifted_vertical_deriv x v).continuousAt)).continuousWithinAt
  have hP : ContinuousOn (m.V x) (uIcc y 0) := by
    intro v h
    have hcont := (P_analytic k n c
        (m.endGeom.regular (m.endGeom.shifted_mem (m.end_lt hx) (hv v h))).1).continuousAt
    exact (hcont.comp (f:=fun t : ℝ => shifted t x) (x:=v)
      (shifted_vertical_deriv x v).continuousAt).continuousWithinAt
  have hD : ContinuousOn (m.distState x) (uIcc y 0) :=
    fun v h => (m.distState_deriv hx (hv v h)).continuousAt.continuousWithinAt
  exact interactionKernel_continuousOn ((hJ.mul hP).div_const _) ((continuousOn_const.mul hD).cexp)
    ((continuousOn_const.mul hD).neg.cexp)

end M15.Normalized.ComplexGeometry.MovingFamily
