import M15_V607Q_AbsoluteConnector

/-! The reconstructed endpoint retains the protected Jost denominator
after transport across the exact moving connector. -/
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Interval
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE RayData
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

def absoluteProfileMomentum (x : ℝ) (N L : ℕ) : ℂ :=
  m.connectorMomentum x (m.absoluteProfileConnector x N L (N+2) 0)

theorem absoluteProfileMomentum_accuracy (N L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop,
      (m.interactionRecover x 0 (m.absoluteProfileConnector x N L (N+2) 0)).1≠0 ∧
      ‖g.movingSheetMomentum c j x-m.absoluteProfileMomentum x N L‖≤
        C/g.generator.distance x^3*mixedFactor (g.generator.distance x)
          (Real.log (g.generator.distance x)) N L := by
  obtain ⟨H,hH,hConn⟩ := m.absoluteProfileConnector_accuracy N L
  obtain ⟨C,hC,hstab⟩ := m.connectorMomentum_stable
  let M := 8*(1+Real.exp 4)
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨C*H,by positivity,?_⟩
  have hD := real_distance_atTop g.hk n
  have he := log_distance_tendsto g.hk n
  filter_upwards [hConn,hstab,hD.eventually (eventually_ge_atTop (max 1 (2*M*H+1))),
    he.eventually (eventually_ge_atTop (1:ℝ))] with x hconn hs hd hell
  let d := g.generator.distance x
  let ell := Real.log d
  let z := m.absoluteProfileConnector x N L (N+2) 0
  have hd1 : 1≤d := (le_max_left _ _).trans hd
  have hd0 : 0<d := zero_lt_one.trans_le hd1
  have hlarge : 2*M*H+1≤d := (le_max_right _ _).trans hd
  have hz : ‖m.interactionState x 0-z‖≤H/d^2*mixedFactor d ell N L :=
    hconn 0 right_mem_uIcc
  have hsmall := mixed_state_small hd1 hell hH hM hlarge N L
  obtain ⟨hnz,herr⟩ := hs z (hz.trans hsmall)
  refine ⟨hnz,herr.trans ?_⟩
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hC.le) hd0.le).trans_eq ?_
  change C*(H/d^2*mixedFactor d ell N L)/d=C*H/d^3*mixedFactor d ell N L
  rw [div_eq_mul_inv,div_eq_mul_inv,pow_succ']
  ring

end M15.Normalized.ComplexGeometry.MovingFamily
