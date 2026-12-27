import M15_V607S_CentralRecurrence
import M15_V607L_FinitePartBridge
import M15_V607O_CoreResummation

/-! Frequency-independent absolute energy coefficients of the actual
global center-normalized parity states, including their spatial momenta.
The series are entire and absolutely summable at every fixed distance. -/
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.CentralODE

def parityLiftL (a b : State) : State→L[ℂ] State :=
  fstL.smulRight a + sndL.smulRight b

theorem parityLiftL_apply (a b z : State) :
    parityLiftL a b z=parityLift a b z := by
  simp [parityLiftL,parityLift,fstL,sndL]

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def centralStateCoefficient (v : State) (m : ℕ) (t : ℝ) : State :=
  parityLiftL (g.zeroEven c t) (g.zeroOdd c t) (g.centralCoefficient c v m t)

theorem centralStateCoefficient_zero (v : State) (t : ℝ) :
    g.centralStateCoefficient c v 0 t=parityLift (g.zeroEven c t) (g.zeroOdd c t) v := by
  rw [centralStateCoefficient,parityLiftL_apply]
  rfl

theorem centralState_coefficient_exact (v : State) (m : ℕ) {t : ℝ} (ht : 0≤t) :
    g.centralStateCoefficient c v m t=
      fixedTaylor (fun w : ℂ => (g.basis c v (-w^2) t,g.basisMom c v (-w^2) t)) (2*m) := by
  let L := parityLiftL (g.zeroEven c t) (g.zeroOdd c t)
  have hF : (fun w => L (g.energyCoordinates c v w t))=
      fun w : ℂ => (g.basis c v (-w^2) t,g.basisMom c v (-w^2) t) := by
    funext w
    rw [show L (g.energyCoordinates c v w t)=parityLift (g.zeroEven c t) (g.zeroOdd c t) (g.energyCoordinates c v w t) from parityLiftL_apply _ _ _]
    exact g.energyCoordinates_recover c v w t
  rw [← hF,fixedTaylor_clm L (g.energyCoordinates_entire c v t)]
  unfold centralStateCoefficient
  rw [g.centralCoefficient_exact c v m t ht]
  rfl

theorem centralState_hasSum (v : State) (w : ℂ) {t : ℝ} (ht : 0≤t) :
    HasSum (fun m => w^(2*m) • g.centralStateCoefficient c v m t)
      (g.basis c v (-w^2) t,g.basisMom c v (-w^2) t) := by
  let L := parityLiftL (g.zeroEven c t) (g.zeroOdd c t)
  have h := (g.centralCoefficient_hasSum c v w t ht).mapL L
  have he : L (g.energyCoordinates c v w t)=(g.basis c v (-w^2) t,g.basisMom c v (-w^2) t) :=
    (parityLiftL_apply _ _ _).trans (g.energyCoordinates_recover c v w t)
  rw [he] at h
  simpa only [Function.comp_def,map_smul,centralStateCoefficient,L] using h

theorem centralState_absolute_summable (v : State) (w : ℂ) {t : ℝ} (ht : 0≤t) :
    Summable (fun m => ‖w^(2*m) • g.centralStateCoefficient c v m t‖) := by
  let F := fun w : ℂ => (g.basis c v (-w^2) t,g.basisMom c v (-w^2) t)
  have hω : Differentiable ℂ (fun w : ℂ => -w^2) := by fun_prop
  have hF : Differentiable ℂ F :=
    ((differentiableOn_univ.mp (g.basis_analytic c v t).differentiableOn).comp hω).prodMk
    ((differentiableOn_univ.mp (g.basisMom_analytic c v t).differentiableOn).comp hω)
  let R := 2*(‖w‖+1)
  have hR : 0<R := by dsimp [R]; positivity
  let M := diskEnvelope F R
  have hM : 0<M := diskEnvelope_pos F R
  have hb : ∀ z : ℂ, ‖z‖=R → ‖F z‖≤M := fun z hz =>
    diskEnvelope_bound hF.continuous.continuousOn hz
  have hhalf : ‖w‖/R≤1/2 := by
    apply (div_le_iff₀ hR).mpr
    dsimp [R]
    linarith
  have hgeo : Summable (fun m : ℕ => M*((1/2:ℝ)^2)^m) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)^2‖<1)).mul_left _
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgeo
  intro m
  rw [g.centralState_coefficient_exact c v m ht,norm_smul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (fixedTaylor_bound hF hR hb (2*m)) (by positivity)).trans ?_
  rw [show ‖w‖^(2*m)*(M*R⁻¹^(2*m))=M*(‖w‖/R)^(2*m) by rw [div_eq_mul_inv,mul_pow]; ring]
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf _) hM.le

end M15.Normalized.ComplexGeometry.LogGeometry
