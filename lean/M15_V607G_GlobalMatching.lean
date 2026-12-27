import M15_V590T_MovingFamily
import M15_V607G_RescaledCoefficients
import M15_V590P_ProjectiveGreen

/-! Exact parity transfer from the actual outgoing state at the moving
proper distance. The determinant is one by the differential equation,
so no approximate matching boundary conditions are introduced. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open M15.Threshold M15.SpatialContinuation M15.CentralODE

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def evenMom (e : ℂ) := g.basisMom c (1,0) e
def oddMom (e : ℂ) := g.basisMom c (0,1) e

theorem parityWronskian_one (e : ℂ) (s : ℝ) :
    g.evenBasis c e s*g.oddMom c e s-g.evenMom c e s*g.oddBasis c e s=1 := by
  let f := fun t => g.evenBasis c e t*g.oddMom c e t-g.evenMom c e t*g.oddBasis c e t
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have h := (((g.basis_deriv c (1,0) e t).mul (g.basisMom_deriv c (0,1) e t)).sub
      ((g.basisMom_deriv c (1,0) e t).mul (g.basis_deriv c (0,1) e t)))
    apply h.congr_deriv
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  change f s=1
  rw [h]
  simp [f,evenMom,oddMom,g.evenBasis_zero,g.oddBasis_zero,g.basisMom_zero]

theorem rightMom_basis_expansion (ζ : ℂ) (s : ℝ) :
    g.rightMom c ζ s = g.centerA c ζ*g.evenMom c (energy ζ) s +
      g.centerB c ζ*g.oddMom c (energy ζ) s := by
  have he : g.rightProper c ζ = fun u => g.centerA c ζ*g.evenBasis c (energy ζ) u+
      g.centerB c ζ*g.oddBasis c (energy ζ) u := funext (g.right_basis_expansion c ζ)
  have h := (g.rightProper_deriv c ζ s).deriv
  rw [he] at h
  change deriv (fun u => g.centerA c ζ*g.basis c (1,0) (energy ζ) u+g.centerB c ζ*g.basis c (0,1) (energy ζ) u) s = _ at h
  rw [(((g.basis_deriv c (1,0) (energy ζ) s).const_mul (g.centerA c ζ)).add
    ((g.basis_deriv c (0,1) (energy ζ) s).const_mul (g.centerB c ζ))).deriv] at h
  exact h.symm

theorem centerA_transfer (ζ : ℂ) (s : ℝ) :
    g.centerA c ζ = g.oddMom c (energy ζ) s*g.rightProper c ζ s-
      g.oddBasis c (energy ζ) s*g.rightMom c ζ s := by
  rw [g.right_basis_expansion,g.rightMom_basis_expansion]
  have h := g.parityWronskian_one c (energy ζ) s
  linear_combination -g.centerA c ζ * h

theorem centerB_transfer (ζ : ℂ) (s : ℝ) :
    g.centerB c ζ = g.evenBasis c (energy ζ) s*g.rightMom c ζ s-
      g.evenMom c (energy ζ) s*g.rightProper c ζ s := by
  rw [g.right_basis_expansion,g.rightMom_basis_expansion]
  have h := g.parityWronskian_one c (energy ζ) s
  linear_combination -g.centerB c ζ * h

def transferA (e : ℂ) (s : ℝ) (ell : ℂ) := g.oddMom c e s-ell*g.oddBasis c e s
def transferB (e : ℂ) (s : ℝ) (ell : ℂ) := ell*g.evenBasis c e s-g.evenMom c e s

def transferImpedance (e : ℂ) (s : ℝ) (ell : ℂ) :=
  g.transferB c e s ell/g.transferA c e s ell

def transferAdmittance (e : ℂ) (s : ℝ) (ell : ℂ) :=
  g.transferA c e s ell/g.transferB c e s ell

theorem centerA_log_transfer (ζ : ℂ) (s : ℝ) (hf : g.rightProper c ζ s ≠ 0) :
    g.centerA c ζ = g.rightProper c ζ s*g.transferA c (energy ζ) s
      (g.rightMom c ζ s/g.rightProper c ζ s) := by
  rw [g.centerA_transfer c ζ s,transferA]
  field_simp [hf] <;> ring

theorem centerB_log_transfer (ζ : ℂ) (s : ℝ) (hf : g.rightProper c ζ s ≠ 0) :
    g.centerB c ζ = g.rightProper c ζ s*g.transferB c (energy ζ) s
      (g.rightMom c ζ s/g.rightProper c ζ s) := by
  rw [g.centerB_transfer c ζ s,transferB]
  field_simp [hf] <;> ring

theorem impedance_log_transfer (ζ : ℂ) (s : ℝ) (hf : g.rightProper c ζ s ≠ 0) :
    g.impedance c ζ = g.transferImpedance c (energy ζ) s
      (g.rightMom c ζ s/g.rightProper c ζ s) := by
  unfold impedance transferImpedance
  rw [g.centerA_log_transfer c ζ s hf,g.centerB_log_transfer c ζ s hf,mul_div_mul_left _ _ hf]

theorem admittance_log_transfer (ζ : ℂ) (s : ℝ) (hf : g.rightProper c ζ s ≠ 0) :
    g.admittance c ζ = g.transferAdmittance c (energy ζ) s
      (g.rightMom c ζ s/g.rightProper c ζ s) := by
  unfold admittance transferAdmittance
  rw [g.centerA_log_transfer c ζ s hf,g.centerB_log_transfer c ζ s hf,mul_div_mul_left _ _ hf]

theorem transfer_cross (e : ℂ) (s : ℝ) (ell μ : ℂ) :
    g.transferB c e s ell*g.transferA c e s μ-g.transferB c e s μ*g.transferA c e s ell=ell-μ := by
  unfold transferA transferB
  linear_combination (ell-μ)*(g.parityWronskian_one c e s)

theorem transferImpedance_difference (e : ℂ) (s : ℝ) (ell μ : ℂ)
    (hell : g.transferA c e s ell ≠ 0) (hμ : g.transferA c e s μ ≠ 0) :
    g.transferImpedance c e s ell-g.transferImpedance c e s μ =
    (ell-μ)/(g.transferA c e s ell*g.transferA c e s μ) := by
  unfold transferImpedance
  field_simp [hell,hμ]
  linear_combination g.transfer_cross c e s ell μ

theorem transferAdmittance_difference (e : ℂ) (s : ℝ) (ell μ : ℂ)
    (hell : g.transferB c e s ell ≠ 0) (hμ : g.transferB c e s μ ≠ 0) :
    g.transferAdmittance c e s ell-g.transferAdmittance c e s μ =
    (μ-ell)/(g.transferB c e s ell*g.transferB c e s μ) := by
  unfold transferAdmittance
  field_simp [hell,hμ]
  linear_combination -g.transfer_cross c e s ell μ

end LogGeometry

namespace RayData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

theorem jost_ne_of_normalized {x : ℝ} (hf : d.normalizedJost x ≠ 0) : d.jost x ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) hf

theorem logarithmicMomentum_eq {x : ℝ} (hf : d.normalizedJost x ≠ 0) :
    d.spatialMomentum x/d.jost x=I*q-d.riccati x := by
  unfold spatialMomentum jost riccati
  rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  field_simp [hf]

theorem ray_cast_R {v : ℝ} (h : y=v) :
    (h ▸ d : RayData k n c v q).R=d.R := by subst v; rfl

theorem ray_cast_state {v : ℝ} (h : y=v) (x : ℝ) :
    ((h ▸ d : RayData k n c v q).jost x,(h ▸ d : RayData k n c v q).spatialMomentum x) =
      (d.jost x,d.spatialMomentum x) := by subst v; rfl

end RayData

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ}
variable (m : MovingFamily g c 0)

def realRay {x : ℝ} (hx : m.cutoff < x) : RayData k n c 0 (g.movingQ x) := by
  have he : turnShift k n 0=0 := by simp [turnShift]
  exact he ▸ m.ray hx

theorem realRay_R {x : ℝ} (hx : m.cutoff < x) : (m.realRay hx).R=m.baseRay.R := by
  unfold realRay
  exact (m.ray hx).ray_cast_R _

theorem realRay_global {x : ℝ} (hx : m.cutoff < x) :
    (g.rightProper c (g.movingZ x) (g.generator.distance x),
      g.rightMom c (g.movingZ x) (g.generator.distance x)) =
      ((m.realRay hx).jost x,(m.realRay hx).spatialMomentum x) := by
  have h := m.extState_global hx
  rw [LogGeometry.deck_zero] at h
  have h' := m.extState_endpoint hx
  have hs : shifted (turnShift k n 0) x=(x:ℂ) := by simp [turnShift,shifted]
  rw [hs] at h'
  unfold LogGeometry.rightProper LogGeometry.rightMom
  rw [g.generator.U_distance,← h,h']
  unfold realRay
  exact ((m.ray hx).ray_cast_state _ x).symm

theorem realRay_impedance {x : ℝ} (hx : m.cutoff < x)
    (hf : (m.realRay hx).normalizedJost x ≠ 0) :
    g.impedance c (g.movingZ x) =
      g.transferImpedance c (LogGeometry.energy (g.movingZ x)) (g.generator.distance x)
        (I*g.movingQ x-(m.realRay hx).riccati x) := by
  have h := m.realRay_global hx
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only at h₁ h₂
  rw [g.impedance_log_transfer c _ _ (h₁.trans_ne ((m.realRay hx).jost_ne_of_normalized hf)),
    h₁,h₂,(m.realRay hx).logarithmicMomentum_eq hf]

theorem realRay_admittance {x : ℝ} (hx : m.cutoff < x)
    (hf : (m.realRay hx).normalizedJost x ≠ 0) :
    g.admittance c (g.movingZ x) =
      g.transferAdmittance c (LogGeometry.energy (g.movingZ x)) (g.generator.distance x)
        (I*g.movingQ x-(m.realRay hx).riccati x) := by
  have h := m.realRay_global hx
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only at h₁ h₂
  rw [g.admittance_log_transfer c _ _ (h₁.trans_ne ((m.realRay hx).jost_ne_of_normalized hf)),
    h₁,h₂,(m.realRay hx).logarithmicMomentum_eq hf]

end MovingFamily
end M15.Normalized.ComplexGeometry
