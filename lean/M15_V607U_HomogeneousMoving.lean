import M15_V607T_ScaledSpatialAudit

/-! Homogeneous moving-frame matching on every logarithmic sheet.
No division by the outgoing solution at the matching point, and no
assumption that its logarithmic derivative is uniformly bounded. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def homogeneousMovingFrame (ζ : ℂ) (w : ℂ) (d : ℝ) : State :=
  regularFrame w d (g.rightProper c ζ d) (g.rightMom c ζ d)

theorem homogeneousMovingA_exact (ζ w : ℂ) (d : ℝ) (he : energy ζ = -w^2) :
    g.centerA c ζ=frameDet (g.homogeneousMovingFrame c ζ w d) (g.innerFrame c (0,1) w d) := by
  rw [g.centerA_transfer c ζ d,he]
  change _=frameDet (regularFrame w d (g.rightProper c ζ d) (g.rightMom c ζ d))
    (regularFrame w d (g.oddBasis c (-w^2) d) (g.oddMom c (-w^2) d))
  unfold frameDet
  rw [regularFrame_preserves_det]
  ring

theorem homogeneousMovingB_exact (ζ w : ℂ) (d : ℝ) (he : energy ζ = -w^2) :
    g.centerB c ζ=frameDet (g.innerFrame c (1,0) w d) (g.homogeneousMovingFrame c ζ w d) := by
  rw [g.centerB_transfer c ζ d,he]
  change _=frameDet (regularFrame w d (g.evenBasis c (-w^2) d) (g.evenMom c (-w^2) d))
    (regularFrame w d (g.rightProper c ζ d) (g.rightMom c ζ d))
  unfold frameDet
  rw [regularFrame_preserves_det]

def homogeneousTaylorA (w : ℂ) (d : ℝ) (N : ℕ) (z : State) : ℂ :=
  frameDet z (g.movingCentralTaylor c (0,1) w d N)

def homogeneousTaylorB (w : ℂ) (d : ℝ) (N : ℕ) (z : State) : ℂ :=
  frameDet (g.movingCentralTaylor c (1,0) w d N) z

theorem homogeneousTaylor_joint_error :
    ∃ C : ℝ, 0≤C ∧ ∀ (ζ w : ℂ) (d : ℝ), energy ζ = -w^2 →
    8≤d → ‖w‖*d≤1 → ∀ N : ℕ, 0<N → ∀ z : State,
      let U := g.homogeneousMovingFrame c ζ w d
      let E := 2*‖U-z‖*max (‖g.innerFrame c (0,1) w d‖) (‖g.innerFrame c (1,0) w d‖)+
        C*‖z‖/d*(1/2:ℝ)^N
      ‖g.centerA c ζ-g.homogeneousTaylorA c w d N z‖≤E ∧
      ‖g.centerB c ζ-g.homogeneousTaylorB c w d N z‖≤E := by
  obtain ⟨K,hK,h⟩ := g.scaled_central_geometric c
  refine ⟨4*K,by positivity,fun ζ w d he hd hw N hn z => ?_⟩
  dsimp only
  let U := g.homogeneousMovingFrame c ζ w d
  let a := g.innerFrame c (0,1) w d
  let b := g.innerFrame c (1,0) w d
  have hodd : ‖((0,1):State)‖=1 := by simp [Prod.norm_def]
  have heven : ‖((1,0):State)‖=1 := by simp [Prod.norm_def]
  have ha := h (0,1) w d hd hw N hn
  have hb := h (1,0) w d hd hw N hn
  rw [hodd,mul_one] at ha
  rw [heven,mul_one] at hb
  constructor
  · rw [g.homogeneousMovingA_exact c ζ w d he,homogeneousTaylorA]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (frameDet z a) _).trans (add_le_add ?_ ?_)
    · rw [frameDet_sub_left]
      exact (frameDet_norm_bound _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    · rw [frameDet_sub_right]
      exact (frameDet_norm_bound _ _).trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring))
  · rw [g.homogeneousMovingB_exact c ζ w d he,homogeneousTaylorB]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (frameDet b z) _).trans (add_le_add ?_ ?_)
    · rw [frameDet_sub_right]
      refine (frameDet_norm_bound _ _).trans ?_
      rw [mul_comm (2*‖b‖),← mul_assoc,mul_comm ‖U-z‖ 2]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · rw [frameDet_sub_left]
      refine (frameDet_norm_bound _ _).trans ?_
      calc
        _ = 2*‖z‖*‖b-g.movingCentralTaylor c (1,0) w d N‖ := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

theorem homogeneousTaylor_all_sheets (x : ℝ) (hx : 0<x) (hd : 8≤g.generator.distance x) :
    ∃ C : ℝ, 0≤C ∧ ∀ j : ℤ, ∀ N : ℕ, 0<N →
      let d := g.generator.distance x
      let w := ((1/d:ℝ):ℂ)
      let ζ := deck j (g.movingZ x)
      let z := g.homogeneousMovingFrame c ζ w d
      ‖g.centerA c ζ-g.homogeneousTaylorA c w d N z‖≤C*‖z‖/d*(1/2:ℝ)^N ∧
      ‖g.centerB c ζ-g.homogeneousTaylorB c w d N z‖≤C*‖z‖/d*(1/2:ℝ)^N := by
  obtain ⟨C,hC,h⟩ := g.homogeneousTaylor_joint_error c
  refine ⟨C,hC,fun j N hN => ?_⟩
  dsimp only
  let d := g.generator.distance x
  let w := ((1/d:ℝ):ℂ)
  let ζ := deck j (g.movingZ x)
  have hd0 : 0<d := by change 8≤d at hd; linarith
  have hw : ‖w‖*d≤1 := by
    dsimp [w]
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    field_simp [hd0.ne']
  have H := h ζ w d (g.energy_moving_sheet hx j) hd hw N hN (g.homogeneousMovingFrame c ζ w d)
  simpa only [sub_self,norm_zero,mul_zero,zero_mul,zero_add] using H

end M15.Normalized.ComplexGeometry.LogGeometry
