import M15_V607T_ScaledResummation

/-! The frequency-independent central Taylor coefficients in the actual
Jost determinant at the singular endpoint. The connector momentum may
be exact or independently approximated on any sheet. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def movingTaylorTransferA (d : ℝ) (N : ℕ) (b : ℂ) : ℂ :=
  frameDet (normalizedOutgoingFrame d b) (g.movingCentralTaylor c (0,1) ((1/d:ℝ):ℂ) d N)

def movingTaylorTransferB (d : ℝ) (N : ℕ) (b : ℂ) : ℂ :=
  frameDet (g.movingCentralTaylor c (1,0) ((1/d:ℝ):ℂ) d N) (normalizedOutgoingFrame d b)

theorem movingTaylorTransferA_error (d : ℝ) (N : ℕ) (a b : ℂ) :
    let e := -((1/d:ℝ):ℂ)^2
    ‖g.transferA c e d a-g.movingTaylorTransferA c d N b‖≤
      ‖a-b‖*‖g.oddBasis c e d‖+2*‖normalizedOutgoingFrame d b‖*
        ‖g.innerFrame c (0,1) ((1/d:ℝ):ℂ) d-g.movingCentralTaylor c (0,1) ((1/d:ℝ):ℂ) d N‖ := by
  dsimp only
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.transferA c (-((1/d:ℝ):ℂ)^2) d b) _).trans (add_le_add ?_ ?_)
  · rw [g.transferA_sub,norm_mul,norm_neg]
  · rw [g.transferA_regularFrame,movingTaylorTransferA,frameDet_sub_right]
    exact frameDet_norm_bound _ _

theorem movingTaylorTransferB_error (d : ℝ) (N : ℕ) (a b : ℂ) :
    let e := -((1/d:ℝ):ℂ)^2
    ‖g.transferB c e d a-g.movingTaylorTransferB c d N b‖≤
      ‖a-b‖*‖g.evenBasis c e d‖+2*‖normalizedOutgoingFrame d b‖*
        ‖g.innerFrame c (1,0) ((1/d:ℝ):ℂ) d-g.movingCentralTaylor c (1,0) ((1/d:ℝ):ℂ) d N‖ := by
  dsimp only
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.transferB c (-((1/d:ℝ):ℂ)^2) d b) _).trans (add_le_add ?_ ?_)
  · rw [g.transferB_sub,norm_mul]
  · rw [g.transferB_regularFrame,movingTaylorTransferB,frameDet_sub_left]
    exact (frameDet_norm_bound _ _).trans_eq (by ring)

theorem finite_movingTaylor_transfer (S : Finset ℤ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let e := energy (deck j (g.movingZ x))
      let a := g.movingSheetMomentum c j x
      ∀ N : ℕ, 0<N →
      ‖g.transferA c e d a-g.movingTaylorTransferA c d N a‖≤C/d*(1/2:ℝ)^N ∧
      ‖g.transferB c e d a-g.movingTaylorTransferB c d N a‖≤C/d*(1/2:ℝ)^N := by
  obtain ⟨C,hC,h⟩ := g.scaled_central_geometric c
  let L := 4*Real.cosh 1
  have hL : 0≤L := by dsimp [L]; positivity
  refine ⟨4*L*C,by positivity,?_⟩
  have hm := finite_eventually_uniform S _ (fun j _ => (g.canonicalSheetFamily c j).movingSheetMomentum_bound)
  filter_upwards [hm,eventually_ge_atTop (1:ℝ),
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (8:ℝ))] with x hx hx1 hd
  intro j hj
  dsimp only
  intro N hN
  let d := g.generator.distance x
  let r := ((1/d:ℝ):ℂ)
  let a := g.movingSheetMomentum c j x
  have hd0 : 0<d := by change 8≤d at hd; linarith
  have hd1 : 1≤d := by change 8≤d at hd; linarith
  have he : energy (deck j (g.movingZ x))=-r^2 := g.energy_moving_sheet (zero_lt_one.trans_le hx1) j
  have hr : ‖r‖*d≤1 := by
    change ‖((1/d:ℝ):ℂ)‖*d≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    field_simp [hd0.ne']
  have ha : ‖normalizedOutgoingFrame d a‖≤L := by
    rw [normalizedOutgoingFrame,regularFrame_real (by positivity : (1/d:ℝ)≠0)]
    refine (freeFrame_matching_bound hd1 1 a).trans ?_
    have H := mul_le_mul_of_nonneg_left (hx j hj) hd0.le
    change d*‖a‖≤d*(3/d) at H
    rw [show d*(3/d)=3 by field_simp] at H
    rw [norm_one]
    dsimp [L]
    rw [mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith : 1+d*‖a‖≤4) (Real.cosh_pos _).le
  have ho := h (0,1) r d hd hr N hN
  have heven := h (1,0) r d hd hr N hN
  have hodd : ‖((0,1):State)‖=1 := by simp [Prod.norm_def]
  have hev : ‖((1,0):State)‖=1 := by simp [Prod.norm_def]
  rw [hodd,mul_one] at ho
  rw [hev,mul_one] at heven
  rw [he]
  constructor
  · have H := g.movingTaylorTransferA_error c d N a a
    simp only [sub_self,norm_zero,zero_mul,zero_add] at H
    exact H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) ho (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · have H := g.movingTaylorTransferB_error c d N a a
    simp only [sub_self,norm_zero,zero_mul,zero_add] at H
    exact H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) heven (norm_nonneg _) (by positivity)).trans_eq (by ring))

end M15.Normalized.ComplexGeometry.LogGeometry
