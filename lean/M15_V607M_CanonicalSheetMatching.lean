import M15_V607M_ConnectorMomentum
import M15_V607M_CanonicalBridge
import M15_V607L_JostFiniteParts

/-! The deterministic inner finite-part scheme is matched to the
actual transported radial approximation on every fixed sheet.
Both inner and outer errors are chosen independently. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

include m in
theorem movingSheetMomentum_bound :
    ∀ᶠ x : ℝ in atTop, ‖g.movingSheetMomentum c j x‖≤3/g.generator.distance x := by
  obtain ⟨K,A,hK,hA,h⟩ := m.interaction_uniform_bound
  filter_upwards [h,eventually_gt_atTop m.cutoff] with x hx hc
  let y := turnShift k n j
  have hd := g.movingD_pos (m.pos_of_cutoff hc)
  have h0 := hx 0 right_mem_uIcc
  have hy := hx y left_mem_uIcc
  have hs : m.S x y≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hy.2.2.1)
  have hn : m.S x 0≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h0.2.2.1)
  rw [← m.connectorMomentum_exact hc hs hn,connectorMomentum,m.interactionRecover_exact]
  dsimp only
  rw [show (m.U x 0/m.S x y)/(m.S x 0/m.S x y)=m.U x 0/m.S x 0 by field_simp [hs,hn],norm_mul]
  have hquot : ‖m.U x 0/m.S x 0‖≤2 := by
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr (by linarith [h0.2.2.1,h0.2.2.2.2])
  have hsub : ‖m.U x 0/m.S x 0-1‖≤3 := by
    have H := norm_sub_le (m.U x 0/m.S x 0) (1:ℂ)
    rw [norm_one] at H
    linarith
  rw [LogGeometry.movingR,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hd.le]
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)

theorem radialSheetMomentum_bound (s : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop,
      ‖m.radialSheetMomentum x s (s+1)‖≤C/g.generator.distance x := by
  obtain ⟨C,hC,h⟩ := m.radialSheetMomentum_accuracy s
  refine ⟨3+C,by positivity,?_⟩
  filter_upwards [h,m.movingSheetMomentum_bound,
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (1:ℝ))] with x hx ha hd
  let d := g.generator.distance x
  change 1≤d at hd
  have hd0 : 0<d := zero_lt_one.trans_le hd
  have H := norm_sub_le_norm_sub_add_norm_sub (m.radialSheetMomentum x s (s+1)) (g.movingSheetMomentum c j x) 0
  rw [sub_zero,sub_zero,norm_sub_rev] at H
  have hp : d≤d^(2*s+3) := by
    simpa only [pow_one] using pow_le_pow_right₀ hd (show 1≤2*s+3 by omega)
  change ‖g.movingSheetMomentum c j x‖≤3/d at ha
  change ‖m.radialSheetMomentum x s (s+1)‖≤(3+C)/d
  exact H.trans ((add_le_add (hx.trans (div_le_div_of_nonneg_left hC hd0 hp)) ha).trans_eq (by ring))

def canonicalTransferA (x : ℝ) (s : ℕ) : ℂ :=
  let d := g.generator.distance x
  g.finitePartTransferA c (fun i => g.canonicalSpatialModel c (0,1) i (4*s+6)) d
    (2*s+4) (4*s+4) (m.radialSheetMomentum x s (s+1))

def canonicalTransferB (x : ℝ) (s : ℕ) : ℂ :=
  let d := g.generator.distance x
  g.finitePartTransferB c (fun i => g.canonicalSpatialModel c (1,0) i (4*s+6)) d
    (2*s+4) (4*s+4) (m.radialSheetMomentum x s (s+1))

theorem canonical_sheet_transfer_accuracy (s : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop,
      let d := g.generator.distance x
      let e := energy (deck j (g.movingZ x))
      let a := g.movingSheetMomentum c j x
      ‖g.transferA c e d a-m.canonicalTransferA x s‖≤C/d^(2*s+2) ∧
      ‖g.transferB c e d a-m.canonicalTransferB x s‖≤C/d^(2*s+2) := by
  obtain ⟨C,hC,hpar⟩ := g.moving_parity_bound c
  obtain ⟨D,hD,hmom⟩ := m.radialSheetMomentum_accuracy s
  obtain ⟨M,hM,hb⟩ := m.radialSheetMomentum_bound s
  obtain ⟨CO,TO,hCO,hTO,hFO,hO⟩ := g.canonical_endpoint_radial_accuracy c (0,1) (2*s+2)
  obtain ⟨CE,TE,hCE,hTE,hFE,hE⟩ := g.canonical_endpoint_radial_accuracy c (1,0) (2*s+2)
  let K := max CO CE
  have hK : 0≤K := hCO.trans (le_max_left _ _)
  let L := Real.cosh 1*(1+M)
  have hL : 0≤L := by dsimp [L]; positivity
  refine ⟨C*D+2*L*K,by positivity,?_⟩
  filter_upwards [hmom,hb,eventually_ge_atTop (1:ℝ),
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (max TO TE))] with x hm hb hx hd
  dsimp only
  let d := g.generator.distance x
  let a := g.movingSheetMomentum c j x
  let b := m.radialSheetMomentum x s (s+1)
  let r := ((1/d:ℝ):ℂ)
  change max TO TE≤d at hd
  have hd1 : 1≤d := by linarith [hTO.trans ((le_max_left TO TE).trans hd)]
  have hd0 := zero_lt_one.trans_le hd1
  have henergy : energy (deck j (g.movingZ x))=-r^2 := g.energy_moving_sheet (zero_lt_one.trans_le hx) j
  have hF : ‖normalizedOutgoingFrame d b‖≤L := by
    rw [normalizedOutgoingFrame,regularFrame_real (by positivity : (1/d:ℝ)≠0)]
    refine (freeFrame_matching_bound hd1 1 b).trans ?_
    rw [norm_one]
    have hbd := mul_le_mul_of_nonneg_left hb hd0.le
    rw [show d*(M/d)=M by field_simp] at hbd
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.cosh_pos _).le
  obtain ⟨hP1,hP2⟩ := hpar x hx j
  rw [henergy] at hP1 hP2
  have hOE := (hO d ((le_max_left TO TE).trans hd)).trans
    (div_le_div_of_nonneg_right (le_max_left CO CE) (by positivity))
  have hEE := (hE d ((le_max_right TO TE).trans hd)).trans
    (div_le_div_of_nonneg_right (le_max_right CO CE) (by positivity))
  have hO' : ‖g.innerFrame c (0,1) r d -
      g.finitePartEndpoint c (fun i => g.canonicalSpatialModel c (0,1) i (4*s+6)) d (2*s+4) (4*s+4)‖≤K/d^(2*s+2) := by
    simpa only [show 2*(2*s+2)+2=4*s+6 by omega,show 2*s+2+2=2*s+4 by omega,show 2*(2*s+2)=4*s+4 by omega] using hOE
  have hE' : ‖g.innerFrame c (1,0) r d -
      g.finitePartEndpoint c (fun i => g.canonicalSpatialModel c (1,0) i (4*s+6)) d (2*s+4) (4*s+4)‖≤K/d^(2*s+2) := by
    simpa only [show 2*(2*s+2)+2=4*s+6 by omega,show 2*s+2+2=2*s+4 by omega,show 2*(2*s+2)=4*s+4 by omega] using hEE
  have outer (v : ℝ) (hv : 0≤v) (hle : v≤C*d) :
      ‖a-b‖*v≤C*D/d^(2*s+2) := by
    refine (mul_le_mul hm hle hv (by positivity)).trans_eq ?_
    rw [show 2*s+3=(2*s+2)+1 by omega,pow_succ]
    field_simp [hd0.ne'] <;> ring
  rw [henergy]
  constructor
  · refine (g.finitePartTransferA_error c _ d _ _ a b).trans ?_
    exact (add_le_add (outer _ (norm_nonneg _) hP2)
      (mul_le_mul (mul_le_mul_of_nonneg_left hF (by norm_num)) hO' (norm_nonneg _) (by positivity))).trans_eq (by ring)
  · refine (g.finitePartTransferB_error c _ d _ _ a b).trans ?_
    exact (add_le_add (outer _ (norm_nonneg _) hP1)
      (mul_le_mul (mul_le_mul_of_nonneg_left hF (by norm_num)) hE' (norm_nonneg _) (by positivity))).trans_eq (by ring)

end M15.Normalized.ComplexGeometry.MovingFamily
