import M15_V607L_JostFiniteParts
import M15_V607L_RadialAccuracy

/-! Joint matching with the previously certified outer Volterra log
polynomials on the principal sheet. The radial finite-part accuracy is
independently selectable; the determinant errors add rather than require
evaluating the inner Taylor expansion beyond its proved domain. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ}
variable (m : MovingFamily g c 0)

theorem principal_finitePart_outer_matching (s : ℕ) :
    ∃ (p : FormalMultilinearSeries ℝ LogTriple ℂ) (FO FE : ℕ→ℝ→State) (C K : ℝ),
      0<C ∧ 0≤K ∧
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) (movingPotentialLogGerm k n c z)) ∧
      (∀ i, SpatialModel (g.zeroKernelApprox c) (0,1) i (FO i)) ∧
      (∀ i, SpatialModel (g.zeroKernelApprox c) (1,0) i (FE i)) ∧
      ∀ L : ℕ, ∃ E H : ℕ→ℝ, (∀ i, 0≤E i) ∧ (∀ i, 0≤H i) ∧
        ∀ᶠ x : ℝ in atTop, ∀ Q : ℕ,
          let d := g.generator.distance x
          let e := energy (g.movingZ x)
          let a := g.movingSheetMomentum c 0 x
          let b := m.logPolynomialMomentum p x Q L
          let ε := C*logEndpointError E H d Q L/d^2+
            2*‖normalizedOutgoingFrame d b‖*K/d^s
          ‖g.transferA c e d a-g.finitePartTransferA c FO d (s+2) (2*s) b‖≤ε ∧
          ‖g.transferB c e d a-g.finitePartTransferB c FE d (s+2) (2*s) b‖≤ε := by
  obtain ⟨p,hp,h⟩ := m.logPolynomialMomentum_bound
  obtain ⟨FO,CO,TO,hCO,hTO,hFO,hO⟩ := g.finitePart_endpoint_radial_accuracy c (0,1) s
  obtain ⟨FE,CE,TE,hCE,hTE,hFE,hE⟩ := g.finitePart_endpoint_radial_accuracy c (1,0) s
  obtain ⟨C,hC,hpar⟩ := g.moving_parity_bound c
  obtain ⟨S,hS,hreg⟩ := m.realRay_eventual_regular
  let K := max CO CE
  have hK : 0≤K := hCO.trans (le_max_left _ _)
  refine ⟨p,FO,FE,C,K,hC,hK,hp,fun i => (hFO i).1,fun i => (hFE i).1,fun L => ?_⟩
  obtain ⟨T,hT,E,H,hEE,hHH,hL⟩ := h L
  refine ⟨E,H,hEE,hHH,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop S,eventually_gt_atTop m.cutoff,
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (max TO TE))] with x hx hxS hx' hd
  intro Q
  dsimp only
  let d := g.generator.distance x
  let a := g.movingSheetMomentum c 0 x
  let b := m.logPolynomialMomentum p x Q L
  let r := ((1/d:ℝ):ℂ)
  have hx1 : 1≤x := hT.trans hx
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have hd0 := g.movingD_pos hx0
  have hf := (hreg x hxS hx').1
  have hae : a=m.exactLogMomentum hx' := by
    unfold a movingSheetMomentum
    rw [deck_zero,m.realRay_logMomentum_global hx' hf]
  have ha : ‖a-b‖≤logEndpointError E H d Q L/d^3 := by
    rw [hae]
    exact hL x hx hx' Q
  have henergy : energy (g.movingZ x)=-r^2 := by
    have hh := g.energy_moving_sheet hx0 0
    rwa [deck_zero] at hh
  obtain ⟨hP1,hP2⟩ := hpar x hx1 0
  rw [deck_zero,henergy] at hP1 hP2
  have hOE := (hO d ((le_max_left TO TE).trans hd)).trans
    (div_le_div_of_nonneg_right (le_max_left CO CE) (by positivity))
  have hEE' := (hE d ((le_max_right TO TE).trans hd)).trans
    (div_le_div_of_nonneg_right (le_max_right CO CE) (by positivity))
  have outer (v : ℝ) (hv : 0≤v) (hle : v≤C*d) :
      ‖a-b‖*v≤C*logEndpointError E H d Q L/d^2 := by
    refine (mul_le_mul ha hle hv ((norm_nonneg _).trans ha)).trans_eq ?_
    field_simp [hd0.ne']; ring
  rw [henergy]
  constructor
  · refine (g.finitePartTransferA_error c FO d (s+2) (2*s) a b).trans ?_
    refine (add_le_add (outer _ (norm_nonneg _) hP2)
      (mul_le_mul_of_nonneg_left hOE (by positivity))).trans_eq ?_
    ring
  · refine (g.finitePartTransferB_error c FE d (s+2) (2*s) a b).trans ?_
    refine (add_le_add (outer _ (norm_nonneg _) hP1)
      (mul_le_mul_of_nonneg_left hEE' (by positivity))).trans_eq ?_
    ring

end M15.Normalized.ComplexGeometry.MovingFamily
