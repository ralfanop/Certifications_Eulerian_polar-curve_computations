import M15_V607M_InteractionFrame

/-! Bounds on the actual interaction frame on each fixed sheet.
No estimate across an unbounded winding number is asserted. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Interval
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

theorem arc_phase_bound :
    ∀ᶠ x : ℝ in atTop, ∀ v∈uIcc (turnShift k n j) 0,
      ‖m.arcE x v‖≤Real.exp 4 ∧ ‖m.arcF x v‖≤Real.exp 4 := by
  let y := turnShift k n j
  have h := (joint_distance_normalized g.hk g.hn (abs_nonneg y)).norm.eventually_lt_const
    (by norm_num : ‖(1:ℂ)‖<2)
  obtain ⟨R,hR⟩ := tail_eventually_uniform h
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop m.cutoff] with x hx hc
  intro v hv
  have hd := g.movingD_pos (m.pos_of_cutoff hc)
  have h' := (hR x hx v (abs_le_of_uIcc_zero (show v∈uIcc 0 y by rwa [uIcc_comm]))).le
  change ‖m.distState x v/((g.generator.distance x:ℂ)*phase k n v)‖≤2 at h'
  rw [norm_div,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg hd.le] at h'
  have hr : ‖g.movingR x*m.distState x v‖≤2 := by
    simpa [LogGeometry.movingR,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,div_eq_mul_inv,mul_comm] using h'
  have h2 : ‖2*g.movingR x*m.distState x v‖≤4 := by
    rw [mul_assoc,norm_mul,Complex.norm_ofNat]
    linarith
  constructor
  · rw [arcE,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h2)
  · rw [arcF,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rwa [norm_neg]))

theorem interaction_uniform_bound :
    ∃ K A : ℝ, 0≤K ∧ 0≤A ∧
      ∀ᶠ x : ℝ in atTop, ∀ v∈uIcc (turnShift k n j) 0,
        ‖m.arcInteraction x v‖≤K/g.generator.distance x^2 ∧
        ‖m.interactionState x v‖≤A ∧
        1/2≤‖m.S x v‖ ∧ ‖m.S x v‖≤2 ∧ ‖m.U x v‖≤1 := by
  let y := turnShift k n j
  let C := Real.exp 4
  have hC : 1≤C := by dsimp [C]; exact Real.one_le_exp (by norm_num)
  obtain ⟨R,M,D,hR,hM,hD,hcoeff⟩ := moving_coeff_bounds g.hk g.hn c (abs_nonneg y)
  obtain ⟨T,E,hT,hE,hsmall⟩ := m.connector_uniform_small
  refine ⟨D*C*(1+C),4*(1+C),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop T,eventually_gt_atTop m.cutoff,
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (2*E+2)),m.arc_phase_bound] with x hx ht hcut hd hb
  intro v hv
  have hd0 := g.movingD_pos (m.pos_of_cutoff hcut)
  change 2*E+2≤g.generator.distance x at hd
  have hs : E/g.generator.distance x^2≤1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (g.generator.distance x-1)]
  have hS (w : ℝ) (hw : w∈uIcc y 0) : ‖m.S x w-1‖≤1/2 ∧ ‖m.U x w‖≤1/2 := by
    have h := hsmall x ht w (by rwa [uIcc_comm] at hw)
    exact ⟨((norm_fst_le _).trans h).trans hs,((norm_snd_le _).trans h).trans hs⟩
  have hSv (w : ℝ) (hw : w∈uIcc y 0) : 1/2≤‖m.S x w‖ ∧ ‖m.S x w‖≤2 := by
    have h := (hS w hw).1
    have h1 := norm_sub_norm_le (1:ℂ) (m.S x w)
    rw [norm_one,norm_sub_rev] at h1
    have h2 := norm_sub_norm_le (m.S x w) (1:ℂ)
    rw [norm_one] at h2
    constructor <;> linarith
  have hsy := (hSv y left_mem_uIcc).1
  have hcoef := (hcoeff x hx v (abs_le_of_uIcc_zero (by rwa [uIcc_comm] at hv))).2
  have hcoef' : ‖m.arcD x v‖≤D/g.generator.distance x^2 := hcoef
  have hK := interactionKernel_bound (m.arcD x v) (m.arcE x v) (m.arcF x v) (m.arcEF x v) hC
    (hb v hv).1 (hb v hv).2
  refine ⟨hK.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef' (by positivity : 0≤C))
    (by positivity : 0≤1+C)).trans_eq (by ring)),?_,(hSv v hv).1,(hSv v hv).2,
    (hS v hv).2.trans (by norm_num)⟩
  unfold interactionState
  apply norm_prod_le_iff.mpr
  constructor
  · rw [norm_div]
    refine (div_le_iff₀ (by linarith : 0<‖m.S x y‖)).mpr ?_
    have hh := norm_sub_le (m.S x v) (m.U x v/2)
    rw [norm_div,Complex.norm_ofNat] at hh
    nlinarith [hh,(hSv v hv).2,(hS v hv).2,mul_nonneg (show 0≤C by positivity) (show 0≤‖m.S x y‖-1/2 by linarith)]
  · rw [norm_div,norm_mul]
    refine (div_le_iff₀ (by linarith : 0<‖m.S x y‖)).mpr ?_
    have hh := mul_le_mul (hb v hv).2 (hS v hv).2 (norm_nonneg _) (by positivity : 0≤C)
    nlinarith [hh,mul_nonneg (show 0≤C by positivity) (show 0≤‖m.S x y‖-1/2 by linarith)]

/-- For an arbitrary ray seed approximation, the actual normalized
interaction state is recovered to independently selectable precision. -/
theorem interaction_picard_error :
    ∃ K A : ℝ, 0≤K ∧ 0≤A ∧
      ∀ᶠ x : ℝ in atTop, ∀ (v : State) (e : ℝ), 0≤e →
        ‖m.interactionState x (turnShift k n j)-v‖≤e →
        ∀ N : ℕ, ∀ t∈uIcc (turnShift k n j) 0,
          ‖m.interactionState x t-connectorPicard (m.arcInteraction x) (turnShift k n j) v N t‖≤
            2*e+2*A*(K/g.generator.distance x^2)^N := by
  obtain ⟨K,A,hK,hA,h⟩ := m.interaction_uniform_bound
  let y := turnShift k n j
  let L := K*|y|
  refine ⟨L,A,by dsimp [L]; positivity,hA,?_⟩
  filter_upwards [h,eventually_gt_atTop m.cutoff,
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (2*L+2))] with x hx hcut hd
  intro v e he hv N t ht
  have hd0 := g.movingD_pos (m.pos_of_cutoff hcut)
  change 2*L+2≤g.generator.distance x at hd
  have hL : 0≤L := by dsimp [L]; positivity
  have hs : (K/g.generator.distance x^2)*|0-y|≤1/2 := by
    rw [zero_sub,abs_neg,show K/g.generator.distance x^2*|y|=L/g.generator.distance x^2 by dsimp [L]; ring]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (g.generator.distance x-1)]
  have hder (t : ℝ) (ht : t∈uIcc y 0) := m.interactionState_deriv hcut
    ((abs_le_of_uIcc_zero (show t∈uIcc 0 y by rwa [uIcc_comm])).trans_lt m.inside)
  have h' := connectorPicard_error (m.arcInteraction_continuousOn hcut) hder
    (show 0≤K/g.generator.distance x^2 by positivity) (fun t ht => (hx t ht).1)
    hA (fun t ht => (hx t ht).2.1) he v hv hs N t ht
  rw [zero_sub,abs_neg,show K/g.generator.distance x^2*|y|=L/g.generator.distance x^2 by dsimp [L]; ring] at h'
  exact h'

end M15.Normalized.ComplexGeometry.MovingFamily
