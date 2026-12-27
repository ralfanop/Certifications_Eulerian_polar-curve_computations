import M15_V607J_JointGlobal
import M15_V607J_LogSheetTranslation

/-! The cofinal window can be chosen to lie inside a definite logarithmic
translation regime. Thus its exact Jost jump errors and the convergent
deck-coordinate expansions are controlled in the same joint limit. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Topology
namespace M15.Threshold

def radialLog (r : ℝ) := Real.log (1/r)

theorem radialLog_atTop : Tendsto radialLog (𝓝[>] (0:ℝ)) atTop := by
  unfold radialLog
  simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

def slowSheetCap (r : ℝ) : ℕ := ⌊Real.sqrt (radialLog r)/(4*Real.pi)⌋₊

theorem slowSheetCap_tendsto : Tendsto slowSheetCap (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [radialLog_atTop.eventually (eventually_ge_atTop (((N:ℝ)*(4*Real.pi))^2))] with r hr
  unfold slowSheetCap
  apply Nat.le_floor
  apply (le_div_iff₀ (by positivity : 0<4*Real.pi)).mpr
  have h0 : 0≤radialLog r := (sq_nonneg _).trans hr
  have hsq := Real.sq_sqrt h0
  nlinarith [Real.sqrt_nonneg (radialLog r)]

theorem windingDisplacement_norm (j : ℤ) :
    ‖windingDisplacement j‖ = 2*Real.pi*(j.natAbs:ℝ) := by
  unfold windingDisplacement
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  have hj : |(j:ℝ)|=(j.natAbs:ℝ) := by rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  rw [hj]
  norm_num
  <;> ring

theorem relative_log_displacement_bound {r : ℝ} (he : 1≤radialLog r)
    {j : ℤ} (hj : j ∈ sheetBox (slowSheetCap r)) :
    ‖windingDisplacement j/(radialLog r:ℂ)‖≤1/(2*Real.sqrt (radialLog r)) := by
  have he0 : 0<radialLog r := zero_lt_one.trans_le he
  have hp : 0<4*Real.pi := by positivity
  have hs : 0<Real.sqrt (radialLog r) := Real.sqrt_pos.mpr he0
  have hm : (j.natAbs:ℝ)≤Real.sqrt (radialLog r)/(4*Real.pi) :=
    (by exact_mod_cast mem_sheetBox.mp hj : (j.natAbs:ℝ)≤(slowSheetCap r:ℝ)).trans
      (Nat.floor_le (div_nonneg hs.le hp.le))
  have hm' := (le_div_iff₀ hp).mp hm
  have hsq := Real.sq_sqrt he0.le
  rw [norm_div,windingDisplacement_norm,Complex.norm_real,Real.norm_of_nonneg he0.le]
  apply (div_le_div_iff₀ he0 (by positivity : 0<2*Real.sqrt (radialLog r))).mpr
  have hh := mul_le_mul_of_nonneg_right hm' hs.le
  nlinarith

theorem relative_log_displacement_half {r : ℝ} (he : 1≤radialLog r)
    {j : ℤ} (hj : j∈sheetBox (slowSheetCap r)) :
    ‖windingDisplacement j/(radialLog r:ℂ)‖≤1/2 := by
  refine (relative_log_displacement_bound he hj).trans ?_
  have hh : 1≤Real.sqrt (radialLog r) := by
    have hsq := Real.sq_sqrt (zero_le_one.trans he)
    nlinarith [Real.sqrt_nonneg (radialLog r)]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

theorem joint_window_with_log_cap (P : ℕ→ℤ→ℤ→ℝ→Prop)
    (h : ∀ m i j, ∀ᶠ r in 𝓝[>] (0:ℝ), P m i j r) :
    ∃ W : ℝ→ℕ, Tendsto W (𝓝[>] (0:ℝ)) atTop ∧ (∀ r, W r≤slowSheetCap r) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ m≤W r, ∀ i∈sheetBox (W r), ∀ j∈sheetBox (W r), P m i j r := by
  obtain ⟨U,hU,h⟩ := joint_growing_sheet_window P h
  let W := fun r => min (U r) (slowSheetCap r)
  have hW : Tendsto W (𝓝[>] (0:ℝ)) atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [hU.eventually (eventually_ge_atTop N),slowSheetCap_tendsto.eventually (eventually_ge_atTop N)] with r h1 h2
    exact le_min h1 h2
  refine ⟨W,hW,fun r => min_le_right _ _,?_⟩
  filter_upwards [h] with r hr
  intro m hm i hi j hj
  have hWU : W r≤U r := min_le_left _ _
  exact hr m (hm.trans hWU) i (sheetBox_mono hWU hi) j (sheetBox_mono hWU hj)

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem actual_joint_controlled_window (R : ℝ) (hR : 0<R) :
    ∃ W : ℝ→ℕ, Tendsto W (𝓝[>] (0:ℝ)) atTop ∧
      Tendsto (fun r => 1/((W r:ℝ)+1)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i∈sheetBox (W r), ∀ j∈sheetBox (W r),
        g.jointErrorConditions c R (1/((W r:ℝ)+1)) i j r ∧
        ‖windingDisplacement j/(radialLog r:ℂ)‖≤1/(2*Real.sqrt (radialLog r)) ∧
        (∀ a N : ℕ,
          ‖1/(shiftedLog (radialLog r) j)^(a+1)-shiftedInversePolynomial a N (radialLog r) j‖≤
            chooseTailConstant a N*‖windingDisplacement j‖^N/(radialLog r)^(a+1+N)) ∧
        ∀ N : ℕ, ‖Complex.log (shiftedLog (radialLog r) j)-shiftedIteratedPolynomial (N+1) (radialLog r) j‖≤
          2*‖windingDisplacement j‖^(N+1)/(radialLog r)^(N+1) := by
  obtain ⟨W,hW,hcap,h⟩ := joint_window_with_log_cap
    (fun m i j r => g.jointErrorConditions c R (1/((m:ℝ)+1)) i j r)
    (fun m i j => g.actual_joint_eventually c R hR (by positivity) i j)
  refine ⟨W,hW,tendsto_one_div_add_atTop_nhds_zero_nat.comp hW,?_⟩
  filter_upwards [h,radialLog_atTop.eventually (eventually_ge_atTop (1:ℝ))] with r hr he
  intro i hi j hj
  have hj' := sheetBox_mono (hcap r) hj
  exact ⟨hr (W r) le_rfl i hi j hj,relative_log_displacement_bound he hj',
    fun a N => shiftedInverse_remainder a N (zero_lt_one.trans_le he) j (relative_log_displacement_half he hj'),
    fun N => shiftedIterated_remainder N (zero_lt_one.trans_le he) j (relative_log_displacement_half he hj')⟩

end M15.Normalized.ComplexGeometry.LogGeometry
