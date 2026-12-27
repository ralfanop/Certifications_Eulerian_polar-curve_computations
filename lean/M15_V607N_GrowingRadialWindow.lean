import M15_V607N_UniformObstruction
import M15_V607J_ControlledWindow

/-! The correct simultaneous quantification: all prescribed finite
sheet indices and radial orders are eventually included in a growing
window, with one explicit error bound instead of sheet-dependent
constants. An unrestricted all-integer jump bound is false. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def radialWindowCondition (R : ℝ) (s : ℕ) (j : ℤ) (x : ℝ) : Prop :=
  let d := g.generator.distance x
  let ζ := deck j (g.movingZ x)
  let A := g.sheetTransferA c j x (s+1)
  let B := g.sheetTransferB c j x (s+1)
  A≠0 ∧ B≠0 ∧
  ‖g.impedance c ζ-B/A‖≤1/d^(2*s+1) ∧
  ‖g.admittance c ζ-A/B‖≤1/d^(2*s+1) ∧
  ‖g.projectiveOp c R ζ-g.finitePartProjectiveOp c R (energy ζ) A B‖≤1/d^(2*s+1)

theorem radialWindowCondition_eventually (R : ℝ) (hR : 0<R) (s : ℕ) (j : ℤ) :
    ∀ᶠ x : ℝ in atTop, g.radialWindowCondition c R s j x := by
  obtain ⟨C,hC,h⟩ := g.canonical_sheet_global_accuracy c {j} R hR s
  filter_upwards [h,(real_distance_atTop g.hk n).eventually (eventually_ge_atTop (max C 1))] with x hx hd
  let d := g.generator.distance x
  have hd1 : 1≤d := (le_max_right C 1).trans hd
  have hd0 := zero_lt_one.trans_le hd1
  have hCd : C≤d := (le_max_left C 1).trans hd
  have hb : C/d^(2*s+2)≤1/d^(2*s+1) := by
    calc
      _ ≤ d/d^(2*s+2) := div_le_div_of_nonneg_right hCd (by positivity)
      _ = _ := by
        rw [show 2*s+2=(2*s+1)+1 by omega,pow_succ]
        field_simp [hd0.ne'] <;> ring
  obtain ⟨ha,hb',hi,hd',ho⟩ := hx j (by simp)
  exact ⟨ha,hb',hi.trans hb,hd'.trans hb,ho.trans hb⟩

theorem generator_inverse_radial_limit :
    Tendsto (fun r : ℝ => g.generator.U (1/r)) (𝓝[>] (0:ℝ)) atTop := by
  exact g.generator.distanceIso.symm.tendsto_atTop.comp
    (show Tendsto (fun r : ℝ => 1/r) (𝓝[>] (0:ℝ)) atTop by
      simpa only [one_div] using (tendsto_inv_nhdsGT_zero : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] (0:ℝ)) atTop))

/-- One cofinal sheet window works for all orders through its cutoff,
for both exact scalar ratios and the actual operator norm error, and
also for the previously certified jumps and denominator bounds. -/
theorem actual_joint_radial_log_window (R : ℝ) (hR : 0<R) :
    ∃ W : ℝ→ℕ, Tendsto W (𝓝[>] (0:ℝ)) atTop ∧
      (∀ r, W r≤slowSheetCap r) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s≤W r, ∀ i∈sheetBox (W r), ∀ j∈sheetBox (W r),
        g.radialWindowCondition c R s j (g.generator.U (1/r)) ∧
        g.jointErrorConditions c R (1/((s:ℝ)+1)) i j r ∧
        ‖windingDisplacement j/(radialLog r:ℂ)‖≤1/(2*Real.sqrt (radialLog r)) := by
  let P := fun s i j r => g.radialWindowCondition c R s j (g.generator.U (1/r)) ∧
    g.jointErrorConditions c R (1/((s:ℝ)+1)) i j r
  have hP (s : ℕ) (i j : ℤ) : ∀ᶠ r in 𝓝[>] (0:ℝ), P s i j r :=
    (g.generator_inverse_radial_limit.eventually (g.radialWindowCondition_eventually c R hR s j)).and
      (g.actual_joint_eventually c R hR (by positivity) i j)
  obtain ⟨W,hW,hcap,h⟩ := joint_window_with_log_cap P hP
  refine ⟨W,hW,hcap,?_⟩
  filter_upwards [h,radialLog_atTop.eventually (eventually_ge_atTop (1:ℝ))] with r hr he
  intro s hs i hi j hj
  obtain ⟨ha,hb⟩ := hr s hs i hi j hj
  exact ⟨ha,hb,relative_log_displacement_bound he (sheetBox_mono (hcap r) hj)⟩

end M15.Normalized.ComplexGeometry.LogGeometry
