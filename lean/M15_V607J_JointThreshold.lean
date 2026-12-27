import M15_V607J_AbsoluteCoefficients

/-! Joint absolute coefficients, jump coefficients, denominators and
deck-scale remainders on one growing window. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def absoluteThresholdErrors (R : ℝ) (ε : ℝ) (j : ℤ) (r : ℝ) : Prop :=
  if g.zeroA c=0 then
    ‖(g.Hat c j r-g.zeroA c/g.zeroB c-(r:ℂ)/(g.zeroB c)^2)/(r:ℂ)^2-g.admittanceQuadratic c‖<ε ∧
    ‖g.Iat c j r-(g.zeroB c)^2/(r:ℂ)-(-g.admittanceQuadratic c/(1/(g.zeroB c)^2)^2)‖<ε ∧
    ‖g.projectiveOp c R (deck j (thresholdChart r))-((g.zeroB c)^2/(r:ℂ)) • g.oddOp c R 0-
      g.oddLaurentConstantOp c R‖<ε
  else if g.zeroB c=0 then
    ‖(g.Iat c j r-g.zeroB c/g.zeroA c+(r:ℂ)/(g.zeroA c)^2)/(r:ℂ)^2-g.impedanceQuadratic c‖<ε ∧
    ‖g.Hat c j r+(g.zeroA c)^2/(r:ℂ)-(-g.impedanceQuadratic c/(-1/(g.zeroA c)^2)^2)‖<ε ∧
    ‖g.projectiveOp c R (deck j (thresholdChart r))+((g.zeroA c)^2/(r:ℂ)) • g.evenOp c R 0-
      g.evenLaurentConstantOp c R‖<ε
  else
    ‖(g.Iat c j r-g.zeroB c/g.zeroA c+(r:ℂ)/(g.zeroA c)^2)/(r:ℂ)^2-g.impedanceQuadratic c‖<ε ∧
    ‖(g.Hat c j r-g.zeroA c/g.zeroB c-(r:ℂ)/(g.zeroB c)^2)/(r:ℂ)^2-g.admittanceQuadratic c‖<ε ∧
    ‖((r:ℂ)^2)⁻¹ • (g.projectiveOp c R (deck j (thresholdChart r))-g.zeroOp c R-
      (r:ℂ) • g.linearOp c R)-g.quadraticOp c R‖<ε

theorem actual_absolute_eventually (R : ℝ) (hR : 0<R) {ε : ℝ} (hε : 0<ε) (j : ℤ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), g.absoluteThresholdErrors c R ε j r := by
  by_cases ha : g.zeroA c=0
  · have hb := (laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_left (fun h => h ha)
    filter_upwards [eventually_norm_error (g.sheet_admittance_quadratic c j hb) hε,
      eventually_norm_error (g.sheet_odd_laurent_constant c j ha hb) hε,
      eventually_norm_error (g.global_odd_laurent_constant c R hR j ha hb) hε] with r h1 h2 h3
    simp only [absoluteThresholdErrors,ha,if_true]
    exact ⟨by simpa only [ha] using h1,h2,h3⟩
  · by_cases hb : g.zeroB c=0
    · filter_upwards [eventually_norm_error (g.sheet_impedance_quadratic c j ha) hε,
        eventually_norm_error (g.sheet_even_laurent_constant c j ha hb) hε,
        eventually_norm_error (g.global_even_laurent_constant c R hR j ha hb) hε] with r h1 h2 h3
      simp only [absoluteThresholdErrors,ha,if_false,hb,if_true]
      exact ⟨by simpa only [hb] using h1,h2,h3⟩
    · filter_upwards [eventually_norm_error (g.sheet_impedance_quadratic c j ha) hε,
        eventually_norm_error (g.sheet_admittance_quadratic c j hb) hε,
        eventually_norm_error (g.global_regular_quadratic c R hR j ha hb) hε] with r h1 h2 h3
      simp only [absoluteThresholdErrors,ha,hb,if_false]
      exact ⟨h1,h2,h3⟩

theorem actual_joint_threshold_coefficients (R : ℝ) (hR : 0<R) :
    ∃ W : ℝ→ℕ, Tendsto W (𝓝[>] (0:ℝ)) atTop ∧
      Tendsto (fun r => 1/((W r:ℝ)+1)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ r, W r≤slowSheetCap r) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i∈sheetBox (W r), ∀ j∈sheetBox (W r),
        g.jointErrorConditions c R (1/((W r:ℝ)+1)) i j r ∧
        g.absoluteThresholdErrors c R (1/((W r:ℝ)+1)) j r ∧
        ‖windingDisplacement j/(radialLog r:ℂ)‖≤1/(2*Real.sqrt (radialLog r)) ∧
        (∀ a N : ℕ,
          ‖1/(shiftedLog (radialLog r) j)^(a+1)-shiftedInversePolynomial a N (radialLog r) j‖≤
            chooseTailConstant a N*‖windingDisplacement j‖^N/(radialLog r)^(a+1+N)) ∧
        ∀ N : ℕ, ‖Complex.log (shiftedLog (radialLog r) j)-shiftedIteratedPolynomial (N+1) (radialLog r) j‖≤
          2*‖windingDisplacement j‖^(N+1)/(radialLog r)^(N+1) := by
  obtain ⟨W,hW,hcap,h⟩ := joint_window_with_log_cap
    (fun m i j r => g.jointErrorConditions c R (1/((m:ℝ)+1)) i j r ∧
      g.absoluteThresholdErrors c R (1/((m:ℝ)+1)) j r)
    (fun m i j => (g.actual_joint_eventually c R hR (by positivity) i j).and
      (g.actual_absolute_eventually c R hR (by positivity) j))
  refine ⟨W,hW,tendsto_one_div_add_atTop_nhds_zero_nat.comp hW,hcap,?_⟩
  filter_upwards [h,radialLog_atTop.eventually (eventually_ge_atTop (1:ℝ))] with r hr he
  intro i hi j hj
  have hj' := sheetBox_mono (hcap r) hj
  have hh := hr (W r) le_rfl i hi j hj
  exact ⟨hh.1,hh.2,relative_log_displacement_bound he hj',
    fun a N => shiftedInverse_remainder a N (zero_lt_one.trans_le he) j (relative_log_displacement_half he hj'),
    fun N => shiftedIterated_remainder N (zero_lt_one.trans_le he) j (relative_log_displacement_half he hj')⟩

end M15.Normalized.ComplexGeometry.LogGeometry
