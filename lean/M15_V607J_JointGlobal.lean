import M15_V607J_GlobalJumpCoefficients
import M15_V607J_JointWindows

/-! Joint asymptotics of the actual global ratios on a cofinal growing
sheet window, with a single error tolerance tending to zero, and
quantitative nonvanishing of the actual Jost denominators. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Topology
namespace M15.Threshold

theorem eventually_norm_error {E : Type*} [NormedAddCommGroup E] {f : ℝ→E} {v : E}
    (h : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 v)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ‖f r-v‖<ε := by
  have h' := (h.sub (tendsto_const_nhds (x:=v))).norm
  rw [sub_self,norm_zero] at h'
  exact h'.eventually (eventually_lt_nhds hε)

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem Aregularizer_norm {r : ℝ} (hr : 0<r) :
     ‖g.Aregularizer c r‖=if g.zeroA c=0 then r else 1 := by
  unfold Aregularizer
  split_ifs
  · rw [Complex.norm_real,Real.norm_of_nonneg hr.le]
  · exact norm_one

theorem Bregularizer_norm {r : ℝ} (hr : 0<r) :
     ‖g.Bregularizer c r‖=if g.zeroB c=0 then r else 1 := by
  unfold Bregularizer
  split_ifs
  · rw [Complex.norm_real,Real.norm_of_nonneg hr.le]
  · exact norm_one

theorem regularizer_product_norm {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    r≤‖g.Aregularizer c r‖*‖g.Bregularizer c r‖ := by
  rw [g.Aregularizer_norm c hr,g.Bregularizer_norm c hr]
  have hab := laplace_center_nonzero_state g.generator.scatteringProfile 1 c
  rcases hab with ha|hb
  · have ha' : g.zeroA c≠0 := ha
    simp [ha']; split_ifs <;> first | exact le_rfl | exact hr1
  · have hb' : g.zeroB c≠0 := hb
    simp [hb']; split_ifs <;> first | exact le_rfl | exact hr1

theorem regularized_A_lower (j : ℤ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ‖g.Acoefficient c‖/2≤‖g.Aat c j r/g.Aregularizer c r‖ :=
  eventual_norm_lower (g.Aregularized_limit c j) (g.Acoefficient_ne c)

theorem regularized_B_lower (j : ℤ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ‖g.Bcoefficient c‖/2≤‖g.Bat c j r/g.Bregularizer c r‖ :=
  eventual_norm_lower (g.Bregularized_limit c j) (g.Bcoefficient_ne c)

def commonDenominatorConstant : ℝ :=
  min (‖g.Acoefficient c‖/2) (min (‖g.Bcoefficient c‖/2) (‖g.Acoefficient c‖*‖g.Bcoefficient c‖/4))

theorem commonDenominatorConstant_pos : 0<g.commonDenominatorConstant c := by
  have ha := norm_pos_iff.mpr (g.Acoefficient_ne c)
  have hb := norm_pos_iff.mpr (g.Bcoefficient_ne c)
  unfold commonDenominatorConstant
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem actual_denominator_bounds (j : ℤ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let δ := g.commonDenominatorConstant c
      δ*r≤‖g.Aat c j r‖ ∧ δ*r≤‖g.Bat c j r‖ ∧
      δ*r≤‖g.Aat c j r*g.Bat c j r‖ ∧
      g.W c (deck j (thresholdChart r))≠0 := by
  filter_upwards [g.regularized_A_lower c j,g.regularized_B_lower c j,
    self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    g.sheet_W_eventually_ne c j] with r ha hb hr hr1 hw
  have hr0 : 0<r := hr
  have hrle : r≤1 := hr1.le
  let δ := g.commonDenominatorConstant c
  have hδ : 0<δ := g.commonDenominatorConstant_pos c
  have h1 : δ≤‖g.Acoefficient c‖/2 := min_le_left _ _
  have h2 : δ≤‖g.Bcoefficient c‖/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ≤‖g.Acoefficient c‖*‖g.Bcoefficient c‖/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hra : r≤‖g.Aregularizer c r‖ := by
    rw [g.Aregularizer_norm c hr0]
    split_ifs <;> linarith
  have hrb : r≤‖g.Bregularizer c r‖ := by
    rw [g.Bregularizer_norm c hr0]
    split_ifs <;> linarith
  have hna : 0<‖g.Aregularizer c r‖ := hr0.trans_le hra
  have hnb : 0<‖g.Bregularizer c r‖ := hr0.trans_le hrb
  rw [norm_div] at ha hb
  have ha' := (le_div_iff₀ hna).mp ha
  have hb' := (le_div_iff₀ hnb).mp hb
  refine ⟨(mul_le_mul (h1.trans le_rfl) hra hr0.le (by positivity)).trans ha',
    (mul_le_mul h2 hrb hr0.le (by positivity)).trans hb',?_,hw⟩
  rw [norm_mul]
  calc
    δ*r ≤ (‖g.Acoefficient c‖*‖g.Bcoefficient c‖/4)*
        (‖g.Aregularizer c r‖*‖g.Bregularizer c r‖) :=
      mul_le_mul h3 (g.regularizer_product_norm c hr0 hrle) hr0.le (by positivity)
    _ = (‖g.Acoefficient c‖/2*‖g.Aregularizer c r‖)*
        (‖g.Bcoefficient c‖/2*‖g.Bregularizer c r‖) := by ring
    _ ≤ _ := mul_le_mul ha' hb' (by positivity) (norm_nonneg _)

def jointErrorConditions (R : ℝ) (ε : ℝ) (i j : ℤ) (r : ℝ) : Prop :=
  ‖g.Aat c i r/g.Aregularizer c r-g.Acoefficient c‖<ε ∧
  ‖g.Bat c i r/g.Bregularizer c r-g.Bcoefficient c‖<ε ∧
  ‖(jumpScale c r*(g.Aregularizer c r)^2)*(g.Iat c j r-g.Iat c i r)-
      ((j-i:ℤ):ℂ)*g.impedanceJumpCoefficient c‖<ε ∧
  ‖(jumpScale c r*(g.Bregularizer c r)^2)*(g.Hat c j r-g.Hat c i r)-
      ((j-i:ℤ):ℂ)*g.admittanceJumpCoefficient c‖<ε ∧
  ‖(jumpScale c r*g.resonanceScale c r) •
      (g.projectiveOp c R (deck j (thresholdChart r))-g.projectiveOp c R (deck i (thresholdChart r)))-
      ((j-i:ℤ):ℂ) • g.operatorJumpCoefficient c R‖<ε ∧
  g.commonDenominatorConstant c*r≤‖g.Aat c i r‖ ∧
  g.commonDenominatorConstant c*r≤‖g.Bat c i r‖ ∧
  g.commonDenominatorConstant c*r≤‖g.Aat c i r*g.Bat c i r‖ ∧
  g.W c (deck i (thresholdChart r))≠0

theorem actual_joint_eventually (R : ℝ) (hR : 0<R) {ε : ℝ} (hε : 0<ε) (i j : ℤ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), g.jointErrorConditions c R ε i j r := by
  filter_upwards [eventually_norm_error (g.Aregularized_limit c i) hε,
    eventually_norm_error (g.Bregularized_limit c i) hε,
    eventually_norm_error (g.global_impedance_pair_coefficient c i j) hε,
    eventually_norm_error (g.global_admittance_pair_coefficient c i j) hε,
    eventually_norm_error (g.global_operator_pair_coefficient c R hR i j) hε,
    g.actual_denominator_bounds c i] with r hA hB hI hD hO hden
  exact ⟨hA,hB,hI,hD,hO,hden⟩

theorem actual_joint_growing_window (R : ℝ) (hR : 0<R) :
    ∃ W : ℝ→ℕ, Tendsto W (𝓝[>] (0:ℝ)) atTop ∧
      Tendsto (fun r => 1/((W r:ℝ)+1)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i∈sheetBox (W r), ∀ j∈sheetBox (W r),
        g.jointErrorConditions c R (1/((W r:ℝ)+1)) i j r := by
  obtain ⟨W,hW,h⟩ := joint_growing_sheet_window
    (fun m i j r => g.jointErrorConditions c R (1/((m:ℝ)+1)) i j r)
    (fun m i j => g.actual_joint_eventually c R hR (by positivity) i j)
  refine ⟨W,hW,tendsto_one_div_add_atTop_nhds_zero_nat.comp hW,?_⟩
  filter_upwards [h] with r hr
  exact hr (W r) le_rfl

end M15.Normalized.ComplexGeometry.LogGeometry
