import M15_V607I_SheetUniformity

/-! Leading norm-scaled resolvent jumps cannot have a single bound on
all integral deck translates whenever their unit jump is nonzero.
This includes both resonance parities and the inverse-logarithmic
exceptional coupling. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def operatorSheetJump (R : ℝ) (j : ℤ) (r : ℝ) :=
  g.projectiveOp c R (deck j (thresholdChart r))-g.projectiveOp c R (deck 0 (thresholdChart r))

theorem regular_operator_no_all_sheet_bound (R : ℝ) (hR : 0<R) (ha : g.zeroA c≠0)
    (hb : g.zeroB c≠0) (s : ℝ→ℂ) {L : ℂ} (hL : L≠0)
    (h : ∀ j : ℤ, Tendsto (fun r => s r*g.Dat c 0 j r) (𝓝[>] (0:ℝ)) (𝓝 ((j:ℂ)*L))) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖s r • g.operatorSheetJump c R j r‖≤C := by
  apply integer_linear_limits_not_uniform
    (v:=(-L/(g.zeroB c)^2) • g.evenOp c R 0+(L/(g.zeroA c)^2) • g.oddOp c R 0)
  · exact g.regular_jump_coefficient_ne c R hR hL ha
  · intro j
    have hh := g.normalized_operator_jump c R hR 0 j ha hb (h j)
    convert hh using 1
    rw [smul_add,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring

theorem even_operator_no_all_sheet_bound (R : ℝ) (hR : 0<R) (ha : g.zeroA c≠0)
    (hb : g.zeroB c=0) (s : ℝ→ℂ) {L : ℂ} (hL : L≠0)
    (h : ∀ j : ℤ, Tendsto (fun r => s r*g.Dat c 0 j r) (𝓝[>] (0:ℝ)) (𝓝 ((j:ℂ)*L))) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(s r*(r:ℂ)^2) • g.operatorSheetJump c R j r‖≤C := by
  apply integer_linear_limits_not_uniform (v:=(-L*(g.zeroA c)^2) • g.evenOp c R 0)
  · exact g.even_jump_coefficient_ne c R hR hL ha
  · intro j
    have hh := g.even_normalized_operator_jump c R hR 0 j ha hb (h j)
    convert hh using 1
    rw [smul_smul]
    congr 1
    ring

theorem odd_operator_no_all_sheet_bound (R : ℝ) (hR : 0<R) (ha : g.zeroA c=0)
    (hb : g.zeroB c≠0) (s : ℝ→ℂ) {L : ℂ} (hL : L≠0)
    (h : ∀ j : ℤ, Tendsto (fun r => s r*g.Dat c 0 j r) (𝓝[>] (0:ℝ)) (𝓝 ((j:ℂ)*L))) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(s r*(r:ℂ)^2) • g.operatorSheetJump c R j r‖≤C := by
  apply integer_linear_limits_not_uniform (v:=(L*(g.zeroB c)^2) • g.oddOp c R 0)
  · exact g.odd_jump_coefficient_ne c R hR hL hb
  · intro j
    have hh := g.odd_normalized_operator_jump c R hR 0 j ha hb (h j)
    convert hh using 1
    rw [smul_smul]
    congr 1
    ring

def resonanceScale (r : ℝ) : ℂ := if g.zeroA c=0 ∨ g.zeroB c=0 then (r:ℂ)^2 else 1

theorem operator_no_all_sheet_bound (R : ℝ) (hR : 0<R) (s : ℝ→ℂ) {L : ℂ} (hL : L≠0)
    (h : ∀ j : ℤ, Tendsto (fun r => s r*g.Dat c 0 j r) (𝓝[>] (0:ℝ)) (𝓝 ((j:ℂ)*L))) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(s r*g.resonanceScale c r) • g.operatorSheetJump c R j r‖≤C := by
  have hab := laplace_center_nonzero_state g.generator.scatteringProfile 1 c
  by_cases ha : g.zeroA c=0
  · have hb := hab.resolve_left (fun h' => h' ha)
    simpa [resonanceScale,ha] using g.odd_operator_no_all_sheet_bound c R hR ha hb s hL h
  · by_cases hb : g.zeroB c=0
    · simpa [resonanceScale,hb] using g.even_operator_no_all_sheet_bound c R hR ha hb s hL h
    · simpa [resonanceScale,ha,hb] using g.regular_operator_no_all_sheet_bound c R hR ha hb s hL h

theorem cubic_operator_no_all_sheet_bound (R : ℝ) (hR : 0<R) (hc : c≠1/2) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(((r:ℂ)^3)⁻¹*g.resonanceScale c r) • g.operatorSheetJump c R j r‖≤C := by
  apply g.operator_no_all_sheet_bound c R hR _ (g.cubic_unit_jump_nonzero c hc)
  intro j
  rw [← cubic_jump_linear c j]
  simpa [Dat,cubicJump,div_eq_mul_inv,mul_comm] using g.actual_pair_cubic_frequency_limit c 0 j

theorem half_operator_no_all_sheet_bound (R : ℝ) (hR : 0<R) (hn : 1<n) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖((Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹*g.resonanceScale (1/2) r) •
        g.operatorSheetJump (1/2) R j r‖≤C := by
  apply g.operator_no_all_sheet_bound (1/2) R hR _
    (g.halfLogJump_ne hn (i:=0) (j:=1) (by decide))
  intro j
  rw [← half_log_jump_linear j]
  exact g.half_normalized_determinant_jump 0 j

end M15.Normalized.ComplexGeometry.LogGeometry
