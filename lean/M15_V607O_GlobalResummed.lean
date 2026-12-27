import M15_V607O_ResummationCertificate

/-! Adaptive global resummation on the entire logarithmic cover, away
from genuine poles. A common index is allowed to depend on the point
and tolerance, and is determined by a computable-form certificate
on the two truncated entire series. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def resummedA (ζ : ℂ) (N : ℕ) : ℂ := entirePartialSum (g.centerA c) ζ N
def resummedB (ζ : ℂ) (N : ℕ) : ℂ := entirePartialSum (g.centerB c) ζ N

def resummedPairError (ζ : ℂ) (N : ℕ) : ℝ :=
  max (entireCauchyError (g.centerA c) ζ N) (entireCauchyError (g.centerB c) ζ N)

def resummedCoreScale (R : ℝ) (e : ℂ) : ℝ :=
  1+‖g.evenOp c R e‖+‖g.oddOp c R e‖

def resummedCertificate (R : ℝ) (ζ : ℂ) (ε : ℝ) (N : ℕ) : Prop :=
  quotientCertificate (g.resummedA c ζ N) (g.resummedB c ζ N)
    (g.resummedPairError c ζ N) (ε/g.resummedCoreScale c R (energy ζ))

theorem resummedCoreScale_pos (R : ℝ) (e : ℂ) : 0<g.resummedCoreScale c R e := by
  unfold resummedCoreScale; positivity

theorem resummedPairError_tendsto (ζ : ℂ) :
    Tendsto (g.resummedPairError c ζ) atTop (𝓝 0) := by
  simpa only [max_self,resummedPairError] using
    (entireCauchyError_tendsto (g.centerA c) ζ).max (entireCauchyError_tendsto (g.centerB c) ζ)

theorem resummedPair_error (ζ : ℂ) (N : ℕ) :
    ‖g.centerA c ζ-g.resummedA c ζ N‖≤g.resummedPairError c ζ N ∧
    ‖g.centerB c ζ-g.resummedB c ζ N‖≤g.resummedPairError c ζ N :=
  ⟨(entirePartialSum_error (g.centerA_entire_diff c) ζ N).trans (le_max_left _ _),
   (entirePartialSum_error (g.centerB_entire_diff c) ζ N).trans (le_max_right _ _)⟩

theorem resummedCertificate_eventually (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0)
    {ε : ℝ} (hε : 0<ε) : ∀ᶠ N : ℕ in atTop, g.resummedCertificate c R ζ ε N := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c hw
  exact quotientCertificate_eventually
    (entirePartialSum_tendsto (g.centerA_entire_diff c) ζ)
    (entirePartialSum_tendsto (g.centerB_entire_diff c) ζ)
    (g.resummedPairError_tendsto c ζ) ha hb
    (div_pos hε (g.resummedCoreScale_pos c R (energy ζ)))

theorem resummedCertificate_sound (R : ℝ) (ζ : ℂ) {ε : ℝ} (hε : 0<ε) (N : ℕ)
    (h : g.resummedCertificate c R ζ ε N) :
    let a := g.resummedA c ζ N
    let b := g.resummedB c ζ N
    a≠0 ∧ b≠0 ∧ g.W c ζ≠0 ∧
    ‖g.impedance c ζ-b/a‖≤ε ∧ ‖g.admittance c ζ-a/b‖≤ε ∧
    ‖g.projectiveOp c R ζ-g.finitePartProjectiveOp c R (energy ζ) a b‖≤ε := by
  dsimp only
  let a := g.resummedA c ζ N
  let b := g.resummedB c ζ N
  let e := energy ζ
  let S := g.resummedCoreScale c R e
  have hS := g.resummedCoreScale_pos c R e
  obtain ⟨hA,hB⟩ := g.resummedPair_error c ζ N
  obtain ⟨ha,hb,hAn,hBn,hI,hH⟩ := quotientCertificate_sound h hA hB
  change ‖g.impedance c ζ-b/a‖≤ε/S at hI
  change ‖g.admittance c ζ-a/b‖≤ε/S at hH
  have hS1 : 1≤S := by unfold S resummedCoreScale; linarith [norm_nonneg (g.evenOp c R e),norm_nonneg (g.oddOp c R e)]
  have hεS : ε/S≤ε := div_le_self hε.le hS1
  refine ⟨ha,hb,?_,hI.trans hεS,hH.trans hεS,?_⟩
  · rw [g.W_center]; exact mul_ne_zero (mul_ne_zero (by norm_num) hAn) hBn
  unfold projectiveOp finitePartProjectiveOp
  rw [show g.crossOp c R e+g.admittance c ζ • g.evenOp c R e+g.impedance c ζ • g.oddOp c R e-
      (g.crossOp c R e+(a/b) • g.evenOp c R e+(b/a) • g.oddOp c R e)=
      (g.admittance c ζ-a/b) • g.evenOp c R e+(g.impedance c ζ-b/a) • g.oddOp c R e by
      simp only [sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) (ContinuousLinearMap.opNorm_smul_le _ _)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hI (norm_nonneg _))).trans ?_
  rw [← mul_add]
  have hsum : ‖g.evenOp c R e‖+‖g.oddOp c R e‖≤S := by unfold S resummedCoreScale; linarith
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hε.le hS.le)).trans_eq (div_mul_cancel₀ _ hS.ne')

/-- Least successful index, computed from the actual certificate. At poles
or nonpositive tolerances the test need not succeed; return 0 there. -/
def resummedOrder (R : ℝ) (ζ : ℂ) (ε : ℝ) : ℕ := by
  classical
  exact
  if h : ∃ N, g.resummedCertificate c R ζ ε N then Nat.find h else 0

theorem resummedOrder_certified (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0)
    {ε : ℝ} (hε : 0<ε) :
    g.resummedCertificate c R ζ ε (g.resummedOrder c R ζ ε) := by
  classical
  have h := (g.resummedCertificate_eventually c R ζ hw hε).exists
  unfold resummedOrder
  rw [dif_pos h]
  exact Nat.find_spec h

theorem resummedOrder_minimal (R : ℝ) (ζ : ℂ) (ε : ℝ) {N : ℕ}
    (hN : g.resummedCertificate c R ζ ε N) : g.resummedOrder c R ζ ε≤N := by
  classical
  have h : ∃ N, g.resummedCertificate c R ζ ε N := ⟨N,hN⟩
  unfold resummedOrder
  rw [dif_pos h]
  exact Nat.find_min' h hN

/-- Simultaneous unweighted absolute tolerance, on every regular point,
using an adaptive number of terms of one fixed coefficient sequence. -/
theorem global_resummed_accuracy (R : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ ζ : ℂ, g.W c ζ≠0 →
    let N := g.resummedOrder c R ζ ε
    let a := g.resummedA c ζ N
    let b := g.resummedB c ζ N
    a≠0 ∧ b≠0 ∧
    ‖g.impedance c ζ-b/a‖≤ε ∧ ‖g.admittance c ζ-a/b‖≤ε ∧
    ‖g.projectiveOp c R ζ-g.finitePartProjectiveOp c R (energy ζ) a b‖≤ε := by
  intro ζ hw
  obtain ⟨ha,hb,_,hi,hj,ho⟩ := g.resummedCertificate_sound c R ζ hε _
    (g.resummedOrder_certified c R ζ hw hε)
  exact ⟨ha,hb,hi,hj,ho⟩

theorem all_regular_sheets_resummed_accuracy (R : ℝ) (ζ : ℂ) {ε : ℝ} (hε : 0<ε) :
    ∀ j : ℤ, g.W c (deck j ζ)≠0 →
      let w := deck j ζ
      let N := g.resummedOrder c R w ε
      let a := g.resummedA c w N
      let b := g.resummedB c w N
      a≠0 ∧ b≠0 ∧ ‖g.impedance c w-b/a‖≤ε ∧ ‖g.admittance c w-a/b‖≤ε ∧
      ‖g.projectiveOp c R w-g.finitePartProjectiveOp c R (energy ζ) a b‖≤ε := by
  intro j hw
  have he : energy (deck j ζ)=energy ζ := by simp [energy,deck_exp]
  simpa only [he] using g.global_resummed_accuracy c R hε (deck j ζ) hw

end M15.Normalized.ComplexGeometry.LogGeometry
