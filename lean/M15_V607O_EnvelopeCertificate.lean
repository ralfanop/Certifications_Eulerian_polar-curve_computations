import M15_V607O_DeckCoefficientExtraction

/-! Fully finite approximants with the stopping tests based on fixed
core envelopes and entire determinant envelopes, not on the exact
unknown operator at the evaluation point. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology Complex Metric
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem resummedCoreScale_envelope (R : ℝ) (hR : 0<R) {e : ℂ} (he : ‖e‖≤R/4) :
    g.resummedCoreScale c R e≤1+4*g.coreCauchyEnvelope c R := by
  let M := g.coreCauchyEnvelope c R
  have hM := g.coreCauchyEnvelope_pos c R
  have hsub : closedBall (0:ℂ) (R/2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hr : 0<R/2 := by positivity
  have hz : ‖e‖/(R/2)≤1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hb (F : ℂ→g.CoreOp c R) (hF : AnalyticOnNhd ℂ F (ball 0 R))
      (hFM : diskEnvelope F (R/2)≤M) : ‖F e‖≤2*M := by
    have h := diskTaylor_remainder (hF.differentiableOn.mono hsub) hr hM.le
      (fun w hw => (diskEnvelope_bound (hF.continuousOn.mono hsub) hw).trans hFM) hz 0
    simpa only [Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one] using h
  have hE := hb _ (g.evenOp_analytic c R) ((le_max_left _ _).trans (le_max_right _ _))
  have hO := hb _ (g.oddOp_analytic c R) ((le_max_right _ _).trans (le_max_right _ _))
  unfold resummedCoreScale
  change 1+‖g.evenOp c R e‖+‖g.oddOp c R e‖≤1+4*M
  linarith

def envelopeCertificate (R : ℝ) (ζ : ℂ) (ε : ℝ) (N : ℕ) : Prop :=
  quotientCertificate (g.resummedA c ζ N) (g.resummedB c ζ N)
    (g.resummedPairError c ζ N) (ε/(1+4*g.coreCauchyEnvelope c R))

theorem envelopeCertificate_eventually (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0)
    {ε : ℝ} (hε : 0<ε) : ∀ᶠ N : ℕ in atTop, g.envelopeCertificate c R ζ ε N := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c hw
  have hM := g.coreCauchyEnvelope_pos c R
  exact quotientCertificate_eventually
    (entirePartialSum_tendsto (g.centerA_entire_diff c) ζ)
    (entirePartialSum_tendsto (g.centerB_entire_diff c) ζ)
    (g.resummedPairError_tendsto c ζ) ha hb (div_pos hε (by positivity))

theorem envelopeCertificate_sound (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) {ε : ℝ} (hε : 0<ε) (N : ℕ)
    (h : g.envelopeCertificate c R ζ ε N) :
    let a := g.resummedA c ζ N
    let b := g.resummedB c ζ N
    a≠0 ∧ b≠0 ∧ g.W c ζ≠0 ∧
    ‖g.impedance c ζ-b/a‖≤ε ∧ ‖g.admittance c ζ-a/b‖≤ε ∧
    ‖g.projectiveOp c R ζ-g.finitePartProjectiveOp c R (energy ζ) a b‖≤ε := by
  apply g.resummedCertificate_sound c R ζ hε N
  obtain ⟨hd,hE,hcert⟩ := h
  refine ⟨hd,hE,hcert.trans ?_⟩
  have hscale := g.resummedCoreScale_envelope c R hR he
  apply mul_le_mul_of_nonneg_right
  · exact div_le_div_of_nonneg_left hε.le (g.resummedCoreScale_pos c R (energy ζ)) hscale
  · positivity

def envelopeResummedOrder (R : ℝ) (ζ : ℂ) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ N, g.envelopeCertificate c R ζ ε N then Nat.find h else 0

theorem envelopeResummedOrder_certified (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0)
    {ε : ℝ} (hε : 0<ε) :
    g.envelopeCertificate c R ζ ε (g.envelopeResummedOrder c R ζ ε) := by
  classical
  have h := (g.envelopeCertificate_eventually c R ζ hw hε).exists
  unfold envelopeResummedOrder
  rw [dif_pos h]
  exact Nat.find_spec h

theorem envelope_resummed_operator_accuracy (R : ℝ) (hR : 0<R) {ε : ℝ} (hε : 0<ε) :
    ∀ ζ : ℂ, ‖energy ζ‖≤R/4 → g.W c ζ≠0 →
      let N := g.envelopeResummedOrder c R ζ (ε/2)
      let a := g.resummedA c ζ N
      let b := g.resummedB c ζ N
      let L := g.coreResummedOrder c R a b (ε/2)
      a≠0 ∧ b≠0 ∧ ‖g.impedance c ζ-b/a‖≤ε ∧ ‖g.admittance c ζ-a/b‖≤ε ∧
      ‖g.projectiveOp c R ζ-g.corePolynomial c R (energy ζ) a b L‖≤ε := by
  intro ζ he hw
  dsimp only
  have hε' : 0<ε/2 := by positivity
  let N := g.envelopeResummedOrder c R ζ (ε/2)
  let a := g.resummedA c ζ N
  let b := g.resummedB c ζ N
  let L := g.coreResummedOrder c R a b (ε/2)
  obtain ⟨ha,hb,_,hi,hj,ho⟩ := g.envelopeCertificate_sound c R hR ζ he hε' N
    (g.envelopeResummedOrder_certified c R ζ hw hε')
  have hc := (g.corePolynomial_error c R hR he a b L).trans
    (g.coreResummedOrder_certified c R a b hε')
  refine ⟨ha,hb,hi.trans (by linarith),hj.trans (by linarith),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g.finitePartProjectiveOp c R (energy ζ) a b) _).trans
    ((add_le_add ho hc).trans_eq (by ring))

theorem envelope_resummed_all_sheets (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) {ε : ℝ} (hε : 0<ε) :
    ∀ j : ℤ, g.W c (deck j ζ)≠0 →
      let w := deck j ζ
      let N := g.envelopeResummedOrder c R w (ε/2)
      let a := g.resummedA c w N
      let b := g.resummedB c w N
      let L := g.coreResummedOrder c R a b (ε/2)
      a≠0 ∧ b≠0 ∧ ‖g.impedance c w-b/a‖≤ε ∧ ‖g.admittance c w-a/b‖≤ε ∧
      ‖g.projectiveOp c R w-g.corePolynomial c R (energy ζ) a b L‖≤ε := by
  intro j hw
  have h : energy (deck j ζ)=energy ζ := by simp [energy,deck_exp]
  have hh : ‖energy (deck j ζ)‖≤R/4 := by rwa [h]
  simpa only [h] using g.envelope_resummed_operator_accuracy c R hR hε (deck j ζ) hh hw

end M15.Normalized.ComplexGeometry.LogGeometry
