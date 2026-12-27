import M15_V607I_TransferDenominators

/-! Stable transfer from any sufficiently accurate endpoint logarithmic
momentum to the actual global scalar ratios and weighted operator.
The same constants work on a whole prescribed finite family of sheets. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem moving_core_operator_bound (R : ℝ) (hR : 0<R) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ x : ℝ in atTop, ∀ j : ℤ,
      ‖g.evenOp c R (energy (deck j (g.movingZ x)))‖+
      ‖g.oddOp c R (energy (deck j (g.movingZ x)))‖ ≤ M := by
  have hE := (g.moving_radius_tendsto).eventually ((radial_core_limit
    (g.evenOp_analytic c R 0 (mem_ball_self hR))).norm.eventually
      (gt_mem_nhds (show ‖g.evenOp c R 0‖<‖g.evenOp c R 0‖+1 by linarith)))
  have hO := (g.moving_radius_tendsto).eventually ((radial_core_limit
    (g.oddOp_analytic c R 0 (mem_ball_self hR))).norm.eventually
      (gt_mem_nhds (show ‖g.oddOp c R 0‖<‖g.oddOp c R 0‖+1 by linarith)))
  refine ⟨‖g.evenOp c R 0‖+‖g.oddOp c R 0‖+2,by positivity,?_⟩
  filter_upwards [hE,hO,eventually_ge_atTop (1:ℝ)] with x he ho hx
  intro j
  have henergy : energy (deck j (g.movingZ x))=energy (g.movingZ x) := by simp [energy,deck_exp]
  rw [henergy]
  change ‖g.evenOp c R (energy (g.movingZ x))‖<‖g.evenOp c R 0‖+1 at he
  change ‖g.oddOp c R (energy (g.movingZ x))‖<‖g.oddOp c R 0‖+1 at ho
  linarith

theorem scalar_transfer_stability (e : ℂ) (d : ℝ) (a b : ℂ) {C δ : ℝ}
    (hC : 0<C) (hδ : 0<δ) (hd : 0<d)
    (hE : ‖g.evenBasis c e d‖≤C*d) (hO : ‖g.oddBasis c e d‖≤C*d)
    (hA : δ/d≤‖g.transferA c e d a‖) (hB : δ/d≤‖g.transferB c e d a‖)
    (herr : ‖a-b‖≤δ/(2*C*d^2)) :
    let K := 2*d^2/δ^2
    δ/(2*d)≤‖g.transferA c e d b‖ ∧ δ/(2*d)≤‖g.transferB c e d b‖ ∧
      g.transferA c e d b≠0 ∧ g.transferB c e d b≠0 ∧
      ‖g.transferImpedance c e d a-g.transferImpedance c e d b‖≤K*‖a-b‖ ∧
      ‖g.transferAdmittance c e d a-g.transferAdmittance c e d b‖≤K*‖a-b‖ := by
  dsimp only
  have hA0 : g.transferA c e d a≠0 := norm_pos_iff.mp ((div_pos hδ hd).trans_le hA)
  have hB0 : g.transferB c e d a≠0 := norm_pos_iff.mp ((div_pos hδ hd).trans_le hB)
  have hSmall : ‖a-b‖*(C*d)≤(δ/d)/2 := by
    apply (mul_le_mul_of_nonneg_right herr (by positivity)).trans_eq
    field_simp [hC.ne',hd.ne']; ring
  have hAp : ‖g.transferA c e d b-g.transferA c e d a‖≤(δ/d)/2 := by
    rw [norm_sub_rev,g.transferA_sub,norm_mul,norm_neg]
    exact (mul_le_mul_of_nonneg_left hO (norm_nonneg _)).trans hSmall
  have hBp : ‖g.transferB c e d b-g.transferB c e d a‖≤(δ/d)/2 := by
    rw [norm_sub_rev,g.transferB_sub,norm_mul]
    exact (mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans hSmall
  obtain ⟨hA',hAn⟩ := lower_bound_perturbation (div_pos hδ hd) hA hAp
  obtain ⟨hB',hBn⟩ := lower_bound_perturbation (div_pos hδ hd) hB hBp
  have helper {u v : ℂ} (hu : δ/d≤‖u‖) (hv : (δ/d)/2≤‖v‖) :
      ‖a-b‖/(‖u‖*‖v‖)≤(2*d^2/δ^2)*‖a-b‖ := by
    have hprod := mul_le_mul hu hv (by positivity) (norm_nonneg _)
    refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity : 0<(δ/d)*((δ/d)/2)) hprod).trans_eq ?_
    field_simp [hδ.ne',hd.ne']; ring
  have hA'' : δ/(2*d)≤‖g.transferA c e d b‖ := by convert hA' using 1 <;> ring
  have hB'' : δ/(2*d)≤‖g.transferB c e d b‖ := by convert hB' using 1 <;> ring
  refine ⟨hA'', hB'',hAn,hBn,?_,?_⟩
  · rw [g.transferImpedance_norm c e d a b hA0 hAn]
    exact helper hA hA'
  · rw [g.transferAdmittance_norm c e d a b hB0 hBn]
    exact helper hB hB'

theorem finite_sheet_momentum_global (S : Finset ℤ) (R : ℝ) (hR : 0<R) :
    ∃ C δ M : ℝ, 0<C ∧ 0<δ ∧ 0<M ∧
      ∀ᶠ x : ℝ in atTop, ∀ j∈S, ∀ b : ℂ,
        let d := g.generator.distance x
        let ζ := deck j (g.movingZ x)
        let e := energy ζ
        let a := g.movingSheetMomentum c j x
        ‖a-b‖≤δ/(2*C*d^2) →
          δ/(2*d)≤‖g.transferA c e d b‖ ∧ δ/(2*d)≤‖g.transferB c e d b‖ ∧
          g.transferA c e d b≠0 ∧ g.transferB c e d b≠0 ∧
          ‖g.impedance c ζ-g.transferImpedance c e d b‖≤(2*d^2/δ^2)*‖a-b‖ ∧
          ‖g.admittance c ζ-g.transferAdmittance c e d b‖≤(2*d^2/δ^2)*‖a-b‖ ∧
          ‖g.projectiveOp c R ζ-g.transferOp c R e d b‖≤
            (M*(2*d^2/δ^2))*‖a-b‖ := by
  obtain ⟨C,hC,hbasis⟩ := g.moving_parity_bound c
  obtain ⟨δ,hδ,hden⟩ := g.finite_moving_transfer_lower c S
  obtain ⟨M,hM,hcore⟩ := g.moving_core_operator_bound c R hR
  refine ⟨C,δ,M,hC,hδ,hM,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hden,hcore,g.finite_matching_proper_upper_nonzero c S] with x hx hden hcore hf
  intro j hj b
  dsimp only
  intro he
  let d := g.generator.distance x
  let ζ := deck j (g.movingZ x)
  let e := energy ζ
  let a := g.movingSheetMomentum c j x
  have hd := g.movingD_pos (zero_lt_one.trans_le hx)
  obtain ⟨hE,hO⟩ := hbasis x hx j
  obtain ⟨hA,hB⟩ := hden j hj
  obtain ⟨ha,hbb,hAn,hBn,hI,hD⟩ := g.scalar_transfer_stability c e d a b hC hδ hd hE hO hA hB he
  have hfg := (hf j hj).1
  have hi : g.impedance c ζ=g.transferImpedance c e d a := g.impedance_log_transfer c ζ d hfg
  have hda : g.admittance c ζ=g.transferAdmittance c e d a := g.admittance_log_transfer c ζ d hfg
  have hop : g.projectiveOp c R ζ=g.transferOp c R e d a := by
    unfold projectiveOp transferOp
    rw [← hi,← hda]
  rw [← hi] at hI
  rw [← hda] at hD
  refine ⟨ha,hbb,hAn,hBn,hI,hD,?_⟩
  rw [hop]
  unfold transferOp
  have hdiff : g.crossOp c R e + g.transferAdmittance c e d a • g.evenOp c R e +
      g.transferImpedance c e d a • g.oddOp c R e -
      (g.crossOp c R e+g.transferAdmittance c e d b • g.evenOp c R e+
        g.transferImpedance c e d b • g.oddOp c R e) =
      (g.transferAdmittance c e d a-g.transferAdmittance c e d b) • g.evenOp c R e+
        (g.transferImpedance c e d a-g.transferImpedance c e d b) • g.oddOp c R e := by
    simp only [sub_smul]; abel
  rw [hdiff]
  have hD' := hD
  have hI' := hI
  rw [hda] at hD'
  rw [hi] at hI'
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) (ContinuousLinearMap.opNorm_smul_le _ _)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hI' (norm_nonneg _))).trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (hcore j) (by positivity)).trans_eq (by ring)

end M15.Normalized.ComplexGeometry.LogGeometry
