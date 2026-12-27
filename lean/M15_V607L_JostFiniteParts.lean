import M15_V607L_FinitePartBridge
import M15_V607I_LogGlobalTransfer

/-! Independent inner finite-part and outer logarithmic approximations
in the actual Jost determinants. The determinant perturbation bounds
apply to every sheet; the explicit outer log polynomial theorem used
below is the previously certified principal-sheet result. -/
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold
open M15.CentralODE M15.Normalized.ComplexGeometry.LogGeometry

theorem frameDet_sub_left (a b z : State) :
    frameDet a z-frameDet b z=frameDet (a-b) z := by
  simp [frameDet] <;> ring

theorem frameDet_sub_right (z a b : State) :
    frameDet z a-frameDet z b=frameDet z (a-b) := by
  simp [frameDet] <;> ring

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def normalizedOutgoingFrame (d : ℝ) (b : ℂ) : State :=
  regularFrame ((1/d:ℝ):ℂ) d 1 b

def finitePartTransferA (F : ℕ→ℝ→State) (d : ℝ) (N J : ℕ) (b : ℂ) : ℂ :=
  frameDet (normalizedOutgoingFrame d b) (g.finitePartEndpoint c F d N J)

def finitePartTransferB (F : ℕ→ℝ→State) (d : ℝ) (N J : ℕ) (b : ℂ) : ℂ :=
  frameDet (g.finitePartEndpoint c F d N J) (normalizedOutgoingFrame d b)

theorem transferA_regularFrame (d : ℝ) (b : ℂ) :
    g.transferA c (-((1/d:ℝ):ℂ)^2) d b=
      frameDet (normalizedOutgoingFrame d b) (g.innerFrame c (0,1) ((1/d:ℝ):ℂ) d) := by
  unfold frameDet normalizedOutgoingFrame innerFrame
  rw [regularFrame_preserves_det]
  simp [transferA,oddBasis,oddMom,mul_comm]

theorem transferB_regularFrame (d : ℝ) (b : ℂ) :
    g.transferB c (-((1/d:ℝ):ℂ)^2) d b=
      frameDet (g.innerFrame c (1,0) ((1/d:ℝ):ℂ) d) (normalizedOutgoingFrame d b) := by
  unfold frameDet normalizedOutgoingFrame innerFrame
  rw [regularFrame_preserves_det]
  simp [transferB,evenBasis,evenMom,mul_comm]

theorem finitePartTransferA_error (F : ℕ→ℝ→State) (d : ℝ) (N J : ℕ) (a b : ℂ) :
    let e := -((1/d:ℝ):ℂ)^2
    ‖g.transferA c e d a-g.finitePartTransferA c F d N J b‖≤
      ‖a-b‖*‖g.oddBasis c e d‖+
      2*‖normalizedOutgoingFrame d b‖*
        ‖g.innerFrame c (0,1) ((1/d:ℝ):ℂ) d-g.finitePartEndpoint c F d N J‖ := by
  dsimp only
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.transferA c (-((1/d:ℝ):ℂ)^2) d b) _).trans (add_le_add ?_ ?_)
  · rw [g.transferA_sub,norm_mul,norm_neg]
  · rw [g.transferA_regularFrame,finitePartTransferA,frameDet_sub_right]
    exact frameDet_norm_bound _ _

theorem finitePartTransferB_error (F : ℕ→ℝ→State) (d : ℝ) (N J : ℕ) (a b : ℂ) :
    let e := -((1/d:ℝ):ℂ)^2
    ‖g.transferB c e d a-g.finitePartTransferB c F d N J b‖≤
      ‖a-b‖*‖g.evenBasis c e d‖+
      2*‖normalizedOutgoingFrame d b‖*
        ‖g.innerFrame c (1,0) ((1/d:ℝ):ℂ) d-g.finitePartEndpoint c F d N J‖ := by
  dsimp only
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.transferB c (-((1/d:ℝ):ℂ)^2) d b) _).trans (add_le_add ?_ ?_)
  · rw [g.transferB_sub,norm_mul]
  · rw [g.transferB_regularFrame,finitePartTransferB,frameDet_sub_left]
    exact (frameDet_norm_bound _ _).trans_eq (by ring)

def finitePartProjectiveOp (R : ℝ) (e : ℂ) (A B : ℂ) :=
  g.crossOp c R e+(A/B) • g.evenOp c R e+(B/A) • g.oddOp c R e

/-- Simultaneous independent determinant errors, including resonances.
The conclusion applies to the finite-part approximants by the two
preceding bounds, for any finite prescribed family of sheets. -/
theorem finitePart_global_stability (S : Finset ℤ) (R : ℝ) (hR : 0<R) :
    ∃ δ M : ℝ, 0<δ ∧ 0<M ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let ζ := deck j (g.movingZ x)
      let e := energy ζ
      let a := g.movingSheetMomentum c j x
      let A := g.transferA c e d a
      let B := g.transferB c e d a
      ∀ A' B' : ℂ, ‖A'-A‖≤δ/(2*d) → ‖B'-B‖≤δ/(2*d) →
        A'≠0 ∧ B'≠0 ∧
        ‖g.impedance c ζ-B'/A'‖≤2*‖B'-B‖/(δ/d)+2*‖B‖*‖A'-A‖/(δ/d)^2 ∧
        ‖g.admittance c ζ-A'/B'‖≤2*‖A'-A‖/(δ/d)+2*‖A‖*‖B'-B‖/(δ/d)^2 ∧
        ‖g.projectiveOp c R ζ-g.finitePartProjectiveOp c R e A' B'‖≤
          M*(2*‖B'-B‖/(δ/d)+2*‖B‖*‖A'-A‖/(δ/d)^2+
            (2*‖A'-A‖/(δ/d)+2*‖A‖*‖B'-B‖/(δ/d)^2)) := by
  obtain ⟨δ,hδ,hden⟩ := g.finite_moving_transfer_lower c S
  obtain ⟨M,hM,hcore⟩ := g.moving_core_operator_bound c R hR
  refine ⟨δ,M,hδ,hM,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hden,hcore,g.finite_matching_proper_upper_nonzero c S] with x hx hden hcore hf
  intro j hj
  dsimp only
  intro A' B' hA' hB'
  let d := g.generator.distance x
  let ζ := deck j (g.movingZ x)
  let e := energy ζ
  let a := g.movingSheetMomentum c j x
  let A := g.transferA c e d a
  let B := g.transferB c e d a
  have hd := g.movingD_pos (zero_lt_one.trans_le hx)
  have hδd : 0<δ/d := div_pos hδ hd
  have ha : δ/d≤‖A‖ := (hden j hj).1
  have hb : δ/d≤‖B‖ := (hden j hj).2
  have hA'' : ‖A'-A‖≤(δ/d)/2 := hA'.trans_eq (by ring)
  have hB'' : ‖B'-B‖≤(δ/d)/2 := hB'.trans_eq (by ring)
  obtain ⟨hAn,hI⟩ := quotient_perturbation_bound (a:=A') (b:=B') (A:=A) (B:=B) hδd ha hA'' le_rfl le_rfl (M:=‖B‖) le_rfl
  obtain ⟨hBn,hD⟩ := quotient_perturbation_bound (a:=B') (b:=A') (A:=B) (B:=A) hδd hb hB'' le_rfl le_rfl (M:=‖A‖) le_rfl
  have hi : g.impedance c ζ=B/A := g.impedance_log_transfer c ζ d (hf j hj).1
  have ha' : g.admittance c ζ=A/B := g.admittance_log_transfer c ζ d (hf j hj).1
  rw [norm_sub_rev,← hi] at hI
  rw [norm_sub_rev,← ha'] at hD
  refine ⟨hAn,hBn,hI,hD,?_⟩
  rw [projectiveOp,finitePartProjectiveOp]
  change ‖g.crossOp c R e+g.admittance c ζ • g.evenOp c R e+
    g.impedance c ζ • g.oddOp c R e-(g.crossOp c R e+(A'/B') • g.evenOp c R e+
      (B'/A') • g.oddOp c R e)‖≤_
  rw [show g.crossOp c R e+g.admittance c ζ • g.evenOp c R e+
    g.impedance c ζ • g.oddOp c R e-(g.crossOp c R e+(A'/B') • g.evenOp c R e+
      (B'/A') • g.oddOp c R e)=
    (g.admittance c ζ-A'/B') • g.evenOp c R e+(g.impedance c ζ-B'/A') • g.oddOp c R e by
      simp only [sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) (ContinuousLinearMap.opNorm_smul_le _ _)).trans ?_
  have hcE : ‖g.evenOp c R e‖≤M := (le_add_of_nonneg_right (norm_nonneg _)).trans (hcore j)
  have hcO : ‖g.oddOp c R e‖≤M := (le_add_of_nonneg_left (norm_nonneg _)).trans (hcore j)
  exact (add_le_add (mul_le_mul hD hcE (norm_nonneg _) ((norm_nonneg _).trans hD))
    (mul_le_mul hI hcO (norm_nonneg _) ((norm_nonneg _).trans hI))).trans_eq (by ring)

end M15.Normalized.ComplexGeometry.LogGeometry
