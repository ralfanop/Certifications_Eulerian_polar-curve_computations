import M15_V607T_MovingTransfer

/-! Uniform propagation of the resummed positive-energy central Taylor
error through both actual scalar Jost ratios and the projective operator.
The outgoing momentum is exact in this theorem; independent perturbation
bounds for approximating it are provided by MovingTransfer. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem finite_movingTaylor_global (S : Finset ℤ) (R : ℝ) (hR : 0<R) :
    ∃ C δ K : ℝ, 0≤C ∧ 0<δ ∧ 0≤K ∧
      ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let ζ := deck j (g.movingZ x)
      let e := energy ζ
      let a := g.movingSheetMomentum c j x
      ∀ N : ℕ, 0<N → C*(1/2:ℝ)^N≤δ/2 →
        let A := g.movingTaylorTransferA c d N a
        let B := g.movingTaylorTransferB c d N a
        A≠0 ∧ B≠0 ∧
        ‖g.impedance c ζ-B/A‖≤K*d*(1/2:ℝ)^N ∧
        ‖g.admittance c ζ-A/B‖≤K*d*(1/2:ℝ)^N ∧
        ‖g.projectiveOp c R ζ-g.finitePartProjectiveOp c R e A B‖≤K*d*(1/2:ℝ)^N := by
  obtain ⟨C,hC,h⟩ := g.finite_movingTaylor_transfer c S
  obtain ⟨δ,M,hδ,hM,hstab⟩ := g.finitePart_global_stability c S R hR
  obtain ⟨U,hU,hu⟩ := g.finite_sheet_transfer_upper c S
  let L := 2*C/δ+2*U*C/δ^2
  let K := (1+2*M)*L
  have hL : 0≤L := by dsimp [L]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨C,δ,K,hC,hδ,hK,?_⟩
  filter_upwards [h,hstab,hu,(real_distance_atTop g.hk n).eventually (eventually_ge_atTop (1:ℝ))] with x hx hs hux hd
  intro j hj
  dsimp only
  intro N hN hsmall
  let d := g.generator.distance x
  let ζ := deck j (g.movingZ x)
  let e := energy ζ
  let a := g.movingSheetMomentum c j x
  let A := g.movingTaylorTransferA c d N a
  let B := g.movingTaylorTransferB c d N a
  let AA := g.transferA c e d a
  let BB := g.transferB c e d a
  let u := (1/2:ℝ)^N
  have hd0 : 0<d := zero_lt_one.trans_le hd
  have hu0 : 0≤u := by dsimp [u]; positivity
  obtain ⟨ha,hb⟩ := hx j hj N hN
  have hA : ‖A-AA‖≤C/d*u := by rw [norm_sub_rev]; exact ha
  have hB : ‖B-BB‖≤C/d*u := by rw [norm_sub_rev]; exact hb
  have hE : C/d*u≤δ/(2*d) := by
    have H := (div_le_div_of_nonneg_right hsmall hd0.le)
    convert H using 1 <;> ring
  obtain ⟨an,bn,hi,hj',hop⟩ := hs j hj A B (hA.trans hE) (hB.trans hE)
  obtain ⟨haU,hbU⟩ := hux j hj
  have he : 2*(C/d*u)/(δ/d)+2*U*(C/d*u)/(δ/d)^2≤L*d*u := by
    have heq : 2*(C/d*u)/(δ/d)+2*U*(C/d*u)/(δ/d)^2=
        2*C/δ*u+(2*U*C/δ^2)*d*u := by field_simp [hd0.ne',hδ.ne'] <;> ring
    rw [heq]
    have hl : 2*C/δ*u≤(2*C/δ)*d*u := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hd) hu0
    exact (add_le_add_right hl _).trans_eq (by unfold L; ring)
  have hQ (X Y : ℝ) (hX : 0≤X) (hY : 0≤Y) (hx' : X≤C/d*u) (hy' : Y≤C/d*u)
      (Z : ℝ) (hz0 : 0≤Z) (hz : Z≤U) :
      2*X/(δ/d)+2*Z*Y/(δ/d)^2≤L*d*u := by
    refine (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num)) (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) hy' hY (by positivity)) (by positivity))).trans he
  have hi' := hQ ‖B-BB‖ ‖A-AA‖ (norm_nonneg _) (norm_nonneg _) hB hA ‖BB‖ (norm_nonneg _) hbU
  have hj'' := hQ ‖A-AA‖ ‖B-BB‖ (norm_nonneg _) (norm_nonneg _) hA hB ‖AA‖ (norm_nonneg _) haU
  have hLK : L≤K := by dsimp [K]; exact le_mul_of_one_le_left hL (by linarith)
  have hLK' : L*d*u≤K*d*u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLK hd0.le) hu0
  refine ⟨an,bn,hi.trans (hi'.trans hLK'),hj'.trans (hj''.trans hLK'),hop.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add hi' hj'') hM.le).trans ?_
  have heq : M*(L*d*u+L*d*u)=(2*M*L)*d*u := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith) hd0.le) hu0

end M15.Normalized.ComplexGeometry.LogGeometry
