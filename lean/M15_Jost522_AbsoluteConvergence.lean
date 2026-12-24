import M15_Jost522_ConcreteJacobi

/-! Absolute convergence of the trace-log in the original, unsymmetrised
operator variables; independence of the choice of Hilbert basis. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace M15.Fredholm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
variable {ι κ : Type*} (e : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ E)
local notation "Op" => E →L[ℂ] E

theorem absoluteLogTerm_basis {A : Op} (hA : Nuclear A) (n : ℕ) :
    absoluteLogTerm e A n = absoluteLogTerm d A n := by
  unfold absoluteLogTerm
  rw [(hA.power n).basis_independent e d]

theorem absoluteLog_basis {A : Op} (hA : Nuclear A) :
    absoluteLog e A = absoluteLog d A := by
  unfold absoluteLog
  exact tsum_congr (absoluteLogTerm_basis e d hA)

theorem absoluteDet_basis {A : Op} (hA : Nuclear A) :
    absoluteDet e A = absoluteDet d A := by
  unfold absoluteDet
  rw [absoluteLog_basis e d hA]

theorem absoluteLog_summable_conjugate {A : Op} (hA : Nuclear A) (S R : Op)
    (h : R*S=1) (h' : S*R=1) (hn : ‖S*A*R‖ < 1) :
    Summable (fun n => ‖absoluteLogTerm e A n‖) := by
  have hs := absoluteLog_summable e ((hA.left S).right R) hn
  have he (n : ℕ) : absoluteLogTerm e (S*A*R) n = absoluteLogTerm e A n := by
    unfold absoluteLogTerm
    rw [trace_similarity_pow e hA S R h h']
  simpa only [he] using hs

theorem absolutePencil_log_summable (G V W S R : Op) (hG : Nuclear G)
    (h : R*S=1) (h' : S*R=1) (hsmall : ‖S*G*V*R‖ < 1) (σ : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0,
      Summable (fun n => ‖absoluteLogTerm e (1-line G V W σ z) n‖) := by
  have hs : ‖(S*G)*(-(V*R))‖ < 1 := by simpa only [mul_neg,norm_neg,mul_assoc] using hsmall
  obtain ⟨r,ρ,hr,_,hρ,hb⟩ := affine_small_ball (S*G) (-(V*R)) ((σ:ℂ) • (W*R)) hs
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  apply absoluteLog_summable_conjugate e (line_nuclear G V W hG σ z) S R h h'
  rw [← affine_conjugate G V W S R σ z]
  exact (hb z hz).trans_lt hρ

end M15.Fredholm

namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm
variable {ι κ : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure))
  (c : HilbertBasis κ ℂ (Ltwo potential.measure))

theorem concreteDet_basis (σ : ℝ) (z : ℂ) : concreteDet b σ z = concreteDet c σ z := by
  unfold concreteDet absolutePencilDet
  exact absoluteDet_basis b c (line_nuclear _ _ _ potential.G_astra_nuclear σ z)

theorem concreteDet_same_zero (σ τ : ℝ) : concreteDet b σ 0 = concreteDet b τ 0 := by
  simp only [concreteDet,line_zero]

theorem concreteDet_converges (σ : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, Summable (fun n =>
      ‖absoluteLogTerm b (1-line potential.G potential.V potential.Wop σ z) n‖) :=
  absolutePencil_log_summable b potential.G potential.V potential.Wop rootOp inverseRootOp
    potential.G_astra_nuclear root_inverse_right root_inverse_left concrete_conjugate_small σ

theorem concreteDet_zero_converges (σ : ℝ) :
    Summable (fun n => ‖absoluteLogTerm b (1-line potential.G potential.V potential.Wop σ 0) n‖) :=
  (concreteDet_converges b σ).self_of_nhds

end M15.Jost522.Fredholm.Eulerian
