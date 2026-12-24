import M15_Jost522_AbsoluteJacobi

/-! Absolute trace-log determinant on an affine pencil conjugate to a
norm-small pencil. The Jacobi hypotheses in the earlier bridge are discharged. -/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology
open scoped InnerProductSpace
namespace M15.Fredholm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
variable {ι : Type*} (e : HilbertBasis ι ℂ E)
local notation "Op" => E →L[ℂ] E

def absolutePencilDet (P : Op) : ℂ := absoluteDet e (1-P)

theorem absoluteDet_similarity {A : Op} (hA : Nuclear A) (S R : Op)
    (h : R*S=1) (h' : S*R=1) :
    absoluteDet e (S*A*R) = absoluteDet e A := by
  unfold absoluteDet absoluteLog
  congr 1
  apply tsum_congr
  intro n
  unfold absoluteLogTerm
  rw [trace_similarity_pow e hA S R h h']

theorem similarity_inverse (P S R : Op) (hP : IsUnit P) (h : R*S=1) (h' : S*R=1) :
    Ring.inverse (S*P*R) = S*Ring.inverse P*R := by
  have hS : IsUnit S := ⟨⟨S,R,h',h⟩,rfl⟩
  have hR : IsUnit R := ⟨⟨R,S,h,h'⟩,rfl⟩
  have hu : IsUnit (S*P*R) := (hS.mul hP).mul hR
  have he : Ring.inverse (S*P*R)*1 = S*Ring.inverse P*R := by
    apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hu).mpr
    calc
      1 = S*(P*Ring.inverse P)*R := by rw [Ring.mul_inverse_cancel _ hP,mul_one,h']
      _ = (S*P*R)*(S*Ring.inverse P*R) := by
        symm
        calc
          (S*P*R)*(S*Ring.inverse P*R) = S*P*(R*S)*Ring.inverse P*R := by noncomm_ring
          _ = _ := by rw [h,mul_one]; noncomm_ring
  simpa only [mul_one] using he

theorem affine_conjugate (G V W S R : Op) (σ : ℝ) (z : ℂ) :
    affineA (S*G) (-(V*R)) ((σ:ℂ) • (W*R)) z =
      S*(1-line G V W σ z)*R := by
  unfold affineA affineM line
  simp only [sub_add_cancel_left,sub_self,zero_sub,mul_add,mul_neg,mul_sub,neg_mul,sub_mul,neg_sub,
    smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,add_mul]
  abel

theorem affine_conjugate_derivative (G W S R : Op) (σ : ℝ) :
    (S*G)*((σ:ℂ) • (W*R)) = S*((σ:ℂ) • (G*W))*R := by
  simp only [mul_smul_comm,smul_mul_assoc,mul_assoc]

theorem similarity_one_sub (A S R : Op) (h : S*R=1) :
    1-S*A*R = S*(1-A)*R := by rw [mul_sub,sub_mul,mul_one,h]

theorem line_nuclear (G V W : Op) (hG : Nuclear G) (σ : ℝ) (z : ℂ) :
    Nuclear (1-line G V W σ z) := by
  unfold line
  rw [sub_add_cancel_left]
  have he : -(G*(V-(z*(σ:ℂ)) • W)) = G*(-(V-(z*(σ:ℂ)) • W)) := by rw [mul_neg]
  rw [he]
  exact hG.right _

theorem absolutePencil_jacobi (G V W S R : Op) (hG : Nuclear G)
    (h : R*S=1) (h' : S*R=1) (hU : IsUnit (1+G*V))
    (hsmall : ‖S*G*V*R‖ < 1) (σ : ℝ) :
    Jacobi e G V W σ (absolutePencilDet e ∘ line G V W σ) := by
  let G' := S*G
  let M0 := -(V*R)
  let M1 := (σ:ℂ) • (W*R)
  let f := fun z => absoluteDet e (affineA G' M0 M1 z)
  have hG' : Nuclear G' := hG.left S
  have hs : ‖G'*M0‖ < 1 := by
    simpa only [G',M0,mul_neg,norm_neg,mul_assoc] using hsmall
  obtain ⟨ha,hd⟩ := absoluteDet_jacobi e G' M0 M1 hG' hs
  have hf (z : ℂ) : f z = (absolutePencilDet e ∘ line G V W σ) z := by
    change absoluteDet e (affineA G' M0 M1 z) = absoluteDet e (1-line G V W σ z)
    rw [affine_conjugate G V W S R σ z]
    exact absoluteDet_similarity e (line_nuclear G V W hG σ z) S R h h'
  have heq : f = absolutePencilDet e ∘ line G V W σ := funext hf
  refine ⟨heq ▸ ha,absoluteDet_ne_zero e _,?_⟩
  filter_upwards [hd,transport G V W hU σ] with z hz hreg
  change HasDerivAt f _ z at hz
  rw [heq] at hz
  convert hz using 1
  have hp : IsUnit (line G V W σ z) := hreg.1
  have hinv : Ring.inverse (1-affineA G' M0 M1 z) = S*Ring.inverse (line G V W σ z)*R := by
    rw [show affineA G' M0 M1 z = S*(1-line G V W σ z)*R from affine_conjugate G V W S R σ z,
      similarity_one_sub _ S R h',sub_sub_cancel]
    exact similarity_inverse _ S R hp h h'
  have hH : G'*M1 = S*((σ:ℂ) • (G*W))*R := affine_conjugate_derivative G W S R σ
  have hn : Nuclear (Ring.inverse (line G V W σ z)*((σ:ℂ) • (G*W))) := by
    have hh : Nuclear (G*W) := hG.right W
    have hm : (σ:ℂ) • (G*W) = ((σ:ℂ) • (1:Op))*(G*W) := by simp [smul_mul_assoc]
    rw [hm]
    exact (hh.left _).left _
  have ht : tr e (Ring.inverse (1-affineA G' M0 M1 z)*(G'*M1)) =
      (σ:ℂ)*tr e (Ring.inverse (line G V W σ z)*(G*W)) := by
    rw [hinv,hH]
    have he : (S*Ring.inverse (line G V W σ z)*R)*(S*((σ:ℂ) • (G*W))*R) =
      S*(Ring.inverse (line G V W σ z)*((σ:ℂ) • (G*W)))*R := by
        calc
          _ = S*Ring.inverse (line G V W σ z)*(R*S)*((σ:ℂ) • (G*W))*R := by noncomm_ring
          _ = _ := by rw [h,mul_one,mul_assoc S]
    rw [he,trace_similarity e hn S R h,mul_smul_comm,trace_smul]
  rw [← hf z,ht]
  simp only [f]
  ring

end M15.Fredholm
