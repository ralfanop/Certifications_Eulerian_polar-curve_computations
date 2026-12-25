import M15_Jost540_VolterraOperator

/-! Local trace-log determinant of a rank-one perturbation of a nuclear
operator whose positive powers all have zero trace. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
open Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
variable {ι : Type*} (e : HilbertBasis ι ℂ E)
local notation "Op" => E →L[ℂ] E

def updateRank (u : E) (ell : E →L[ℂ] ℂ) : Op := ell.smulRight u

theorem updateRank_trace (u : E) (ell : E →L[ℂ] ℂ) :
    tr e (updateRank u ell) = ell u := by
  unfold tr updateRank
  simpa only [smulRight_apply,inner_smul_right] using M15.Jost522.Fredholm.rankOne_trace_sum e u ell

theorem updateRank_nuclear (u : E) (ell : E →L[ℂ] ℂ) : Nuclear (updateRank u ell) := by
  obtain ⟨P,hP⟩ := M15.Jost522.Fredholm.rankOne_nuclear u ell
  rw [updateRank,← hP]
  exact P.astra_nuclear

theorem updateRank_left (u : E) (ell : E →L[ℂ] ℂ) (P : Op) :
    P*updateRank u ell = updateRank (P u) ell := by
  ext x
  simp [updateRank,map_smul]

theorem updateRank_right (u : E) (ell : E →L[ℂ] ℂ) (P : Op) :
    updateRank u ell*P = updateRank u (ell.comp P) := by
  ext x
  rfl

theorem updateRank_square (u : E) (ell : E →L[ℂ] ℂ) (P : Op) :
    updateRank u ell * P * updateRank u ell = ell (P u) • updateRank u ell := by
  ext x
  simp [updateRank,map_smul,smul_smul,mul_comm]

def scaledResolvent (V : Op) (t : ℂ) : Op := Ring.inverse (1-t • V)

theorem scaledResolvent_unit (V : Op) (t : ℂ) (h : ‖t • V‖ < 1) :
    IsUnit (1-t • V) := ⟨Units.oneSub _ h,rfl⟩

theorem scaledResolvent_deriv (V : Op) (t : ℂ) (h : ‖t • V‖ < 1) :
    HasDerivAt (scaledResolvent V) (scaledResolvent V t*V*scaledResolvent V t) t := by
  let p := Units.oneSub (t • V) h
  have hd : HasDerivAt (fun z : ℂ => 1-z • V) (-V) t := by
    simpa only [_root_.id,one_smul,zero_sub] using (hasDerivAt_const t (1:Op)).sub ((hasDerivAt_id t).smul_const V)
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℂ) p).comp_hasDerivAt t hd
  have he : (↑p⁻¹ : Op) = scaledResolvent V t := (NormedRing.inverse_one_sub _ h).symm
  convert hi using 1
  simp only [scaledResolvent,neg_apply,mulLeftRight_apply,mul_neg,neg_mul,neg_neg,he]

def rankCorrection (V : Op) (u : E) (ell : E →L[ℂ] ℂ) (t : ℂ) : ℂ :=
  1+t*ell (scaledResolvent V t u)

theorem rankCorrection_deriv (V : Op) (u : E) (ell : E →L[ℂ] ℂ) (t : ℂ)
    (h : ‖t • V‖ < 1) :
    HasDerivAt (rankCorrection V u ell) (ell (scaledResolvent V t (scaledResolvent V t u))) t := by
  let U := scaledResolvent V t
  have hU := Ring.inverse_mul_cancel _ (scaledResolvent_unit V t h)
  have hid : U = 1+t • (U*V) := by
    change U*(1-t • V) = 1 at hU
    rw [mul_sub,mul_one,mul_smul_comm] at hU
    rw [← hU]
    abel
  have hd := (ContinuousLinearMap.apply ℂ E u).hasFDerivAt.comp_hasDerivAt t (scaledResolvent_deriv V t h)
  have he := ell.hasFDerivAt.comp_hasDerivAt t hd
  have hf := ((hasDerivAt_id t).mul he).const_add 1
  convert hf using 1
  change ell (U (U u)) = 1 * ell (U u) + t*ell (U (V (U u)))
  rw [one_mul,← smul_eq_mul t,← map_smul,← map_add]
  congr 1
  conv_lhs => rw [show U (U u) = (1+t • (U*V)) (U u) from congrArg (fun P : Op => P (U u)) hid]
  simp only [add_apply,one_apply,smul_apply,mul_apply]

theorem rankCorrection_response (V : Op) (u : E) (ell : E →L[ℂ] ℂ)
    (hV : Nuclear V) (hzero : ∀ n : ℕ, tr e (V^(n+1)) = 0)
    (t : ℂ) (h : ‖t • V‖ < 1) (hS : ‖t • (V-updateRank u ell)‖ < 1)
    (hA : rankCorrection V u ell t ≠ 0) :
    tr e (scaledResolvent (V-updateRank u ell) t*(V-updateRank u ell)) =
      -(rankCorrection V u ell t)⁻¹ * ell (scaledResolvent V t (scaledResolvent V t u)) := by
  let R := updateRank u ell
  let S := V-R
  let U := scaledResolvent V t
  let Q := scaledResolvent S t
  let A := rankCorrection V u ell t
  have hp := scaledResolvent_unit V t h
  have hq := scaledResolvent_unit S t hS
  have hpU : (1-t • V)*U = 1 := Ring.mul_inverse_cancel _ hp
  have hUp : U*(1-t • V) = 1 := Ring.inverse_mul_cancel _ hp
  have hQq : Q*(1-t • S) = 1 := Ring.inverse_mul_cancel _ hq
  have hqUR : (1-t • S)*U*R = A • R := by
    have hr : R*U*R = ell (U u) • R := updateRank_square u ell U
    calc
      _ = ((1-t • V)+t • R)*U*R := by simp only [S,smul_sub]; congr 2; abel
      _ = R+t • (R*U*R) := by rw [add_mul,smul_mul_assoc,add_mul,hpU,one_mul,smul_mul_assoc]
      _ = _ := by rw [hr,smul_smul]; unfold A rankCorrection; rw [add_smul,one_smul]
  have hA' : A ≠ 0 := hA
  have hQR : Q*R = A⁻¹ • (U*R) := by
    have he := congrArg (fun X : Op => Q*X) hqUR
    simp only [← mul_assoc,hQq,one_mul,mul_smul_comm] at he
    have hh := congrArg (fun X : Op => A⁻¹ • X) he
    simpa only [smul_smul,inv_mul_cancel₀ hA',one_smul] using hh.symm
  have hUV : U = 1+t • (U*V) := by
    rw [mul_sub,mul_one,mul_smul_comm] at hUp
    rw [← hUp]; abel
  have hdiff : Q*S = U*V-Q*R*U := by
    calc
      Q*S = Q*(V-R) := rfl
      _ = Q*V-Q*R := by rw [mul_sub]
      _ = Q*((1-t • S)*U*V) - Q*R*U := by
        have he : (1-t • S)*U = 1+t • (R*U) := by
          rw [show 1-t • S = (1-t • V)+t • R by simp only [S,smul_sub]; abel,
            add_mul,smul_mul_assoc,hpU]
        rw [he,add_mul,one_mul,smul_mul_assoc,mul_add,mul_smul_comm]
        have hu : Q*R*U = Q*R + t • (Q*(R*U*V)) := by
          conv_lhs => rw [hUV]
          rw [mul_add,mul_one,mul_smul_comm]
          congr 1
        rw [hu]
        abel
      _ = _ := by rw [← mul_assoc Q,← mul_assoc Q,hQq,one_mul]
  have htrUV : tr e (U*V) = 0 := by
    change tr e (Ring.inverse (1-t • V)*V) = 0
    rw [← absolute_neumann_trace e (t • V) V hV h]
    have hz (n : ℕ) : tr e ((t • V)^n*V) = 0 := by
      rw [smul_pow,smul_mul_assoc,← pow_succ,trace_smul,hzero,mul_zero]
    simp_rw [hz]
    simp
  have hnR : Nuclear R := updateRank_nuclear u ell
  have hn : Nuclear (Q*R*U) := (hnR.left _).right _
  have hnneg : Nuclear (-(Q*R*U)) := by
    rw [← neg_one_mul]
    exact hn.left _
  change tr e (Q*S) = -A⁻¹*ell (U (U u))
  rw [hdiff,sub_eq_add_neg,trace_add e (hV.left _) hnneg,htrUV,zero_add,
    show -(Q*R*U) = (-1:ℂ) • (Q*R*U) by simp,trace_smul,hQR,smul_mul_assoc,trace_smul,
    updateRank_left,updateRank_right,updateRank_trace]
  change -1*(A⁻¹*ell (U (U u))) = _
  ring

theorem scaled_rank_det_germ (V : Op) (u : E) (ell : E →L[ℂ] ℂ)
    (hV : Nuclear V) (hzero : ∀ n : ℕ, tr e (V^(n+1)) = 0) :
    (fun t : ℂ => absoluteDet e (t • (V-updateRank u ell))) =ᶠ[𝓝 0] rankCorrection V u ell := by
  let R := updateRank u ell
  let S := V-R
  have hnR : Nuclear R := updateRank_nuclear u ell
  have hnS : Nuclear S := by
    rw [show S = V+(-(1:Op))*R by simp [S,sub_eq_add_neg]]
    exact hV.add' (hnR.left _)
  have hs0 : ‖S*(0:Op)‖ < 1 := by simp
  obtain ⟨_,hd⟩ := absoluteDet_jacobi e S 0 1 hnS hs0
  have hs : ∀ᶠ t : ℂ in 𝓝 0, ‖t • S‖ < 1 := by
    have hc : Continuous (fun t : ℂ => ‖t • S‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  have hv : ∀ᶠ t : ℂ in 𝓝 0, ‖t • V‖ < 1 := by
    have hc : Continuous (fun t : ℂ => ‖t • V‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  have hfun : affineA S 0 1 = fun t : ℂ => t • S := by
    funext t
    simp [affineA,affineM,mul_smul_comm]
  simp only [hfun,mul_one] at hd
  have ha0 : rankCorrection V u ell 0 = 1 := by simp [rankCorrection]
  have hc := (rankCorrection_deriv V u ell 0 (by simp)).continuousAt
  have ha : ∀ᶠ t in 𝓝 0, rankCorrection V u ell t ≠ 0 :=
    hc.eventually (isOpen_ne.mem_nhds (show rankCorrection V u ell 0 ≠ 0 by rw [ha0]; norm_num))
  let F := fun t : ℂ => absoluteDet e (t • S) / rankCorrection V u ell t
  have hf : ∀ᶠ t in 𝓝 0, HasDerivAt F 0 t := by
    filter_upwards [hd,hs,hv,ha] with t ht hst hvt hat
    have hresp := rankCorrection_response e V u ell hV hzero t hvt hst hat
    change tr e (Ring.inverse (1-t • S)*S) = _ at hresp
    rw [hresp] at ht
    have hA := rankCorrection_deriv V u ell t hvt
    convert ht.div hA hat using 1
    field_simp [hat]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hf.and ha)
  have hF0 : F 0 = 1 := by
    simp [F,ha0,absoluteDet,absoluteLog,absoluteLogTerm,tr]
  have heq : Set.EqOn F (fun _ => (1:ℂ)) (Metric.ball 0 r) := by
    refine Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball (0:ℂ) r).isPreconnected
      (fun x hx => (hb hx).1.differentiableAt.differentiableWithinAt)
      (differentiable_const _).differentiableOn ?_ (Metric.mem_ball_self hr) hF0
    intro x hx
    rw [(hb hx).1.hasFDerivAt.fderiv,fderiv_const]
    ext
    simp
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with t ht
  have hF := heq ht
  change absoluteDet e (t • S) / rankCorrection V u ell t = 1 at hF
  exact (div_eq_iff (hb ht).2).mp hF |>.trans (one_mul _)

end M15.Fredholm
