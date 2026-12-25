import M15_Jost540_AffineVolterra

/-! Exact rank-one inverse and Jacobi trace response.  This proof works
beyond the radius of convergence of the unshifted trace log. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
variable {ι : Type*} (e : HilbertBasis ι ℂ E)
local notation "Op" => E →L[ℂ] E

theorem nuc_smul (A : Op) (h : Nuclear A) (z : ℂ) : Nuclear (z • A) := by
  rw [show z • A = (z • (1:Op))*A by simp [smul_mul_assoc]]
  exact h.left _

theorem nuc_sub (A B : Op) (ha : Nuclear A) (hb : Nuclear B) : Nuclear (A-B) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ B]
  exact ha.add' (nuc_smul B hb (-1))

theorem trace_sub_eq (A B : Op) (ha : Nuclear A) (hb : Nuclear B) :
    tr e (A-B) = tr e A-tr e B := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ B,trace_add e ha (nuc_smul B hb (-1)),trace_smul]
  ring

theorem rank_one_inverse_formula (u : E) (ell : E →L[ℂ] ℂ) (h : 1+ell u ≠ 0) :
    Ring.inverse (1+updateRank u ell) = 1-(1+ell u)⁻¹ • updateRank u ell := by
  let R := updateRank u ell
  let a := (1+ell u)⁻¹
  have hR : R*R = ell u • R := by
    simpa only [mul_one,one_apply] using updateRank_square u ell (1:Op)
  have ha : a+a*ell u = 1 := by
    calc
      a+a*ell u = a*(1+ell u) := by ring
      _ = 1 := inv_mul_cancel₀ h
  have hU := rank_one_unit u ell h
  rw [← mul_one (Ring.inverse (1+updateRank u ell))]
  apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hU).mpr
  change 1 = (1+R)*(1-a • R)
  simp only [add_mul,mul_sub,mul_one,one_mul,mul_smul_comm,hR,smul_smul]
  rw [smul_add,smul_smul,← add_smul,ha,one_smul,add_sub_cancel_right]

theorem rank_pencil_factor (N : Op) (u : E) (ell : E →L[ℂ] ℂ) (hn : IsUnit N) :
    N+updateRank u ell = N*(1+updateRank (Ring.inverse N u) ell) := by
  rw [mul_add,mul_one,← updateRank_left,← mul_assoc,Ring.mul_inverse_cancel _ hn,one_mul]

theorem rank_pencil_unit (N : Op) (u : E) (ell : E →L[ℂ] ℂ) (hn : IsUnit N)
    (hd : 1+ell (Ring.inverse N u) ≠ 0) :
    IsUnit (N+updateRank u ell) := by
  rw [rank_pencil_factor N u ell hn]
  exact hn.mul (rank_one_unit _ _ hd)

theorem rank_pencil_inverse_formula (N : Op) (u : E) (ell : E →L[ℂ] ℂ) (hn : IsUnit N)
    (hd : 1+ell (Ring.inverse N u) ≠ 0) :
    Ring.inverse (N+updateRank u ell) =
      (1-(1+ell (Ring.inverse N u))⁻¹ • updateRank (Ring.inverse N u) ell)*Ring.inverse N := by
  let J := 1+updateRank (Ring.inverse N u) ell
  have hj : IsUnit J := rank_one_unit _ _ hd
  rw [rank_pencil_factor N u ell hn,← rank_one_inverse_formula _ _ hd]
  change Ring.inverse (N*J) = Ring.inverse J*Ring.inverse N
  rw [← mul_one (Ring.inverse (N*J))]
  apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ (hn.mul hj)).mpr
  calc
    1 = N*(J*Ring.inverse J)*Ring.inverse N := by
      rw [Ring.mul_inverse_cancel _ hj,mul_one,Ring.mul_inverse_cancel _ hn]
    _ = (N*J)*(Ring.inverse J*Ring.inverse N) := by noncomm_ring

theorem rank_pencil_trace_response (N V' : Op) (u : E)
    (ell ell' : E →L[ℂ] ℂ) (hn : IsUnit N) (hV : Nuclear V')
    (hz : tr e (Ring.inverse N*V') = 0)
    (hd : 1+ell (Ring.inverse N u) ≠ 0) :
    tr e (Ring.inverse (N+updateRank u ell)*(-V'+updateRank u ell')) =
      (1+ell (Ring.inverse N u))⁻¹ *
        (ell' (Ring.inverse N u)+ell ((Ring.inverse N*V'*Ring.inverse N) u)) := by
  let Q := Ring.inverse N
  let a := (1+ell (Q u))⁻¹
  let R := updateRank (Q u) ell
  let S := updateRank (Q u) ell'
  have hQ : Q*updateRank u ell' = S := updateRank_left _ _ _
  have hRQ : R*(Q*V') = updateRank (Q u) (ell.comp (Q*V')) :=
    updateRank_right _ _ _
  have hRS : R*S = ell (Q u) • S := by
    ext x
    simp [R,S,updateRank, map_smul,smul_smul,mul_comm]
  rw [rank_pencil_inverse_formula _ _ _ hn hd]
  change tr e ((1-a • R)*Q*(-V'+updateRank u ell')) = _
  have he : (1-a • R)*Q*(-V'+updateRank u ell') =
      (S-Q*V') + a • (R*(Q*V')) - a • (R*S) := by
    rw [mul_assoc,mul_add,mul_neg,hQ,sub_mul,one_mul,mul_add,mul_neg,smul_mul_assoc,smul_mul_assoc]
    abel
  rw [he,hRS,smul_smul]
  have hS : Nuclear S := updateRank_nuclear _ _
  have hQV : Nuclear (Q*V') := hV.left _
  have hRQV : Nuclear (R*(Q*V')) := hQV.left _
  have h1 := nuc_sub S (Q*V') hS hQV
  have h2 := nuc_smul (R*(Q*V')) hRQV a
  have h3 := nuc_smul S hS (a*ell (Q u))
  rw [trace_sub_eq e _ _ (h1.add' h2) h3,trace_add e h1 h2,
    trace_sub_eq e S (Q*V') hS hQV,hz,sub_zero,
    trace_smul,trace_smul,hRQ]
  unfold S
  rw [updateRank_trace,updateRank_trace]
  -- The remaining scalar identity follows from a*(1+ell(Q u))=1.
  have ha : a*(1+ell (Q u)) = 1 := inv_mul_cancel₀ hd
  change ell' (Q u)+a*ell ((Q*V') (Q u)) - (a*ell (Q u))*ell' (Q u) =
    a*(ell' (Q u)+ell ((Q*V'*Q) u))
  simp only [mul_apply]
  calc
    _ = (1-a*ell (Q u))*ell' (Q u)+a*ell ((Q*V') (Q u)) := by simp only [mul_apply]; ring
    _ = _ := by
      have hh : 1-a*ell (Q u) = a := by
        rw [mul_add,mul_one] at ha
        linear_combination -ha
      rw [hh]
      simp only [mul_apply]
      ring

end M15.Fredholm
