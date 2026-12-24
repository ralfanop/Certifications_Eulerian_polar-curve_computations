import M15_Jost522_ExplicitPotential

/-! Cyclicity of the basis trace for a genuine nuclear factor, proved
directly from the nuclear presentation; no finite-dimensional assumption. -/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology
open scoped InnerProductSpace
namespace M15.Fredholm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} (e : HilbertBasis ι ℂ E)
local notation "Op" => E →L[ℂ] E

theorem trace_summable {B : Op} (hB : Nuclear B) :
    Summable (fun i => ⟪e i,B (e i)⟫_ℂ) := by
  obtain ⟨u,v,hu,hv,hs⟩ := hB
  exact (trace_formula e hu hv hs).summable

theorem trace_cycle {B : Op} (hB : Nuclear B) (C : Op) :
    tr e (B*C) = tr e (C*B) := by
  obtain ⟨u,v,hu,hv,hs⟩ := hB
  have hl (x : E) : HasSum (fun j => ⟪v j,x⟫_ℂ • C (u j)) ((C*B) x) := by
    simpa only [map_smul,ContinuousLinearMap.mul_apply] using (hs x).mapL C
  have hr (x : E) : HasSum (fun j => ⟪C.adjoint (v j),x⟫_ℂ • u j) ((B*C) x) := by
    simpa only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.mul_apply] using hs (C x)
  unfold tr
  rw [(trace_formula e hu (sq_left C.adjoint v hv) hr).tsum_eq,
    (trace_formula e (sq_left C u hu) hv hl).tsum_eq]
  simp only [ContinuousLinearMap.adjoint_inner_left]

theorem trace_add {B C : Op} (hb : Nuclear B) (hc : Nuclear C) :
    tr e (B+C) = tr e B+tr e C := by
  unfold tr
  simp only [ContinuousLinearMap.add_apply,inner_add_right]
  exact (trace_summable e hb).tsum_add (trace_summable e hc)

-- Nuclear addition follows by combining the actual summable presentations.
theorem Nuclear.add' {B C : Op} (hb : Nuclear B) (hc : Nuclear C) :
    Nuclear (B+C) := by
  obtain ⟨u,v,hu,hv,hs⟩ := hb
  obtain ⟨a,b,ha,hb,ht⟩ := hc
  let eq : ℕ ≃ ℕ ⊕ ℕ := Equiv.natSumNatEquivNat.symm
  refine ⟨Sum.elim u a ∘ eq, Sum.elim v b ∘ eq, ?_, ?_, ?_⟩
  · change Summable ((fun i : ℕ ⊕ ℕ => ‖Sum.elim u a i‖^2) ∘ eq)
    exact eq.summable_iff.mpr (Summable.sum _ hu ha)
  · change Summable ((fun i : ℕ ⊕ ℕ => ‖Sum.elim v b i‖^2) ∘ eq)
    exact eq.summable_iff.mpr (Summable.sum _ hv hb)
  · intro x
    change HasSum ((fun i : ℕ ⊕ ℕ => ⟪Sum.elim v b i,x⟫_ℂ • Sum.elim u a i) ∘ eq) (B x+C x)
    apply eq.hasSum_iff.mpr
    exact HasSum.sum (f := fun i : ℕ ⊕ ℕ => ⟪Sum.elim v b i,x⟫_ℂ • Sum.elim u a i) (hs x) (ht x)

theorem Nuclear.zero' : Nuclear (0 : Op) := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_⟩
  · simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  · simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  · intro x
    simpa only [inner_zero_left,zero_smul,ContinuousLinearMap.zero_apply] using (hasSum_zero : HasSum (fun _ : ℕ => (0:E)) 0)

theorem trace_smul (B : Op) (z : ℂ) : tr e (z • B) = z*tr e B := by
  unfold tr
  simp only [ContinuousLinearMap.smul_apply,inner_smul_right,tsum_mul_left]

theorem trace_similarity {A : Op} (hA : Nuclear A) (S R : Op) (h : R*S=1) :
    tr e (S*A*R) = tr e A := by
  rw [trace_cycle e (hA.left S) R,← mul_assoc,h,one_mul]

theorem similarity_pow (A S R : Op) (h : R*S=1) (h' : S*R=1) (n : ℕ) :
    (S*A*R)^n = S*A^n*R := by
  induction n with
  | zero => simp [h']
  | succ n ih =>
    rw [pow_succ,pow_succ,ih]
    calc
      S*A^n*R*(S*A*R) = S*A^n*(R*S)*A*R := by noncomm_ring
      _ = _ := by rw [h,mul_one,mul_assoc (S) (A^n) A]

theorem trace_similarity_pow {A : Op} (hA : Nuclear A) (S R : Op)
    (h : R*S=1) (h' : S*R=1) (n : ℕ) :
    tr e ((S*A*R)^(n+1)) = tr e (A^(n+1)) := by
  rw [similarity_pow A S R h h']
  exact trace_similarity e (hA.power n) S R h

end M15.Fredholm
