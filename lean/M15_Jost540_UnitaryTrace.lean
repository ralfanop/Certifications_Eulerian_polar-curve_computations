import M15_Jost522_AbsoluteJacobi

/-! Transport of nuclear presentations and trace-log determinants through a
complex unitary between two Hilbert spaces. No finite-dimensional hypothesis. -/
noncomputable section
set_option maxHeartbeats 800000
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Fredholm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem nuclear_unitary_pullback (I : E ≃ₗᵢ[ℂ] F)
    (B : F →L[ℂ] F) (A : E →L[ℂ] E) (hB : Nuclear B)
    (h : ∀ x, B (I x) = I (A x)) : Nuclear A := by
  obtain ⟨u,v,hu,hv,hs⟩ := hB
  refine ⟨fun j => I.symm (u j),fun j => I.symm (v j),?_,?_,fun f => ?_⟩
  · simpa only [LinearIsometryEquiv.norm_map] using hu
  · simpa only [LinearIsometryEquiv.norm_map] using hv
  let L := I.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hh := (hs (I f)).mapL L
  change HasSum (fun j => L (⟪v j,I f⟫_ℂ • u j)) (I.symm (B (I f))) at hh
  rw [h,I.symm_apply_apply] at hh
  simp_rw [map_smul] at hh
  have he (j : ℕ) : ⟪I.symm (v j),f⟫_ℂ = ⟪v j,I f⟫_ℂ := by
    rw [← I.inner_map_map (I.symm (v j)) f,I.apply_symm_apply]
  simpa only [he] using hh

theorem unitary_power_intertwines (I : E ≃ₗᵢ[ℂ] F)
    (B : F →L[ℂ] F) (A : E →L[ℂ] E)
    (h : ∀ x, B (I x) = I (A x)) (n : ℕ) (f : E) :
    (B^n) (I f) = I ((A^n) f) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,ih,h]

def unitaryBasis [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (I : E ≃ₗᵢ[ℂ] F) (e : HilbertBasis ι ℂ E) : HilbertBasis ι ℂ F :=
  HilbertBasis.ofRepr (I.symm.trans e.repr)

theorem unitaryBasis_apply [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (I : E ≃ₗᵢ[ℂ] F) (e : HilbertBasis ι ℂ E) (i : ι) :
    unitaryBasis I e i = I (e i) := by
  classical
  rw [← HilbertBasis.repr_symm_single,← e.repr_symm_single]
  rfl

theorem unitary_trace_power [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (I : E ≃ₗᵢ[ℂ] F) (e : HilbertBasis ι ℂ E)
    (B : F →L[ℂ] F) (A : E →L[ℂ] E)
    (h : ∀ x, B (I x) = I (A x)) (n : ℕ) :
    tr (unitaryBasis I e) (B^n) = tr e (A^n) := by
  unfold tr
  apply tsum_congr
  intro i
  rw [unitaryBasis_apply,unitary_power_intertwines I B A h]
  exact I.inner_map_map _ _

theorem unitary_trace_log [CompleteSpace E] [CompleteSpace F] [Nontrivial E] [Nontrivial F]
    {ι : Type*} (I : E ≃ₗᵢ[ℂ] F) (e : HilbertBasis ι ℂ E)
    (B : F →L[ℂ] F) (A : E →L[ℂ] E)
    (h : ∀ x, B (I x) = I (A x)) :
    absoluteDet (unitaryBasis I e) B = absoluteDet e A := by
  unfold absoluteDet absoluteLog
  congr 1
  apply tsum_congr
  intro n
  unfold absoluteLogTerm
  rw [unitary_trace_power I e B A h]

end M15.Fredholm
