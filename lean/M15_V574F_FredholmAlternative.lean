import M15_Jost540_GlobalVolterra
import Mathlib.Analysis.Normed.Operator.Banach

/-! Fredholm alternative for the balanced nuclear presentation used in M15.
No spectral or determinant identification is taken as an assumption. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Fredholm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
local notation "Op" => E →L[ℂ] E

theorem rank_sum_nuclear_approx (A : Op) (hA : Nuclear A) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (u : ℕ → E) (ell : ℕ → E →L[ℂ] ℂ),
      ‖A-∑ j ∈ Finset.range n, updateRank (u j) (ell j)‖ < ε := by
  obtain ⟨u,v,hu,hv,hs⟩ := hA
  let T := fun j => updateRank (u j) (innerSL ℂ (v j))
  have hsum : Summable (fun j => ‖T j‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((hu.add hv).mul_left (1/2:ℝ))
    intro j
    have h : ‖T j‖ ≤ ‖u j‖*‖v j‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      change ‖⟪v j,x⟫_ℂ • u j‖ ≤ _
      rw [norm_smul]
      calc
        _ ≤ (‖v j‖*‖x‖)*‖u j‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = _ := by ring
    exact h.trans (by nlinarith [sq_nonneg (‖u j‖-‖v j‖)])
  have he : (∑' j, T j) = A := by
    ext x
    have hh := hsum.of_norm.hasSum.mapL (ContinuousLinearMap.apply ℂ E x)
    change HasSum (fun j => T j x) ((∑' j, T j) x) at hh
    exact hh.unique (hs x)
  have ht : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T j) atTop (𝓝 A) := by
    rw [← he]
    exact hsum.of_norm.hasSum.tendsto_sum_nat
  have hnear : ∀ᶠ n : ℕ in atTop, ‖A-∑ j ∈ Finset.range n,T j‖ < ε := by
    have hh := ht (Metric.ball_mem_nhds A hε)
    filter_upwards [hh] with n hn
    change dist (∑ j ∈ Finset.range n,T j) A < ε at hn
    simpa only [dist_eq_norm,norm_sub_rev] using hn
  obtain ⟨n,hn⟩ := hnear.exists
  exact ⟨n,u,fun j => innerSL ℂ (v j),hn⟩

theorem finite_range_unit_of_injective (C : Op) (S : Submodule ℂ E)
    [FiniteDimensional ℂ S] (hS : ∀ x, C x ∈ S)
    (hinj : Function.Injective (1+C : Op)) : IsUnit (1+C : Op) := by
  let L : S →ₗ[ℂ] S := (1+C : Op).toLinearMap.restrict (p := S) (fun x hx => by
    change x+C x ∈ S
    exact S.add_mem hx (hS x))
  have hLinj : Function.Injective L := by
    intro a b hab
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val hab
  have hsurj := LinearMap.surjective_of_injective hLinj
  have hfull : Function.Surjective (1+C : Op) := by
    intro y
    obtain ⟨w,hw⟩ := hsurj ⟨C y,hS y⟩
    refine ⟨y-(w:E),?_⟩
    have he : (1+C : Op) (w:E) = C y := congrArg Subtype.val hw
    rw [map_sub,he,add_apply,one_apply,add_sub_cancel_right]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj,hfull⟩

theorem nuclear_unit_of_injective (A : Op) (hA : Nuclear A) (hinj : Function.Injective (1+A : Op)) :
    IsUnit (1+A : Op) := by
  obtain ⟨n,u,ell,hsmall⟩ := rank_sum_nuclear_approx A hA 1 zero_lt_one
  let F : Op := ∑ j ∈ Finset.range n, updateRank (u j) (ell j)
  let R := A-F
  have hR : ‖R‖ < 1 := hsmall
  have hunit : IsUnit (1+R : Op) := by
    rw [show 1+R = 1-(-R) by abel]
    exact ⟨Units.oneSub _ (by simpa only [norm_neg] using hR),rfl⟩
  let B := Ring.inverse (1+R)
  have hB : (1+R)*B = 1 := Ring.mul_inverse_cancel _ hunit
  have hf : (1+R)*(1+B*F) = 1+A := by
    rw [mul_add,mul_one,← mul_assoc,hB,one_mul]
    dsimp [R]; abel
  have hi : Function.Injective (1+B*F : Op) := by
    intro x y hxy
    apply hinj
    rw [← hf,mul_apply,mul_apply,hxy]
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range (fun j : Fin n => B (u j)))
  haveI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hS (x : E) : (B*F) x ∈ S := by
    simp only [mul_apply,F,sum_apply,map_sum,updateRank,smulRight_apply,map_smul]
    apply Submodule.sum_mem
    intro j hj
    apply S.smul_mem
    exact Submodule.subset_span ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
  have h := hunit.mul (finite_range_unit_of_injective (B*F) S hS hi)
  simpa only [hf] using h

theorem nuclear_unit_iff_injective (A : Op) (hA : Nuclear A) :
    IsUnit (1+A : Op) ↔ Function.Injective (1+A : Op) := by
  refine ⟨fun h => ?_,nuclear_unit_of_injective A hA⟩
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp h).1

theorem nuclear_not_unit_iff_null (A : Op) (hA : Nuclear A) :
    ¬IsUnit (1+A : Op) ↔ ∃ f : E, f ≠ 0 ∧ (1+A : Op) f = 0 := by
  rw [nuclear_unit_iff_injective A hA]
  refine ⟨fun h => ?_,fun ⟨f,hf,hker⟩ hinj => hf (hinj (hker.trans (map_zero _).symm))⟩
  rw [Function.Injective] at h
  push_neg at h
  obtain ⟨a,b,hab,hne⟩ := h
  refine ⟨a-b,sub_ne_zero.mpr hne,?_⟩
  rw [map_sub,hab,sub_self]

end M15.Fredholm
