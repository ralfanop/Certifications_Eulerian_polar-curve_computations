import M15_Jost522_HSProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Real nuclear ideal operations and arbitrary-index rank-one families.
The countable support of an absolutely summable mass is constructed, not
assumed as an extra separability hypothesis. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped InnerProductSpace
open ContinuousLinearMap Set Function
namespace M15.Jost522.Fredholm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem exists_nuclear_of_family {ι : Type*} (u : ι → E) (ell : ι → E →L[ℂ] ℂ)
    (hs : Summable (fun i => ‖ell i‖*‖u i‖)) :
    ∃ P : NuclearPresentation E, P.operator = ∑' i, (ell i).smulRight (u i) := by
  classical
  let g := fun i => ‖ell i‖*‖u i‖
  let S := Function.support g
  letI : Encodable S := hs.countable_support.toEncodable
  let enc : S → ℕ := Encodable.encode
  have hinj : Injective enc := Encodable.encode_injective
  let un : ℕ → E := extend enc (fun i : S => u i) (fun _ => 0)
  let en : ℕ → E →L[ℂ] ℂ := extend enc (fun i : S => ell i) (fun _ => 0)
  have hu (i : S) : un (enc i) = u i := hinj.extend_apply _ _ i
  have he (i : S) : en (enc i) = ell i := hinj.extend_apply _ _ i
  have hun (n : ℕ) (hn : n ∉ range enc) : un n = 0 := extend_apply' _ _ n hn
  have hen (n : ℕ) (hn : n ∉ range enc) : en n = 0 := extend_apply' _ _ n hn
  have hm : Summable (fun n => ‖en n‖*‖un n‖) := by
    apply (hinj.summable_iff (fun n hn => by rw [hun n hn, norm_zero,mul_zero])).1
    change Summable (fun i : S => ‖en (enc i)‖*‖un (enc i)‖)
    simp_rw [he,hu]
    exact hs.subtype S
  let P : NuclearPresentation E := ⟨un,en,hm⟩
  refine ⟨P,?_⟩
  unfold NuclearPresentation.operator
  have hsub : Function.support (fun i => (ell i).smulRight (u i)) ⊆ S := by
    intro i hi
    change (ell i).smulRight (u i) ≠ 0 at hi
    change ‖ell i‖*‖u i‖ ≠ 0
    intro h
    have hh : ‖(ell i).smulRight (u i)‖ = 0 := by rw [norm_smulRight_apply,h]
    exact hi (norm_eq_zero.mp hh)
  calc
    _ = ∑' i : S, (P.term (enc i)) := by
      symm
      exact hinj.tsum_eq (fun n hn => by
        change P.term n ≠ 0 at hn
        by_cases h : n ∈ range enc
        · exact h
        · exfalso
          exact hn (by ext z; simp [P,NuclearPresentation.term,hun n h,smulRight_apply]))
    _ = ∑' i : S, (ell i).smulRight (u i) := by
      apply tsum_congr
      intro i
      change (en (enc i)).smulRight (un (enc i)) = _
      rw [he,hu]
    _ = _ := tsum_subtype_eq_of_support_subset hsub

theorem hs_adjoint_product_nuclear {ι : Type*} (b : HilbertBasis ι ℂ F)
    (A C : F →L[ℂ] E)
    (hA : Summable fun i => ‖A (b i)‖^2)
    (hC : Summable fun i => ‖C (b i)‖^2) :
    ∃ P : NuclearPresentation E, P.operator = A.comp C.adjoint := by
  have hs : Summable (fun i => ‖(innerSL ℂ (C (b i)))‖*‖A (b i)‖) := by
    refine Summable.of_norm_bounded _ ((hA.add hC).mul_left (1/2:ℝ)) ?_
    intro i
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hn : ‖innerSL ℂ (C (b i))‖ = ‖C (b i)‖ :=
      (InnerProductSpace.toDual ℂ E).norm_map _
    rw [hn]
    nlinarith [sq_nonneg (‖A (b i)‖-‖C (b i)‖)]
  obtain ⟨P,hP⟩ := exists_nuclear_of_family (fun i => A (b i)) (fun i => innerSL ℂ (C (b i))) hs
  refine ⟨P,?_⟩
  rw [hP]
  ext x
  have hh := A.hasSum (b.hasSum_repr (C.adjoint x))
  have hsum := hh.tsum_eq
  have hterm : Summable (fun i => (innerSL ℂ (C (b i))).smulRight (A (b i))) :=
    Summable.of_norm (by simpa only [norm_smulRight_apply] using hs)
  have happ := ((ContinuousLinearMap.apply ℂ E) x).hasSum hterm.hasSum
  change HasSum (fun i => ((innerSL ℂ (C (b i))).smulRight (A (b i))) x) ((∑' i, (innerSL ℂ (C (b i))).smulRight (A (b i))) x) at happ
  rw [← happ.tsum_eq]
  simpa only [smulRight_apply, innerSL_apply_coe, b.repr_apply_apply,
    adjoint_inner_right,map_smul,coe_comp', Function.comp_apply] using hsum

theorem rankOne_nuclear (u : E) (ell : E →L[ℂ] ℂ) :
    ∃ P : NuclearPresentation E, P.operator = ell.smulRight u := by
  obtain ⟨P,h⟩ := exists_nuclear_of_family (fun _ : Unit => u)
    (fun _ : Unit => ell) (summable_of_finite_support (Set.toFinite _))
  refine ⟨P,?_⟩
  simpa using h

theorem nuclear_add (P Q : NuclearPresentation E) :
    ∃ R : NuclearPresentation E, R.operator = P.operator + Q.operator := by
  let u : ℕ ⊕ ℕ → E := Sum.elim P.u Q.u
  let ell : ℕ ⊕ ℕ → E →L[ℂ] ℂ := Sum.elim P.ell Q.ell
  have hs : Summable (fun i => ‖ell i‖*‖u i‖) :=
    Summable.sum _ P.summable_mass Q.summable_mass
  obtain ⟨R,h⟩ := exists_nuclear_of_family u ell hs
  refine ⟨R,?_⟩
  rw [h]
  exact Summable.tsum_sum P.term_summable_norm.of_norm Q.term_summable_norm.of_norm

namespace NuclearPresentation
variable (P : NuclearPresentation E)

def rightMultiply (T : E →L[ℂ] E) : NuclearPresentation E where
  u := P.u
  ell j := (P.ell j).comp T
  summable_mass := by
    refine Summable.of_norm_bounded _ (P.summable_mass.mul_left ‖T‖) ?_
    intro j
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (‖P.ell j‖ * ‖T‖)*‖P.u j‖ := mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = _ := by ring

theorem rightMultiply_operator (T : E →L[ℂ] E) :
    (P.rightMultiply T).operator = P.operator.comp T := by
  ext x
  rw [(P.rightMultiply T).operator_apply]
  change _ = P.operator (T x)
  rw [P.operator_apply]
  rfl

end NuclearPresentation

end M15.Jost522.Fredholm
