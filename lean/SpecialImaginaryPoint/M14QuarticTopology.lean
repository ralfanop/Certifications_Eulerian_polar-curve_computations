import SpecialImaginaryPoint.M14ElementaryEquations

/-! M14.125 (251): actual affine chart of the quartic graph.
The identification of the projective normalization with its one-point
compactification is a separate obligation. -/
noncomputable section
namespace Manuscript14.QuarticTopology
open Set
open Manuscript14.ElementaryEquations

abbrev PuncturedGraph := {p : ℝ × ℝ // p.2 = quartic p.1 ∧ p.1 ≠ 0}
abbrev PuncturedLine := {x : ℝ // x ≠ 0}

theorem quartic_continuous : Continuous quartic := by
  unfold quartic
  fun_prop

def graphChart : PuncturedGraph ≃ₜ PuncturedLine where
  toFun p := ⟨p.1.1, p.2.2⟩
  invFun x := ⟨(x.1, quartic x.1), rfl, x.2⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl p.2.1.symm
  right_inv x := by rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.prodMk (quartic_continuous.comp continuous_subtype_val)).subtype_mk _

theorem actual_punctured_graph_split :
    {p : ℝ × ℝ | p.2 = quartic p.1 ∧ p.1 ≠ 0} =
      (fun x : ℝ => (x, quartic x)) '' Iio 0 ∪
      (fun x : ℝ => (x, quartic x)) '' Ioi 0 := by
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inl ⟨p.1, h, Prod.ext rfl hp.symm⟩
    · exact Or.inr ⟨p.1, h, Prod.ext rfl hp.symm⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨rfl, ne_of_lt hx⟩
    · exact ⟨rfl, ne_of_gt hx⟩

theorem negative_branch_connected :
    IsConnected ((fun x : ℝ => (x, quartic x)) '' Iio 0) :=
  isConnected_Iio.image _ (continuous_id.prodMk quartic_continuous).continuousOn

theorem positive_branch_connected :
    IsConnected ((fun x : ℝ => (x, quartic x)) '' Ioi 0) :=
  isConnected_Ioi.image _ (continuous_id.prodMk quartic_continuous).continuousOn

#print axioms Manuscript14.QuarticTopology.graphChart
#print axioms Manuscript14.QuarticTopology.actual_punctured_graph_split
#print axioms Manuscript14.QuarticTopology.negative_branch_connected
#print axioms Manuscript14.QuarticTopology.positive_branch_connected
end Manuscript14.QuarticTopology
