import Manuscript15.PeriodicWeightedOperatorGap20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedGraphGap20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedOperatorGap20261202
variable {T : ℝ} [Fact (0 < T)]

theorem graph_bound (b : Background T) (d : ℝ)
    (hb : ∀ u : EnergySpace b, d*‖pivotEmbedding b u‖^2 ≤ ‖u‖^2)
    (x f : PivotSpace b) (hg : weightedGraph b x f) :
    d*‖x‖^2 ≤ RCLike.re ⟪f,x⟫_ℂ := by
  obtain ⟨u,hu,hw⟩ := (weighted_graph_variational b x f).1 hg
  have h := hb u
  have he : ‖u‖^2 = RCLike.re ⟪f,x⟫_ℂ := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),hw u,hu]
  rw [hu,he] at h
  exact h

theorem graph_uniform (b : Background T) (x f : PivotSpace b)
    (hg : weightedGraph b x f) :
    (8/7:ℝ)*‖x‖^2 ≤ RCLike.re ⟪f,x⟫_ℂ :=
  graph_bound b _ (operator_gap b) x f hg

theorem graph_even (b : Background T) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hz : ∀ t, b.z t ≤ 1-s)
    (x f : PivotSpace b) (hg : weightedGraph b x f) :
    (8*(2+3*s)/(14-9*s))*‖x‖^2 ≤ RCLike.re ⟪f,x⟫_ℂ :=
  graph_bound b _ (fun u => operator_even_gap b u s hs hs1 hz) x f hg

theorem graph_odd (b : Background T) (s : ℝ)
    (hm : 15 ≤ b.m) (hs : 0 < s) (hs1 : s ≤ 1) (hz : ∀ t, b.z t ≤ 1-s)
    (x f : PivotSpace b) (hg : weightedGraph b x f) :
    (15*(9+3*s)/(21-9*s))*‖x‖^2 ≤ RCLike.re ⟪f,x⟫_ℂ :=
  graph_bound b _ (fun u => operator_odd_gap b u s hm hs hs1 hz) x f hg

theorem real_eigenvalue_gap (b : Background T) (x : PivotSpace b)
    (hx : x ≠ 0) (r : ℝ) (hg : weightedGraph b x ((r:ℂ) • x)) :
    8/7 ≤ r := by
  have h := graph_uniform b x _ hg
  rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K] at h
  have he : RCLike.re ((r:ℂ)*((‖x‖:ℂ)^2)) = r*‖x‖^2 := by
    change ((r:ℂ)*((‖x‖:ℂ)^2)).re = _
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  change (8/7:ℝ)*‖x‖^2 ≤ ((r:ℂ)*((‖x‖:ℂ)^2)).re at h
  change ((r:ℂ)*((‖x‖:ℂ)^2)).re = _ at he
  rw [he] at h
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.mpr hx) 2)

end Manuscript15.PeriodicWeightedGraphGap20261202
#print axioms Manuscript15.PeriodicWeightedGraphGap20261202.graph_bound
#print axioms Manuscript15.PeriodicWeightedGraphGap20261202.graph_uniform
#print axioms Manuscript15.PeriodicWeightedGraphGap20261202.graph_even
#print axioms Manuscript15.PeriodicWeightedGraphGap20261202.graph_odd
#print axioms Manuscript15.PeriodicWeightedGraphGap20261202.real_eigenvalue_gap
