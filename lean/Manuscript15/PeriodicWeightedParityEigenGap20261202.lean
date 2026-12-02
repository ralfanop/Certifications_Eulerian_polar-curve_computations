import Manuscript15.PeriodicWeightedGraphGap20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedParityEigenGap20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedOperatorGap20261202
open Manuscript15.PeriodicWeightedGraphGap20261202
variable {T : ℝ} [Fact (0 < T)]

theorem eigen_bound (b : Background T) (d : ℝ)
    (hb : ∀ u : EnergySpace b, d*‖pivotEmbedding b u‖^2 ≤ ‖u‖^2)
    (x : PivotSpace b) (hx : x ≠ 0) (r : ℝ)
    (hg : weightedGraph b x ((r:ℂ) • x)) : d ≤ r := by
  have h := graph_bound b d hb x _ hg
  rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K] at h
  change d*‖x‖^2 ≤ ((r:ℂ)*((‖x‖:ℂ)^2)).re at h
  have he : ((r:ℂ)*((‖x‖:ℂ)^2)).re = r*‖x‖^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [he] at h
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.mpr hx) 2)

theorem even_eigen_gap (b : Background T) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hz : ∀ t, b.z t ≤ 1-s)
    (x : PivotSpace b) (hx : x ≠ 0) (r : ℝ)
    (hg : weightedGraph b x ((r:ℂ) • x)) :
    8*(2+3*s)/(14-9*s) ≤ r :=
  eigen_bound b _ (fun u => operator_even_gap b u s hs hs1 hz) x hx r hg

theorem odd_eigen_gap (b : Background T) (s : ℝ)
    (hm : 15 ≤ b.m) (hs : 0 < s) (hs1 : s ≤ 1) (hz : ∀ t, b.z t ≤ 1-s)
    (x : PivotSpace b) (hx : x ≠ 0) (r : ℝ)
    (hg : weightedGraph b x ((r:ℂ) • x)) :
    15*(9+3*s)/(21-9*s) ≤ r :=
  eigen_bound b _ (fun u => operator_odd_gap b u s hm hs hs1 hz) x hx r hg

theorem graph_norm_lower (b : Background T) (x f : PivotSpace b)
    (hg : weightedGraph b x f) : (8/7:ℝ)*‖x‖ ≤ ‖f‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have h := (graph_uniform b x f hg).trans (re_inner_le_norm f x)
    have hp := norm_pos_iff.mpr hx
    apply le_of_mul_le_mul_right _ hp
    calc
      (8/7:ℝ)*‖x‖*‖x‖ = (8/7:ℝ)*‖x‖^2 := by ring
      _ ≤ ‖f‖*‖x‖ := h

end Manuscript15.PeriodicWeightedParityEigenGap20261202
#print axioms Manuscript15.PeriodicWeightedParityEigenGap20261202.eigen_bound
#print axioms Manuscript15.PeriodicWeightedParityEigenGap20261202.even_eigen_gap
#print axioms Manuscript15.PeriodicWeightedParityEigenGap20261202.odd_eigen_gap
#print axioms Manuscript15.PeriodicWeightedParityEigenGap20261202.graph_norm_lower
