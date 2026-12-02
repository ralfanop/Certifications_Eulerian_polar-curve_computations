import Manuscript15.PeriodicWeightedInverseBound20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedShiftInjectivity20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedInverseBound20261202
variable {T : ℝ} [Fact (0 < T)]

def shifted (b : Background T) (z : ℂ) : PivotSpace b →L[ℂ] PivotSpace b :=
  ContinuousLinearMap.id ℂ (PivotSpace b)-z • weightedInverse b

theorem shifted_lower (b : Background T) (z : ℂ) (u : PivotSpace b) :
    (1-‖z‖*(7/8:ℝ))*‖u‖ ≤ ‖shifted b z u‖ := by
  have h := (weightedInverse b).le_opNorm u
  have hb := h.trans (mul_le_mul_of_nonneg_right (inverse_opNorm b) (norm_nonneg u))
  have ht : ‖u‖ ≤ ‖u-z • weightedInverse b u‖+‖z • weightedInverse b u‖ := by
    calc
      ‖u‖ = ‖(u-z • weightedInverse b u)+z • weightedInverse b u‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [norm_smul] at ht
  have hh := mul_le_mul_of_nonneg_left hb (norm_nonneg z)
  change (1-‖z‖*(7/8:ℝ))*‖u‖ ≤ ‖u-z • weightedInverse b u‖
  linarith

theorem shifted_injective (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7) :
    Function.Injective (shifted b z) := by
  intro u v h
  have hh := shifted_lower b z (u-v)
  rw [map_sub,h,sub_self,norm_zero] at hh
  have hp : 0 < 1-‖z‖*(7/8:ℝ) := by linarith
  have he : ‖u-v‖=0 := by
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos hp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)))
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

theorem shifted_stability (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (u v : PivotSpace b) :
    ‖u-v‖ ≤ (1-‖z‖*(7/8:ℝ))⁻¹ * ‖shifted b z u-shifted b z v‖ := by
  have hh := shifted_lower b z (u-v)
  rw [map_sub] at hh
  have hp : 0 < 1-‖z‖*(7/8:ℝ) := by linarith
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hh)

theorem graph_shift_excludes (b : Background T) (z : ℂ) (hz : ‖z‖ < 8/7)
    (u : PivotSpace b) (hg : weightedGraph b u (z • u)) : u=0 := by
  change u = weightedInverse b (z • u) at hg
  rw [map_smul] at hg
  apply shifted_injective b z hz
  rw [map_zero]
  change u-z • weightedInverse b u=0
  exact sub_eq_zero.mpr hg

end Manuscript15.PeriodicWeightedShiftInjectivity20261202
#print axioms Manuscript15.PeriodicWeightedShiftInjectivity20261202.shifted_lower
#print axioms Manuscript15.PeriodicWeightedShiftInjectivity20261202.shifted_injective
#print axioms Manuscript15.PeriodicWeightedShiftInjectivity20261202.shifted_stability
#print axioms Manuscript15.PeriodicWeightedShiftInjectivity20261202.graph_shift_excludes
