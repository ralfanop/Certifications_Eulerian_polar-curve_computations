import Manuscript15.PeriodicWeightedRealization20261202
import Manuscript15.PeriodicWeightedParityGap20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedOperatorGap20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicWeightedPivot20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedCoercivity20261202
open Manuscript15.PeriodicWeightedParityGap20261202
open Manuscript15.ReducedScalarCoercivity20261201
variable {T : ℝ} [Fact (0 < T)]

theorem mass_eq_norm (b : Background T) (u : EnergySpace b) :
    ‖pivotEmbedding b u‖^2 = mass T b.m b.a b.z (toSeq b u) := by
  rw [pivot_norm_sq,pivot_diagonal]
  change (∫ x, k b x*‖pivotEquiv b (pivotEmbedding b u) x‖^2 ∂μ T) = _
  rw [pivotEmbedding_apply]
  rfl

theorem energy_eq_norm (b : Background T) (u : EnergySpace b) :
    ‖u‖^2 = energy T b.m b.a b.z (toSeq b u) := by
  rw [energy_norm_sq,form_diagonal]

theorem operator_gap (b : Background T) (u : EnergySpace b) :
    (8/7:ℝ)*‖pivotEmbedding b u‖^2 ≤ ‖u‖^2 := by
  rw [mass_eq_norm,energy_eq_norm]
  apply uniform_gap T b.m b.a b.z (toSeq b u) b.hm
    (fun t => b.hmin.trans_le (b.ha t).1) b.hz
  · exact pivot_density_integrable b (Manuscript15.PeriodicFourierSobolev20261201.inclusion T (toSeq b u))
  · exact weighted_integrable T b.m b.amin b.amax b.a b.z (toSeq b u)
      b.hm b.hmin b.ha b.hz (density_measurable b (toSeq b u))

theorem operator_even_gap (b : Background T) (u : EnergySpace b) (x : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hz : ∀ t, b.z t ≤ 1-x) :
    (8*(2+3*x)/(14-9*x))*‖pivotEmbedding b u‖^2 ≤ ‖u‖^2 := by
  rw [mass_eq_norm,energy_eq_norm]
  apply even_parity_gap T b.m x b.a b.z (toSeq b u) b.hm hx hx1
    (fun t => b.hmin.trans_le (b.ha t).1) (fun t => ⟨(b.hz t).1,hz t⟩)
  · exact pivot_density_integrable b (Manuscript15.PeriodicFourierSobolev20261201.inclusion T (toSeq b u))
  · exact weighted_integrable T b.m b.amin b.amax b.a b.z (toSeq b u)
      b.hm b.hmin b.ha b.hz (density_measurable b (toSeq b u))

theorem operator_odd_gap (b : Background T) (u : EnergySpace b) (x : ℝ)
    (hm : 15 ≤ b.m) (hx : 0 < x) (hx1 : x ≤ 1) (hz : ∀ t, b.z t ≤ 1-x) :
    (15*(9+3*x)/(21-9*x))*‖pivotEmbedding b u‖^2 ≤ ‖u‖^2 := by
  rw [mass_eq_norm,energy_eq_norm]
  apply odd_parity_gap T b.m x b.a b.z (toSeq b u) hm hx hx1
    (fun t => b.hmin.trans_le (b.ha t).1) (fun t => ⟨(b.hz t).1,hz t⟩)
  · exact pivot_density_integrable b (Manuscript15.PeriodicFourierSobolev20261201.inclusion T (toSeq b u))
  · exact weighted_integrable T b.m b.amin b.amax b.a b.z (toSeq b u)
      b.hm b.hmin b.ha b.hz (density_measurable b (toSeq b u))

end Manuscript15.PeriodicWeightedOperatorGap20261202
#print axioms Manuscript15.PeriodicWeightedOperatorGap20261202.mass_eq_norm
#print axioms Manuscript15.PeriodicWeightedOperatorGap20261202.energy_eq_norm
#print axioms Manuscript15.PeriodicWeightedOperatorGap20261202.operator_gap
#print axioms Manuscript15.PeriodicWeightedOperatorGap20261202.operator_even_gap
#print axioms Manuscript15.PeriodicWeightedOperatorGap20261202.operator_odd_gap
