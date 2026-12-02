import Manuscript15.PeriodicDifferentialOperator20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicDifferentialRepresentative20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedMultiplication20261202
open Manuscript15.PeriodicWeightedReciprocal20261202
open Manuscript15.PeriodicWeightedFluxGraph20261202
open Manuscript15.PeriodicWeightedFluxDomain20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicDifferentialDomain20261202
open Manuscript15.PeriodicDifferentialAction20261202
open Manuscript15.PeriodicDifferentialOperator20261202
variable {T : ℝ} [Fact (0 < T)]
theorem potential_ae (b : Background T) (u : EnergySpace b) :
    (potential b u : AddCircle T → ℂ) =ᵐ[μ T]
      fun x => (v b x:ℂ)*inclusion T (toSeq b u) x :=
  Vfield_ae b _

theorem action_ae (b : Background T) (u : EnergySpace b) (g : ↥PeriodicFourierMultiplier20261201.Seq) :
    (toL2 b (differentialAction b u g) : AddCircle T → ℂ) =ᵐ[μ T]
      fun x => (((k b x)⁻¹:ℝ):ℂ) *
        ((v b x:ℂ)*inclusion T (toSeq b u) x-physicalDerivative T g x) := by
  have he : toL2 b (differentialAction b u g) = reciprocalField b (potential b u-physicalDerivative T g) := by
    unfold differentialAction
    rw [LinearEquiv.apply_symm_apply]
  rw [he]
  filter_upwards [reciprocal_ae b (potential b u-physicalDerivative T g),
    potential_ae b u,Lp.coeFn_sub (potential b u) (physicalDerivative T g)] with x h hp hs
  change reciprocalField b (potential b u-physicalDerivative T g) x =
    (((k b x)⁻¹:ℝ):ℂ)*((potential b u-physicalDerivative T g) x) at h
  change potential b u x = (v b x:ℂ)*inclusion T (toSeq b u) x at hp
  change (potential b u-physicalDerivative T g) x =
    potential b u x-physicalDerivative T g x at hs
  rw [h,hs,hp]

theorem operator_formula (b : Background T) (x : actualDomain b) :
    ∃ u : EnergySpace b, ∃ g : ↥PeriodicFourierMultiplier20261201.Seq,
      inclusion T (toSeq b u) = toL2 b x.1 ∧ inclusion T g = flux b u ∧
      (toL2 b (actualOperator b x) : AddCircle T → ℂ) =ᵐ[μ T]
        fun t => (((k b t)⁻¹:ℝ):ℂ) *
          ((v b t:ℂ)*inclusion T (toSeq b u) t-physicalDerivative T g t) := by
  obtain ⟨u,g,hu,hg,hf⟩ := (differential_action_exact b x.1 _).1 (operator_graph b x)
  exact ⟨u,g,hu,hg,by rw [hf]; exact action_ae b u g⟩
end Manuscript15.PeriodicDifferentialRepresentative20261202
#print axioms Manuscript15.PeriodicDifferentialRepresentative20261202.potential_ae
#print axioms Manuscript15.PeriodicDifferentialRepresentative20261202.action_ae
#print axioms Manuscript15.PeriodicDifferentialRepresentative20261202.operator_formula
