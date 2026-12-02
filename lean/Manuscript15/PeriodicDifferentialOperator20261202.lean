import Manuscript15.PeriodicDifferentialAction20261202
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicDifferentialOperator20261202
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
variable {T : ℝ} [Fact (0 < T)]
def actualDomain (b : Background T) := {x : PivotSpace b // differentialDomain b x}

def actualOperator (b : Background T) (x : actualDomain b) : PivotSpace b :=
  Classical.choose ((differential_domain_iff b x.1).1 x.2)

theorem operator_graph (b : Background T) (x : actualDomain b) :
    weightedGraph b x.1 (actualOperator b x) :=
  Classical.choose_spec ((differential_domain_iff b x.1).1 x.2)

theorem operator_recovers (b : Background T) (x : actualDomain b) :
    weightedInverse b (actualOperator b x) = x.1 :=
  (operator_graph b x).symm

theorem operator_zero_inverse (b : Background T) (f : PivotSpace b) :
    ∃ x : actualDomain b, x.1 = weightedInverse b f ∧ actualOperator b x = f := by
  have hg : weightedGraph b (weightedInverse b f) f := rfl
  let x : actualDomain b := ⟨weightedInverse b f,(differential_domain_iff b _).2 ⟨f,hg⟩⟩
  exact ⟨x,rfl,weighted_graph_single b (operator_graph b x) hg⟩

theorem operator_graph_iff (b : Background T) (x : actualDomain b) (f : PivotSpace b) :
    weightedGraph b x.1 f ↔ actualOperator b x = f := by
  constructor
  · intro h
    exact weighted_graph_single b (operator_graph b x) h
  · intro h
    rw [← h]
    exact operator_graph b x
end Manuscript15.PeriodicDifferentialOperator20261202
#print axioms Manuscript15.PeriodicDifferentialOperator20261202.operator_graph
#print axioms Manuscript15.PeriodicDifferentialOperator20261202.operator_recovers
#print axioms Manuscript15.PeriodicDifferentialOperator20261202.operator_zero_inverse
#print axioms Manuscript15.PeriodicDifferentialOperator20261202.operator_graph_iff
