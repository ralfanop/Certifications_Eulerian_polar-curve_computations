import Manuscript15.PeriodicWeightedSpectralOrthogonality20261202
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicGraphEigenspace20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedPositiveSpectrum20261202
open Manuscript15.PeriodicWeightedSpectralOrthogonality20261202
open Manuscript15.CoerciveFormGraph20261201
open Manuscript15.CoerciveCompactSpectrum20261201
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
def graphEigenspace (b : Background T) (lam : ℂ) : Submodule ℂ (PivotSpace b) where
  carrier := {x | weightedGraph b x (lam • x)}
  zero_mem' := by
    change (0 : PivotSpace b) = weightedInverse b (lam • 0)
    rw [smul_zero,map_zero]
  add_mem' := by
    intro x y hx hy
    change x = weightedInverse b (lam • x) at hx
    change y = weightedInverse b (lam • y) at hy
    change x+y = weightedInverse b (lam • (x+y))
    rw [smul_add,map_add,← hx,← hy]
  smul_mem' := by
    intro c x hx
    change x = weightedInverse b (lam • x) at hx
    change c • x = weightedInverse b (lam • (c • x))
    rw [smul_comm lam c x,map_smul,← hx]

theorem mem_graphEigenspace (b : Background T) (lam : ℂ) (u : PivotSpace b) :
    u ∈ graphEigenspace b lam ↔ weightedGraph b u (lam • u) := Iff.rfl

theorem graph_eigenspace_reciprocal (b : Background T) (lam : ℂ) (hl : lam ≠ 0) :
    graphEigenspace b lam = eigenspace (weightedInverse b : Module.End ℂ (PivotSpace b)) lam⁻¹ := by
  ext u
  rw [mem_graphEigenspace,Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    exact graph_eigen_to_inverse (pivotEmbedding b) lam hl u h
  · intro h
    have he := weighted_eigen_to_graph b lam⁻¹ (inv_ne_zero hl) u h
    simpa only [inv_inv] using he

theorem graph_eigenspace_zero (b : Background T) : graphEigenspace b 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro u hu
  rw [Submodule.mem_bot]
  change u = weightedInverse b ((0:ℂ) • u) at hu
  simpa using hu

theorem inverse_eigenspace_zero (b : Background T) :
    eigenspace (weightedInverse b : Module.End ℂ (PivotSpace b)) 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro u hu
  rw [Submodule.mem_bot]
  rw [Module.End.mem_eigenspace_iff] at hu
  apply weighted_inverse_injective b
  simpa using hu
end Manuscript15.PeriodicGraphEigenspace20261202
#print axioms Manuscript15.PeriodicGraphEigenspace20261202.mem_graphEigenspace
#print axioms Manuscript15.PeriodicGraphEigenspace20261202.graph_eigenspace_reciprocal
#print axioms Manuscript15.PeriodicGraphEigenspace20261202.graph_eigenspace_zero
#print axioms Manuscript15.PeriodicGraphEigenspace20261202.inverse_eigenspace_zero
