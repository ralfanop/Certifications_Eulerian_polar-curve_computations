import UniformLanczos.KreinExactContract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
namespace UniformLanczos.M12PolarRangeIsometry

/-- The range isometry in PolarBlock extends to the closure by
continuity; it is not asserted to be unitary on the entire Hilbert space. -/
theorem polar_closure_isometry (u : Bonds) (D V : Op)
    (h : PolarBlock u D V) (x : H) (hx : x∈closure (Set.range D)) :
    ‖V x‖=‖x‖ := by
  have hs : IsClosed {y : H | ‖V y‖=‖y‖} :=
    isClosed_eq V.continuous.norm continuous_norm
  have hsub : Set.range D ⊆ {y : H | ‖V y‖=‖y‖} := by
    rintro _ ⟨y,rfl⟩
    exact h.2.2.2.2.1 y
  exact closure_minimal hsub hs hx

/-- Any bounded functional-calculus factor taking values in the
closed initial range retains its full operator norm under the polar map. -/
theorem polar_composition_norm (u : Bonds) (D V F : Op)
    (h : PolarBlock u D V) (hF : ∀ x : H, F x∈closure (Set.range D)) :
    ‖V*F‖=‖F‖ := by
  have hnorm (x : H) : ‖(V*F) x‖=‖F x‖ :=
    polar_closure_isometry u D V h (F x) (hF x)
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [hnorm]
    exact F.le_opNorm x
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [← hnorm]
    exact (V*F).le_opNorm x

end UniformLanczos.M12PolarRangeIsometry
#print axioms UniformLanczos.M12PolarRangeIsometry.polar_closure_isometry
#print axioms UniformLanczos.M12PolarRangeIsometry.polar_composition_norm
