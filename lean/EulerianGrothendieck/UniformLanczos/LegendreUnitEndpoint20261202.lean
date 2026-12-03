import UniformLanczos.LegendreFiniteSpan20261202

noncomputable section
open Polynomial Finset MeasureTheory
open UniformLanczos.LegendreExactGram20261202
open UniformLanczos.LegendreUnitGram20261202
open UniformLanczos.LegendreFiniteSpan20261202
open UniformLanczos.ActualLegendreEndpoint20261202
namespace UniformLanczos.LegendreUnitEndpoint20261202

theorem unit_eq_shifted (j : ℕ) (x : ℝ) : unit j x=shiftedUnit j x := by
  unfold unit shiftedUnit legendreReal
  rw [Polynomial.eval_map]
  rfl

theorem unit_interval_endpoint (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n) :
    (p.eval 1)^2 ≤ ((n:ℝ)+1)^2 * ∫ x in (0:ℝ)..1,(p.eval x)^2 := by
  obtain ⟨a,ha⟩ := finite_unit_expansion n p hp
  have hi := finite_unit_parseval (range (n+1)) a
  have he : (∫ x in (0:ℝ)..1,(p.eval x)^2) = ∑ j ∈ range (n+1),a j^2 := by
    simp_rw [ha]
    exact hi
  rw [he,ha]
  simp_rw [unit_eq_shifted]
  exact endpoint_expansion_bound n a

end UniformLanczos.LegendreUnitEndpoint20261202
#print axioms UniformLanczos.LegendreUnitEndpoint20261202.unit_eq_shifted
#print axioms UniformLanczos.LegendreUnitEndpoint20261202.unit_interval_endpoint
