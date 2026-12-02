import Manuscript15.PeriodicWeightedPositiveSpectrum20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicWeightedSpectralOrthogonality20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedPositiveSpectrum20261202
open Manuscript15.CoerciveFormGraph20261201
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b

theorem weighted_symmetry (b : Background T) (u v : PivotSpace b) :
    ⟪weightedInverse b u,v⟫_ℂ = ⟪u,weightedInverse b v⟫_ℂ :=
  inverse_symmetric (pivotEmbedding b) u v

theorem inverse_eigen_orthogonal (b : Background T) (u v : PivotSpace b)
    (r s : ℝ) (hne : r ≠ s)
    (hu : weightedInverse b u = (r:ℂ) • u)
    (hv : weightedInverse b v = (s:ℂ) • v) :
    ⟪u,v⟫_ℂ = 0 := by
  have h := weighted_symmetry b u v
  rw [hu,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  have he : ((r:ℂ)-(s:ℂ))*⟪u,v⟫_ℂ = 0 := by
    rw [sub_mul,h,sub_self]
  have hn : (r:ℂ)-(s:ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hne
  exact (mul_eq_zero.mp he).resolve_left hn

theorem graph_eigen_orthogonal (b : Background T) (u v : PivotSpace b)
    (r s : ℝ) (hne : r ≠ s)
    (hu : weightedGraph b u ((r:ℂ) • u))
    (hv : weightedGraph b v ((s:ℂ) • v)) :
    ⟪u,v⟫_ℂ = 0 := by
  have h := (weighted_graph_adjoint b v ((s:ℂ) • v)).2 hv u ((r:ℂ) • u) hu
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  have he : ((r:ℂ)-(s:ℂ))*⟪u,v⟫_ℂ = 0 := by
    rw [sub_mul,h,sub_self]
  have hn : (r:ℂ)-(s:ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hne
  exact (mul_eq_zero.mp he).resolve_left hn

theorem graph_eigen_nonzero_value (b : Background T) (u : PivotSpace b)
    (hu : u ≠ 0) (r : ℂ) (h : weightedGraph b u (r • u)) : r ≠ 0 := by
  intro hz
  change u = weightedInverse b (r • u) at h
  rw [hz,zero_smul,map_zero] at h
  exact hu h

end Manuscript15.PeriodicWeightedSpectralOrthogonality20261202
#print axioms Manuscript15.PeriodicWeightedSpectralOrthogonality20261202.weighted_symmetry
#print axioms Manuscript15.PeriodicWeightedSpectralOrthogonality20261202.inverse_eigen_orthogonal
#print axioms Manuscript15.PeriodicWeightedSpectralOrthogonality20261202.graph_eigen_orthogonal
#print axioms Manuscript15.PeriodicWeightedSpectralOrthogonality20261202.graph_eigen_nonzero_value
