import Manuscript15.PeriodicGraphSpectralComplete20261202
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicGraphMultiplicity20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedPositiveSpectrum20261202
open Manuscript15.PeriodicWeightedSpectralOrthogonality20261202
open Manuscript15.CoerciveFormGraph20261201
open Manuscript15.CoerciveCompactSpectrum20261201
open Manuscript15.PeriodicGraphEigenspace20261202
open Manuscript15.PeriodicGraphSpectralComplete20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
theorem graph_eigenspace_finite (b : Background T) (lam : ℂ) (hl : lam ≠ 0) :
    FiniteDimensional ℂ (graphEigenspace b lam) := by
  rw [graph_eigenspace_reciprocal b lam hl]
  exact weighted_eigenspace_finite b lam⁻¹ (inv_ne_zero hl)

theorem graph_multiplicity_reciprocal (b : Background T) (lam : ℂ) (hl : lam ≠ 0) :
    Module.finrank ℂ (graphEigenspace b lam) =
    Module.finrank ℂ (eigenspace (weightedInverse b : Module.End ℂ (PivotSpace b)) lam⁻¹) := by
  rw [graph_eigenspace_reciprocal b lam hl]

theorem graph_eigenvalue_real_positive (b : Background T) (lam : ℂ) (u : PivotSpace b)
    (hu : u ≠ 0) (hg : weightedGraph b u (lam • u)) :
    lam.im=0 ∧ 0<lam.re := by
  have hn := graph_eigen_nonzero_value b u hu lam hg
  have he := graph_eigen_to_inverse (pivotEmbedding b) lam hn u hg
  obtain ⟨hi,hp⟩ := eigenvalue_real_positive b u hu lam⁻¹ he
  have hc : lam⁻¹ = ((lam⁻¹).re:ℂ) := by apply Complex.ext <;> simp [hi]
  have hl : lam = (((lam⁻¹).re)⁻¹:ℝ) := by
    calc
      lam = (lam⁻¹)⁻¹ := (inv_inv lam).symm
      _ = (((lam⁻¹).re:ℂ))⁻¹ := congrArg Inv.inv hc
      _ = _ := (Complex.ofReal_inv _).symm
  rw [hl]
  exact ⟨Complex.ofReal_im _,by rw [Complex.ofReal_re]; exact inv_pos.mpr hp⟩
end Manuscript15.PeriodicGraphMultiplicity20261202
#print axioms Manuscript15.PeriodicGraphMultiplicity20261202.graph_eigenspace_finite
#print axioms Manuscript15.PeriodicGraphMultiplicity20261202.graph_multiplicity_reciprocal
#print axioms Manuscript15.PeriodicGraphMultiplicity20261202.graph_eigenvalue_real_positive
