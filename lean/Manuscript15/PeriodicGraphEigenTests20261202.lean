import Manuscript15.PeriodicGraphMultiplicity20261202
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicGraphEigenTests20261202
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
open Manuscript15.PeriodicGraphMultiplicity20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
def inverseEigenTests (b : Background T) (u f : PivotSpace b) : Prop :=
  ∀ (mu : ℂ) (e : PivotSpace b), weightedInverse b e = mu • e →
    ⟪e,u⟫_ℂ = (starRingEnd ℂ) mu * ⟪e,f⟫_ℂ

theorem inverse_eigenpair_tests_iff (b : Background T) (u f : PivotSpace b) :
    weightedGraph b u f ↔ inverseEigenTests b u f := by
  constructor
  · intro h mu e he
    change u = weightedInverse b f at h
    rw [h,← weighted_symmetry b e f,he,inner_smul_left]
  · intro h
    have hz : u-weightedInverse b f ∈
        (⨆ mu : ℂ, eigenspace (weightedInverse b : Module.End ℂ (PivotSpace b)) mu)ᗮ := by
      rw [← Submodule.iInf_orthogonal,Submodule.mem_iInf]
      intro mu
      rw [Submodule.mem_orthogonal]
      intro e he
      rw [Module.End.mem_eigenspace_iff] at he
      change weightedInverse b e = mu • e at he
      rw [inner_sub_right,← weighted_symmetry b e f,he,inner_smul_left,h mu e he,sub_self]
    rw [weighted_eigenfamily_complete,Submodule.mem_bot] at hz
    exact sub_eq_zero.mp hz

theorem graph_eigenpair_tests_iff (b : Background T) (u f : PivotSpace b) :
    weightedGraph b u f ↔
      ∀ (lam : ℂ) (e : PivotSpace b), weightedGraph b e (lam • e) →
        ⟪e,f⟫_ℂ = (starRingEnd ℂ) lam * ⟪e,u⟫_ℂ := by
  constructor
  · intro h lam e he
    have hh := (weighted_graph_adjoint b u f).2 h e (lam • e) he
    rw [inner_smul_left] at hh
    exact hh.symm
  · intro h
    apply (inverse_eigenpair_tests_iff b u f).2
    intro mu e he
    by_cases hm : mu=0
    · have he0 : e=0 := by
        apply weighted_inverse_injective b
        simpa [hm] using he
      simp [he0]
    · have hg := weighted_eigen_to_graph b mu hm e he
      have hh := h mu⁻¹ e hg
      rw [map_inv₀] at hh
      have hn : (starRingEnd ℂ) mu ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hm
      calc
        ⟪e,u⟫_ℂ = (starRingEnd ℂ) mu * ((starRingEnd ℂ) mu)⁻¹ * ⟪e,u⟫_ℂ := by rw [mul_inv_cancel₀ hn,one_mul]
        _ = (starRingEnd ℂ) mu * ⟪e,f⟫_ℂ := by rw [mul_assoc,← hh]

theorem graph_domain_eigen_tests (b : Background T) (u : PivotSpace b) :
    (∃ f : PivotSpace b, weightedGraph b u f) ↔
      ∃ f : PivotSpace b, ∀ (lam : ℂ) (e : PivotSpace b), weightedGraph b e (lam • e) →
        ⟪e,f⟫_ℂ = (starRingEnd ℂ) lam * ⟪e,u⟫_ℂ := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,(graph_eigenpair_tests_iff b u f).1 hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,(graph_eigenpair_tests_iff b u f).2 hf⟩
end Manuscript15.PeriodicGraphEigenTests20261202
#print axioms Manuscript15.PeriodicGraphEigenTests20261202.inverse_eigenpair_tests_iff
#print axioms Manuscript15.PeriodicGraphEigenTests20261202.graph_eigenpair_tests_iff
#print axioms Manuscript15.PeriodicGraphEigenTests20261202.graph_domain_eigen_tests
