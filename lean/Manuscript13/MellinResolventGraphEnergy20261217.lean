import Manuscript13.MellinGraphEnergy20261217
import Manuscript13.MellinWeakGenerator20261216
/-! Graph-energy identities and the resolvent coordinates of the concrete
maximal Mellin generator. The closed graph and skew symmetry are imported. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Manuscript13.MellinResolventGraphEnergy20261217
noncomputable section
open Manuscript13.MellinL2LogJacobian20261124 (expMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124
open Manuscript13.MellinDilationGenerator20261129
open Manuscript13.EulerianMellinApplications20261216
open Manuscript13.MellinGraphEnergy20261217
open Manuscript13.MellinWeakGenerator20261216

def graphEnergy (f : domainSubmodule) : ℝ :=
  ‖f.1‖^2+‖maximalGenerator f‖^2
def graphCoordinate (f : domainSubmodule) : H expMeasure :=
  f.1-maximalGenerator f
theorem graphEnergy_nonneg (f : domainSubmodule) : 0≤graphEnergy f := by
  unfold graphEnergy
  positivity
theorem graphEnergy_coordinate (f : domainSubmodule) :
    graphEnergy f=‖graphCoordinate f‖^2 := by
  have h := graph_shift_energy f.1 (maximalGenerator f) (generatorValue_graph f) 1
  simpa [graphEnergy,graphCoordinate] using h.symm
theorem graphCoordinate_inverse (f : domainSubmodule) :
    generatorInverse (graphCoordinate f)=f.1 :=
  ((graph_iff_inverse f.1 (maximalGenerator f)).1 (generatorValue_graph f)).symm
theorem resolventCoordinate_inverse (f : H expMeasure) :
    graphCoordinate (resolventIntoDomain f)=f :=
  identity_minus_generator_inverse f
theorem resolventDomain_coordinate (f : domainSubmodule) :
    resolventIntoDomain (graphCoordinate f)=f := by
  apply Subtype.ext
  exact graphCoordinate_inverse f
theorem graphCoordinate_injective : Function.Injective graphCoordinate := by
  intro f g h
  rw [← resolventDomain_coordinate f,← resolventDomain_coordinate g,h]
theorem graphCoordinate_surjective : Function.Surjective graphCoordinate := by
  intro f
  exact ⟨resolventIntoDomain f,resolventCoordinate_inverse f⟩
theorem graphCoordinate_add (f g : domainSubmodule) :
    graphCoordinate (f+g)=graphCoordinate f+graphCoordinate g := by
  unfold graphCoordinate
  change f.1+g.1-maximalGenerator (f+g)=_
  rw [map_add]
  abel
theorem graphCoordinate_smul (c : ℂ) (f : domainSubmodule) :
    graphCoordinate (c • f)=c • graphCoordinate f := by
  unfold graphCoordinate
  change c • f.1-maximalGenerator (c • f)=_
  rw [map_smul,smul_sub]
theorem graphCoordinate_sub (f g : domainSubmodule) :
    graphCoordinate (f-g)=graphCoordinate f-graphCoordinate g := by
  unfold graphCoordinate
  change f.1-g.1-maximalGenerator (f-g)=_
  rw [map_sub]
  abel
def graphCoordinateEquiv : domainSubmodule ≃ₗ[ℂ] H expMeasure where
  toFun := graphCoordinate
  invFun := resolventIntoDomain
  left_inv := resolventDomain_coordinate
  right_inv := resolventCoordinate_inverse
  map_add' := graphCoordinate_add
  map_smul' := graphCoordinate_smul
theorem graphEnergy_resolvent (f : H expMeasure) :
    graphEnergy (resolventIntoDomain f)=‖f‖^2 := by
  rw [graphEnergy_coordinate,resolventCoordinate_inverse]
theorem graphEnergy_distance (f g : domainSubmodule) :
    graphEnergy (f-g)=‖graphCoordinate f-graphCoordinate g‖^2 := by
  rw [graphEnergy_coordinate,graphCoordinate_sub]
theorem graphEnergy_zero_iff (f : domainSubmodule) : graphEnergy f=0 ↔ f=0 := by
  rw [graphEnergy_coordinate]
  constructor
  · intro h
    apply graphCoordinate_injective
    have he : graphCoordinate f=0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖graphCoordinate f‖])
    change graphCoordinate f=graphCoordinateEquiv 0
    rw [map_zero,he]
  · rintro rfl
    change ‖graphCoordinateEquiv 0‖^2=0
    rw [map_zero,norm_zero]
    norm_num
theorem graphEnergy_smul (c : ℂ) (f : domainSubmodule) :
    graphEnergy (c • f)=‖c‖^2*graphEnergy f := by
  rw [graphEnergy_coordinate,graphCoordinate_smul,norm_smul,mul_pow,graphEnergy_coordinate]
theorem graphEnergy_vector_lower (f : domainSubmodule) :
    ‖f.1‖≤‖graphCoordinate f‖ := by
  have h := graph_shift_norm_lower f.1 (maximalGenerator f) (generatorValue_graph f) 1
  simpa [graphCoordinate] using h
theorem graphEnergy_derivative_lower (f : domainSubmodule) :
    ‖maximalGenerator f‖≤‖graphCoordinate f‖ := by
  have h := graph_derivative_norm_lower f.1 (maximalGenerator f) (generatorValue_graph f) 1
  simpa [graphCoordinate] using h
def domainEvolution (t : ℝ) (f : domainSubmodule) : domainSubmodule :=
  ⟨dilationGroup t f.1,⟨dilationGroup t (maximalGenerator f),
    dilation_graph_invariant t f.1 (maximalGenerator f) (generatorValue_graph f)⟩⟩
theorem domainEvolution_generator (t : ℝ) (f : domainSubmodule) :
    maximalGenerator (domainEvolution t f)=dilationGroup t (maximalGenerator f) :=
  generatorValue_unique _ _ (dilation_graph_invariant t f.1 (maximalGenerator f) (generatorValue_graph f))
theorem domainEvolution_coordinate (t : ℝ) (f : domainSubmodule) :
    graphCoordinate (domainEvolution t f)=dilationGroup t (graphCoordinate f) := by
  unfold graphCoordinate
  rw [domainEvolution_generator,map_sub]
  rfl
theorem domainEvolution_energy (t : ℝ) (f : domainSubmodule) :
    graphEnergy (domainEvolution t f)=graphEnergy f := by
  rw [graphEnergy_coordinate,domainEvolution_coordinate,dilationGroup_norm,graphEnergy_coordinate]
theorem domainEvolution_add (t u : ℝ) (f : domainSubmodule) :
    domainEvolution (t+u) f=domainEvolution t (domainEvolution u f) := by
  apply Subtype.ext
  exact dilationGroup_add t u f.1
theorem domainEvolution_resolvent (t : ℝ) (f : H expMeasure) :
    domainEvolution t (resolventIntoDomain f)=resolventIntoDomain (dilationGroup t f) := by
  apply graphCoordinate_injective
  rw [domainEvolution_coordinate,resolventCoordinate_inverse,resolventCoordinate_inverse]
end
end Manuscript13.MellinResolventGraphEnergy20261217
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphCoordinate
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy_nonneg
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy_coordinate
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphCoordinate_inverse
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.resolventCoordinate_inverse
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.resolventDomain_coordinate
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphCoordinate_injective
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphCoordinate_surjective
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphCoordinate_add
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphCoordinate_smul
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphCoordinate_sub
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphCoordinateEquiv
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy_resolvent
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy_distance
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy_zero_iff
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy_smul
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy_vector_lower
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.graphEnergy_derivative_lower
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.domainEvolution
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.domainEvolution_generator
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.domainEvolution_coordinate
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.domainEvolution_energy
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.domainEvolution_add
#print axioms Manuscript13.MellinResolventGraphEnergy20261217.domainEvolution_resolvent
