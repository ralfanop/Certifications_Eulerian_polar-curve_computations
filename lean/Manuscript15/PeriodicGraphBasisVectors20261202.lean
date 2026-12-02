import Manuscript15.PeriodicGraphEigenTests20261202
import Mathlib.Analysis.InnerProductSpace.l2Space
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphBasisVectors20261202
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
open Manuscript15.PeriodicGraphEigenTests20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
abbrev EigenIndex (b : Background T) :=
  Σ r : {z : ℂ // z ≠ 0}, Fin (Module.finrank ℂ (graphEigenspace b r.1))
def localBasis (b : Background T) (r : {z : ℂ // z ≠ 0}) :
    OrthonormalBasis (Fin (Module.finrank ℂ (graphEigenspace b r.1))) ℂ (graphEigenspace b r.1) :=
  letI := graph_eigenspace_finite b r.1 r.2
  stdOrthonormalBasis ℂ (graphEigenspace b r.1)
def basisVector (b : Background T) (i : EigenIndex b) : PivotSpace b :=
  (localBasis b i.1 i.2).val
def eigenvalue (b : Background T) (i : EigenIndex b) : ℂ := i.1.1
theorem basisVector_eigen (b : Background T) (i : EigenIndex b) :
    weightedGraph b (basisVector b i) (eigenvalue b i • basisVector b i) :=
  (localBasis b i.1 i.2).property
theorem basisVector_norm (b : Background T) (i : EigenIndex b) : ‖basisVector b i‖ = 1 :=
  (localBasis b i.1).orthonormal.norm_eq_one i.2
theorem basisVector_nonzero (b : Background T) (i : EigenIndex b) : basisVector b i ≠ 0 := by
  intro h
  have hn := basisVector_norm b i
  rw [h,norm_zero] at hn
  norm_num at hn
theorem basisVector_real (b : Background T) (i : EigenIndex b) :
    (eigenvalue b i).im = 0 ∧ 0 < (eigenvalue b i).re :=
  graph_eigenvalue_real_positive b _ _ (basisVector_nonzero b i) (basisVector_eigen b i)
theorem basisVector_orthonormal (b : Background T) : Orthonormal ℂ (basisVector b) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨r,i⟩ ⟨s,j⟩
  by_cases h : r=s
  · subst s
    have hh := (orthonormal_iff_ite.mp (localBasis b r).orthonormal) i j
    by_cases hij : i=j
    · subst j
      rw [if_pos (show (Sigma.mk r i : EigenIndex b) = Sigma.mk r i from rfl)]
      rw [if_pos rfl] at hh
      exact hh
    · have hs : (Sigma.mk r i : EigenIndex b) ≠ Sigma.mk r j := by
        intro he
        cases he
        exact hij rfl
      rw [if_neg hs]
      rw [if_neg hij] at hh
      exact hh
  · let a : EigenIndex b := ⟨r,i⟩
    let c : EigenIndex b := ⟨s,j⟩
    have hra : ((r.1.re:ℝ):ℂ) = r.1 := by
      apply Complex.ext <;> simp [show r.1.im=0 from (basisVector_real b a).1]
    have hsc : ((s.1.re:ℝ):ℂ) = s.1 := by
      apply Complex.ext <;> simp [show s.1.im=0 from (basisVector_real b c).1]
    have hr : r.1.re ≠ s.1.re := by
      intro he
      apply h
      apply Subtype.ext
      rw [← hra,← hsc,he]
    have hg := graph_eigen_orthogonal b (basisVector b a) (basisVector b c) r.1.re s.1.re hr
      (by rw [hra]; exact basisVector_eigen b a)
      (by rw [hsc]; exact basisVector_eigen b c)
    have hs : (Sigma.mk r i : EigenIndex b) ≠ Sigma.mk s j := fun he => h (congrArg Sigma.fst he)
    rw [if_neg hs]
    exact hg
end Manuscript15.PeriodicGraphBasisVectors20261202
#print axioms Manuscript15.PeriodicGraphBasisVectors20261202.basisVector_eigen
#print axioms Manuscript15.PeriodicGraphBasisVectors20261202.basisVector_norm
#print axioms Manuscript15.PeriodicGraphBasisVectors20261202.basisVector_nonzero
#print axioms Manuscript15.PeriodicGraphBasisVectors20261202.basisVector_real
#print axioms Manuscript15.PeriodicGraphBasisVectors20261202.basisVector_orthonormal
