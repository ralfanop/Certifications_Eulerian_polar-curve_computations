import Manuscript15.PeriodicWeightedPivot20261202

/-! The K-weighted pivot with its actual norm and complete Hilbert
structure. The underlying vector space is the circle L2 space. -/
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedPivot20261202
open Manuscript15.ReducedScalarCoercivity20261201

variable {T : ℝ} [Fact (0 < T)]
def PivotSpace (b : Background T) : Type := CircleL2 T

instance (b : Background T) : AddCommGroup (PivotSpace b) :=
  inferInstanceAs (AddCommGroup (CircleL2 T))
instance (b : Background T) : Module ℂ (PivotSpace b) :=
  inferInstanceAs (Module ℂ (CircleL2 T))

def core (b : Background T) : InnerProductSpace.Core ℂ (PivotSpace b) :=
  pivotCore b

instance (b : Background T) : NormedAddCommGroup (PivotSpace b) := by
  letI : InnerProductSpace.Core ℂ (PivotSpace b) := core b
  exact InnerProductSpace.Core.toNormedAddCommGroup

instance (b : Background T) : InnerProductSpace ℂ (PivotSpace b) :=
  letI : InnerProductSpace.Core ℂ (PivotSpace b) := core b
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (PivotSpace b))

def toL2 (b : Background T) : PivotSpace b ≃ₗ[ℂ] CircleL2 T :=
  LinearEquiv.refl ℂ (CircleL2 T)

theorem pivot_inner_eq (b : Background T) (u v : PivotSpace b) :
    ⟪u,v⟫_ℂ = pivotInner b (toL2 b u) (toL2 b v) := rfl

theorem pivot_norm_sq (b : Background T) (u : PivotSpace b) :
    ‖u‖^2 = (pivotInner b (toL2 b u) (toL2 b u)).re := by
  exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u

theorem pivot_norm_bounds (b : Background T) (u : PivotSpace b) :
    Real.sqrt (K b.m b.amax 1)*‖toL2 b u‖ ≤ ‖u‖ ∧
      ‖u‖ ≤ Real.sqrt (K b.m b.amin 0)*‖toL2 b u‖ := by
  have h := pivot_equiv b (toL2 b u)
  rw [← pivot_norm_sq b u] at h
  have hl := pivot_lower_pos b
  have hu := K_pos b.m b.amin 0 b.hm b.hmin (le_refl 0)
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hl.le]
    exact h.1
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hu.le]
    exact h.2

theorem toL2_bound (b : Background T) (u : PivotSpace b) :
    ‖toL2 b u‖ ≤ (Real.sqrt (K b.m b.amax 1))⁻¹*‖u‖ := by
  have hp := Real.sqrt_pos.2 (pivot_lower_pos b)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hp).2 (by simpa [mul_comm] using (pivot_norm_bounds b u).1)

def pivotEquiv (b : Background T) : PivotSpace b ≃L[ℂ] CircleL2 T :=
  { toL2 b with
    continuous_toFun := ((toL2 b).toLinearMap.mkContinuous _
      (toL2_bound b)).continuous
    continuous_invFun := ((toL2 b).symm.toLinearMap.mkContinuous _
      (fun f => by simpa using (pivot_norm_bounds b ((toL2 b).symm f)).2)).continuous }

theorem pivot_complete (b : Background T) : CompleteSpace (PivotSpace b) := by
  let e := pivotEquiv b
  exact (e.isUniformEmbedding.completeSpace_congr e.surjective).2 inferInstance

end Manuscript15.PeriodicPivotHilbert20261202
#print axioms Manuscript15.PeriodicPivotHilbert20261202.pivot_inner_eq
#print axioms Manuscript15.PeriodicPivotHilbert20261202.pivot_norm_sq
#print axioms Manuscript15.PeriodicPivotHilbert20261202.pivot_norm_bounds
#print axioms Manuscript15.PeriodicPivotHilbert20261202.toL2_bound
#print axioms Manuscript15.PeriodicPivotHilbert20261202.pivotEquiv
#print axioms Manuscript15.PeriodicPivotHilbert20261202.pivot_complete
