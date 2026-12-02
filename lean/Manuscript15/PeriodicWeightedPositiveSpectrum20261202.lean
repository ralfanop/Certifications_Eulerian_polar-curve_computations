import Manuscript15.PeriodicWeightedRealization20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicWeightedPositiveSpectrum20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.CoerciveFormGraph20261201
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b

theorem inverse_energy (b : Background T) (u : PivotSpace b) :
    ⟪u,weightedInverse b u⟫_ℂ =
      ⟪(pivotEmbedding b).adjoint u,(pivotEmbedding b).adjoint u⟫_ℂ := by
  change ⟪u,pivotEmbedding b ((pivotEmbedding b).adjoint u)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem adjoint_nonzero (b : Background T) (u : PivotSpace b) (hu : u ≠ 0) :
    (pivotEmbedding b).adjoint u ≠ 0 := by
  intro h
  apply hu
  apply weighted_inverse_injective b
  change pivotEmbedding b ((pivotEmbedding b).adjoint u) = weightedInverse b 0
  rw [h,map_zero,map_zero]

theorem inverse_positive (b : Background T) (u : PivotSpace b) (hu : u ≠ 0) :
    0 < RCLike.re ⟪u,weightedInverse b u⟫_ℂ := by
  rw [inverse_energy,inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (adjoint_nonzero b u hu)) 2

theorem eigenvalue_real_positive (b : Background T) (u : PivotSpace b) (hu : u ≠ 0)
    (r : ℂ) (hr : weightedInverse b u = r • u) :
    r.im=0 ∧ 0<r.re := by
  have h := inverse_energy b u
  rw [hr,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have h' : r * ((‖u‖^2:ℝ):ℂ) =
      ((‖(pivotEmbedding b).adjoint u‖^2:ℝ):ℂ) := by
    push_cast <;> exact h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,zero_add,add_zero] at hre him
  have hn : 0 < ‖u‖^2 := pow_pos (norm_pos_iff.mpr hu) 2
  have hp : 0 < ‖(pivotEmbedding b).adjoint u‖^2 :=
    pow_pos (norm_pos_iff.mpr (adjoint_nonzero b u hu)) 2
  constructor
  · exact (mul_eq_zero.mp him).resolve_right hn.ne'
  · by_contra hnon
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnon) hn.le
    linarith

theorem reciprocal_eigenvalue_positive (b : Background T) (u : PivotSpace b)
    (hu : u ≠ 0) (r : ℂ) (hr : weightedInverse b u = r • u) :
    ∃ x : ℝ, 0 < x ∧ weightedGraph b u ((x:ℂ) • u) := by
  obtain ⟨hi,hp⟩ := eigenvalue_real_positive b u hu r hr
  have he : r = (r.re:ℂ) := by apply Complex.ext <;> simp [hi]
  have hn : r ≠ 0 := by rw [he]; exact_mod_cast hp.ne'
  refine ⟨(r.re)⁻¹,inv_pos.mpr hp,?_⟩
  have hg := weighted_eigen_to_graph b r hn u hr
  rw [he] at hg
  exact_mod_cast hg

end Manuscript15.PeriodicWeightedPositiveSpectrum20261202
#print axioms Manuscript15.PeriodicWeightedPositiveSpectrum20261202.inverse_energy
#print axioms Manuscript15.PeriodicWeightedPositiveSpectrum20261202.adjoint_nonzero
#print axioms Manuscript15.PeriodicWeightedPositiveSpectrum20261202.inverse_positive
#print axioms Manuscript15.PeriodicWeightedPositiveSpectrum20261202.eigenvalue_real_positive
#print axioms Manuscript15.PeriodicWeightedPositiveSpectrum20261202.reciprocal_eigenvalue_positive
