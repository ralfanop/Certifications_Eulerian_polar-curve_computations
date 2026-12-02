import Manuscript15.PeriodicWeightedForm20261202

/-! Construct a separate normed space for the energy inner product,
and transport completeness by a genuine uniform equivalence. -/
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicWeightedCoercivity20261202
open Manuscript15.PeriodicWeightedForm20261202

variable {T : ℝ} [Fact (0 < T)]
def EnergySpace (b : Background T) : Type := (↥PeriodicFourierMultiplier20261201.Seq)

instance (b : Background T) : AddCommGroup (EnergySpace b) :=
  inferInstanceAs (AddCommGroup (↥PeriodicFourierMultiplier20261201.Seq))
instance (b : Background T) : Module ℂ (EnergySpace b) :=
  inferInstanceAs (Module ℂ (↥PeriodicFourierMultiplier20261201.Seq))

def core (b : Background T) : InnerProductSpace.Core ℂ (EnergySpace b) :=
  energyCore b

instance (b : Background T) : NormedAddCommGroup (EnergySpace b) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (EnergySpace b) _ _ _ (core b)

instance (b : Background T) : InnerProductSpace ℂ (EnergySpace b) :=
  letI : InnerProductSpace.Core ℂ (EnergySpace b) := core b
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (EnergySpace b))

def toSeq (b : Background T) : EnergySpace b ≃ₗ[ℂ] (↥PeriodicFourierMultiplier20261201.Seq) :=
  LinearEquiv.refl ℂ (↥PeriodicFourierMultiplier20261201.Seq)

theorem energy_norm_sq (b : Background T) (f : EnergySpace b) :
    ‖f‖^2 = (form b (toSeq b f) (toSeq b f)).re := by
  exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f

theorem norm_bounds (b : Background T) (f : EnergySpace b) :
    Real.sqrt (lower T b.m b.amax)*‖toSeq b f‖ ≤ ‖f‖ ∧
      ‖f‖ ≤ Real.sqrt (upper T b.m b.amin)*‖toSeq b f‖ := by
  have h := form_equiv b (toSeq b f)
  rw [← energy_norm_sq b f] at h
  have hl := lower_pos T b.m b.amin b.amax b.hm b.hmin b.hA
  have hu := upper_pos T b.m b.amin b.amax b.hm b.hmin b.hA
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hl.le]
    exact h.1
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hu.le]
    exact h.2

theorem toSeq_bound (b : Background T) (f : EnergySpace b) :
    ‖toSeq b f‖ ≤ (Real.sqrt (lower T b.m b.amax))⁻¹*‖f‖ := by
  have hp := Real.sqrt_pos.2 (lower_pos T b.m b.amin b.amax b.hm b.hmin b.hA)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hp).2 (by simpa [mul_comm] using (norm_bounds b f).1)

def continuousEquiv (b : Background T) : EnergySpace b ≃L[ℂ] (↥PeriodicFourierMultiplier20261201.Seq) :=
  { toSeq b with
    continuous_toFun := ((toSeq b).toLinearMap.mkContinuous _
      (toSeq_bound b)).continuous
    continuous_invFun := ((toSeq b).symm.toLinearMap.mkContinuous _
      (fun f => by simpa using (norm_bounds b ((toSeq b).symm f)).2)).continuous }

theorem energy_complete (b : Background T) : CompleteSpace (EnergySpace b) := by
  let e := continuousEquiv b
  exact (e.isUniformEmbedding.completeSpace_congr e.surjective).2 inferInstance

end Manuscript15.PeriodicWeightedHilbert20261202
#print axioms Manuscript15.PeriodicWeightedHilbert20261202.energy_norm_sq
#print axioms Manuscript15.PeriodicWeightedHilbert20261202.norm_bounds
#print axioms Manuscript15.PeriodicWeightedHilbert20261202.toSeq_bound
#print axioms Manuscript15.PeriodicWeightedHilbert20261202.continuousEquiv
#print axioms Manuscript15.PeriodicWeightedHilbert20261202.energy_complete
