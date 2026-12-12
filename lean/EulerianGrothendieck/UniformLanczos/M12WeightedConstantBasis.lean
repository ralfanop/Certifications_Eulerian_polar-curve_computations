import UniformLanczos.M12AllOrderComplexBasis
import UniformLanczos.M12LaplaceScalarMetric

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal InnerProductSpace
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129 (family)
open UniformLanczos.M12AllOrderMoments UniformLanczos.M12AllOrderGram UniformLanczos.M12AllOrderNormalized
open UniformLanczos.M12AllOrderWeightedMeasure UniformLanczos.M12AllOrderRealBasis UniformLanczos.M12AllOrderComplexBasis
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (realEmbed realEmbed_ae)
open UniformLanczos.M12LaplaceScalarMetric
namespace UniformLanczos.M12WeightedConstantBasis

local instance : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc

/-- The zeroth orthogonal polynomial is the constant one and has
unit norm under the actual probability measure. -/
theorem zeroth_normalized (M : ℕ) (hM : 0<M) :
    normalized M hM 0 = (1:ℝ[X]) := by
  have hp : P M hM 0=1 := by unfold P; rw [family]; simp
  have hn : normSq M hM 0=1 := by
    unfold normSq
    rw [hp,mul_one]
    change (∫ x : ℝ, (1:ℝ[X]).eval x*gM M x)=1
    simp only [Polynomial.eval_one,one_mul]
    have h := density_mass_complex M hM
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  simp [normalized,hp,hn]

theorem zeroth_complex_basis_ae (M : ℕ) [h : Fact (0<M)] :
    complexBasis M 0 =ᵐ[weightedMeasure M] (fun _ : supportInterval => (1:ℂ)) := by
  rw [complexBasis_apply]
  unfold complexBasisVector
  filter_upwards [realEmbed_ae M (basisVector M 0),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (weightedMeasure M)
      ((normalized M h.out 0).toContinuousMapOn supportInterval)] with x hx hy
  change realEmbed M (basisVector M 0) x = _
  rw [hx]
  change ((polyImage M (normalized M h.out 0)) x:ℂ)=1
  rw [show polyImage M (normalized M h.out 0) x = (normalized M h.out 0).eval (x:ℝ) from hy,
    zeroth_normalized M h.out]
  simp

theorem zeroth_basis_unitary (M : ℕ) [Fact (0<M)] :
    complexUnitary M (complexBasis M 0) = lp.single 2 (0:ℕ) (1:ℂ) := by
  unfold complexUnitary
  exact HilbertBasis.repr_self _ _

end UniformLanczos.M12WeightedConstantBasis
#print axioms UniformLanczos.M12WeightedConstantBasis.zeroth_normalized
#print axioms UniformLanczos.M12WeightedConstantBasis.zeroth_complex_basis_ae
#print axioms UniformLanczos.M12WeightedConstantBasis.zeroth_basis_unitary
