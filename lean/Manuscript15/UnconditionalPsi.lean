import Mathlib
import Manuscript15.UniformPsiAssembly
import Manuscript15.NormalizedExterior

noncomputable section
open Set MeasureTheory
open Finset (range)

namespace Manuscript15.UnconditionalPsi
open Manuscript15.UniformPsiAssembly

theorem uniform_Psi_unconditional (M : ℕ) (hM : 2048 ≤ M) (he : Even M) :
    |Psi M - ∑ j ∈ range 30, (Manuscript15.CentralSlopeGenerators.c j : ℝ)/(M:ℝ)^j| ≤
      Manuscript15.InnerGaussianRemainder.A Manuscript15.LogCoeffMajorant.beta
        Manuscript15.LogCoeffMajorant.U/(M:ℝ)^30 +
        (5+polyTailConstant)*Real.exp (-(M:ℝ)/12) := by
  have hpos : 0 < M := by omega
  have hposR : (0:ℝ) < M := by exact_mod_cast hpos
  apply uniform_Psi M hM he
  · exact Manuscript15.NormalizedExterior.first_lobe M hpos
  · exact Manuscript15.NormalizedExterior.far_tail M hM he
  · intro r
    have h := Manuscript15.NormalizedExterior.normalized_gaussian_tail ((M:ℝ)/6) (by positivity) r
    convert h using 1 <;> ring

end Manuscript15.UnconditionalPsi

#print axioms Manuscript15.UnconditionalPsi.uniform_Psi_unconditional
