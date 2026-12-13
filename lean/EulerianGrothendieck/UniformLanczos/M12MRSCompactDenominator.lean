import UniformLanczos.Theorem516MRSAnalytic20261206
import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516MRSAnalytic20261206 UniformLanczos.ActualProfilePhiDerivative20261204
namespace UniformLanczos.M12MRSCompactDenominator

theorem mrs_compact_denominator_margin (S : Set ℝ) (hS : IsCompact S)
    (hpos : S ⊆ Ioi 0) :
    ∃ d : ℝ, 0<d ∧ ∀ a∈S,
      d≤2*deriv UniformLanczos.Profile.H (2*leading a) ∧
      |(2*deriv UniformLanczos.Profile.H (2*leading a))⁻¹|≤d⁻¹ := by
  let D : ℝ → ℝ := fun a => 2*deriv UniformLanczos.Profile.H (2*leading a)
  have hD : ContinuousOn D S := actual_mrs_profiles.2.continuousOn.mono hpos
  by_cases hne : S.Nonempty
  · obtain ⟨a,ha,hmin⟩ := hS.exists_isMinOn hne hD
    have hd : 0<D a := recursive_denominator_positive (hpos ha)
    refine ⟨D a,hd,?_⟩
    intro x hx
    have hp : 0<D x := recursive_denominator_positive (hpos hx)
    have hle : D a≤D x := hmin hx
    change D a≤D x ∧ |(D x)⁻¹|≤(D a)⁻¹
    refine ⟨hle,?_⟩
    rw [abs_of_nonneg (inv_nonneg.mpr hp.le)]
    simpa only [one_div] using (div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) hd hle)
  · refine ⟨1,one_pos,?_⟩
    intro a ha
    exact (hne ⟨a,ha⟩).elim

end UniformLanczos.M12MRSCompactDenominator
#print axioms UniformLanczos.M12MRSCompactDenominator.mrs_compact_denominator_margin
