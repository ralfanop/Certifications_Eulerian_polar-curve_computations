import Manuscript15.PeriodicPhysicalSymbolSeparation20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicPhysicalReciprocalSpectrum20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicPhysicalStaticInverse20261202
open Manuscript15.PeriodicConstantInverse20261202
open Manuscript15.PeriodicPhysicalEigenmodes20261202
open Manuscript15.PeriodicPhysicalSymbolSeparation20261202
theorem physical_reciprocal_pos (T : ℝ) [Fact (0 < T)] (d : ℝ) (hd : 0 < d) (n : ℤ) :
    0 < (physicalSymbol T d n)⁻¹ :=
  inv_pos.mpr (physicalSymbol_pos T d hd n)
theorem physical_reciprocal_le (T : ℝ) [Fact (0 < T)] (d : ℝ) (hd : 0 < d) (n : ℤ) :
    (physicalSymbol T d n)⁻¹ ≤ d⁻¹ :=
  inv_anti₀ hd (physical_symbol_zero_min T d n)
theorem physical_reciprocal_equal_iff (T : ℝ) [Fact (0 < T)] (d : ℝ) (n j : ℤ) :
    (physicalSymbol T d n)⁻¹ = (physicalSymbol T d j)⁻¹ ↔ n = j ∨ n = -j := by
  rw [inv_inj, physical_symbol_eq_iff]
end Manuscript15.PeriodicPhysicalReciprocalSpectrum20261202
#print axioms Manuscript15.PeriodicPhysicalReciprocalSpectrum20261202.physical_reciprocal_pos
#print axioms Manuscript15.PeriodicPhysicalReciprocalSpectrum20261202.physical_reciprocal_le
#print axioms Manuscript15.PeriodicPhysicalReciprocalSpectrum20261202.physical_reciprocal_equal_iff
