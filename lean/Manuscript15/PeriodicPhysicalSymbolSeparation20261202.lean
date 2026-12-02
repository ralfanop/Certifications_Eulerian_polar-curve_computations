import Manuscript15.PeriodicPhysicalEigenmodes20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicPhysicalSymbolSeparation20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicPhysicalStaticInverse20261202
open Manuscript15.PeriodicConstantInverse20261202
open Manuscript15.PeriodicPhysicalEigenmodes20261202
theorem physical_symbol_even (T : ℝ) [Fact (0 < T)] (d : ℝ) (n : ℤ) :
    physicalSymbol T d (-n) = physicalSymbol T d n := by
  unfold physicalSymbol
  push_cast
  ring
theorem physical_symbol_eq_iff (T : ℝ) [Fact (0 < T)] (d : ℝ) (n j : ℤ) :
    physicalSymbol T d n = physicalSymbol T d j ↔ n = j ∨ n = -j := by
  have hp := scaleSq_pos T
  constructor
  · intro h
    unfold physicalSymbol at h
    have hq : (n:ℝ)^2 = (j:ℝ)^2 := by
      apply mul_left_cancel₀ hp.ne'
      linarith
    have hz : ((n:ℝ)-(j:ℝ))*((n:ℝ)+(j:ℝ))=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h1|h2
    · left
      exact_mod_cast (sub_eq_zero.mp h1)
    · right
      have he : (n:ℝ) = -(j:ℝ) := by linarith
      exact_mod_cast he
  · rintro (rfl|rfl)
    · rfl
    · exact physical_symbol_even T d j
theorem physical_symbol_zero_min (T : ℝ) [Fact (0 < T)] (d : ℝ) (n : ℤ) :
    d ≤ physicalSymbol T d n := by
  unfold physicalSymbol
  have hp := scaleSq_pos T
  linarith [mul_nonneg hp.le (sq_nonneg (n:ℝ))]
end Manuscript15.PeriodicPhysicalSymbolSeparation20261202
#print axioms Manuscript15.PeriodicPhysicalSymbolSeparation20261202.physical_symbol_even
#print axioms Manuscript15.PeriodicPhysicalSymbolSeparation20261202.physical_symbol_eq_iff
#print axioms Manuscript15.PeriodicPhysicalSymbolSeparation20261202.physical_symbol_zero_min
