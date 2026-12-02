import Manuscript15.PeriodicConstantEigenspaceSpan20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicConstantEigenCoordinates20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicConstantEigenmodes20261202
open Manuscript15.PeriodicConstantEigenspaceSpan20261202
variable (T : ℝ) [Fact (0 < T)]

theorem single_coordinate (k : ℤ) (a : ℂ) :
    fourierEquiv T (a • mode T k) k = a := by
  rw [map_smul]
  change a * fourierEquiv T (mode T k) k = a
  rw [mode_coeff_same,mul_one]

theorem pair_first (k : ℤ) (hk : k ≠ 0) (a b : ℂ) :
    fourierEquiv T (a • mode T k+b • mode T (-k)) k = a := by
  have hn : k ≠ -k := by omega
  rw [map_add,map_smul,map_smul]
  change a * fourierEquiv T (mode T k) k +
    b * fourierEquiv T (mode T (-k)) k = a
  rw [mode_coeff_same,mode_coeff_other T (-k) k hn,mul_one,mul_zero,add_zero]

theorem pair_second (k : ℤ) (hk : k ≠ 0) (a b : ℂ) :
    fourierEquiv T (a • mode T k+b • mode T (-k)) (-k) = b := by
  have hn : -k ≠ k := by omega
  rw [map_add,map_smul,map_smul]
  change a * fourierEquiv T (mode T k) (-k) +
    b * fourierEquiv T (mode T (-k)) (-k) = b
  rw [mode_coeff_other T k (-k) hn,mode_coeff_same,mul_zero,mul_one,zero_add]

theorem pair_coordinate_injective (k : ℤ) (hk : k ≠ 0) :
    Function.Injective (fun p : ℂ × ℂ => p.1 • mode T k+p.2 • mode T (-k)) := by
  intro p q h
  apply Prod.ext
  · have hh := congrArg (fun u : CircleL2 T => fourierEquiv T u k) h
    simpa only [pair_first T k hk] using hh
  · have hh := congrArg (fun u : CircleL2 T => fourierEquiv T u (-k)) h
    simpa only [pair_second T k hk] using hh

theorem pair_zero_iff (k : ℤ) (hk : k ≠ 0) (a b : ℂ) :
    a • mode T k+b • mode T (-k)=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    have h1 := congrArg (fun u : CircleL2 T => fourierEquiv T u k) h
    have h2 := congrArg (fun u : CircleL2 T => fourierEquiv T u (-k)) h
    rw [pair_first T k hk,map_zero] at h1
    rw [pair_second T k hk,map_zero] at h2
    exact ⟨by simpa using h1,by simpa using h2⟩
  · rintro ⟨rfl,rfl⟩
    simp

end Manuscript15.PeriodicConstantEigenCoordinates20261202
#print axioms Manuscript15.PeriodicConstantEigenCoordinates20261202.single_coordinate
#print axioms Manuscript15.PeriodicConstantEigenCoordinates20261202.pair_first
#print axioms Manuscript15.PeriodicConstantEigenCoordinates20261202.pair_second
#print axioms Manuscript15.PeriodicConstantEigenCoordinates20261202.pair_coordinate_injective
#print axioms Manuscript15.PeriodicConstantEigenCoordinates20261202.pair_zero_iff
