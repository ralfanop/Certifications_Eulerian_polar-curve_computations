import Manuscript15.PeriodicConstantEigenSupport20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicConstantEigenspaceSpan20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicConstantInverse20261202
open Manuscript15.PeriodicConstantEigenmodes20261202
open Manuscript15.PeriodicConstantEigenSupport20261202
variable (T : ℝ) [Fact (0 < T)]

theorem mode_coeff_same (n : ℤ) :
    fourierEquiv T (mode T n) n = 1 := by
  rw [mode_coeff]
  simp [lp.coeFn_single]

theorem mode_coeff_other (n j : ℤ) (h : j ≠ n) :
    fourierEquiv T (mode T n) j = 0 := by
  rw [mode_coeff]
  simp [lp.coeFn_single,Pi.single_eq_of_ne h]

theorem zero_eigenspace_span (d : ℝ) (hd : 0 < d) (u : CircleL2 T)
    (hu : staticInverse T d hd u = multiplier d 0 • u) :
    u = (fourierEquiv T u 0) • mode T 0 := by
  apply (fourierEquiv T).injective
  ext j
  rw [map_smul]
  change fourierEquiv T u j = fourierEquiv T u 0 * fourierEquiv T (mode T 0) j
  by_cases h : j=0
  · subst j
    rw [mode_coeff_same,mul_one]
  · rw [mode_coeff_other T 0 j h,mul_zero]
    exact zero_mode_support T d hd u hu j h

theorem pair_eigenspace_span (d : ℝ) (hd : 0 < d) (u : CircleL2 T) (k : ℤ)
    (hk : k ≠ 0) (hu : staticInverse T d hd u = multiplier d k • u) :
    u = (fourierEquiv T u k) • mode T k +
        (fourierEquiv T u (-k)) • mode T (-k) := by
  have hne : k ≠ -k := by omega
  apply (fourierEquiv T).injective
  ext j
  rw [map_add,map_smul,map_smul]
  change fourierEquiv T u j =
    fourierEquiv T u k * fourierEquiv T (mode T k) j +
      fourierEquiv T u (-k) * fourierEquiv T (mode T (-k)) j
  by_cases h1 : j=k
  · subst j
    rw [mode_coeff_same,mode_coeff_other T (-k) k hne,mul_one,mul_zero,add_zero]
  · by_cases h2 : j= -k
    · subst j
      rw [mode_coeff_other T k (-k) (Ne.symm hne),mode_coeff_same,mul_zero,mul_one,zero_add]
    · rw [mode_coeff_other T k j h1,mode_coeff_other T (-k) j h2,mul_zero,mul_zero,add_zero]
      exact eigen_support T d hd u k hu j h1 h2

theorem pair_eigenspace_converse (d : ℝ) (hd : 0 < d) (k : ℤ) (a b : ℂ) :
    staticInverse T d hd (a • mode T k+b • mode T (-k)) =
      multiplier d k • (a • mode T k+b • mode T (-k)) := by
  have h : multiplier d (-k) = multiplier d k :=
    (multiplier_eq_iff d hd (-k) k).2 (Or.inr rfl)
  rw [map_add,map_smul,map_smul,inverse_mode,inverse_mode,h,smul_add]
  simp only [smul_smul]
  rw [mul_comm a (multiplier d k),mul_comm b (multiplier d k)]

end Manuscript15.PeriodicConstantEigenspaceSpan20261202
#print axioms Manuscript15.PeriodicConstantEigenspaceSpan20261202.mode_coeff_same
#print axioms Manuscript15.PeriodicConstantEigenspaceSpan20261202.mode_coeff_other
#print axioms Manuscript15.PeriodicConstantEigenspaceSpan20261202.zero_eigenspace_span
#print axioms Manuscript15.PeriodicConstantEigenspaceSpan20261202.pair_eigenspace_span
#print axioms Manuscript15.PeriodicConstantEigenspaceSpan20261202.pair_eigenspace_converse
