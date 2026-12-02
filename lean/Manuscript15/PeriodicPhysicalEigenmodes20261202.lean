import Manuscript15.PeriodicPhysicalStaticInverse20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicPhysicalEigenmodes20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicPhysicalStaticInverse20261202
open Manuscript15.PeriodicConstantInverse20261202
variable (T : ℝ) [Fact (0 < T)]

def physicalSymbol (d : ℝ) (n : ℤ) : ℝ := d+scaleSq T*(n:ℝ)^2

theorem physicalSymbol_pos (d : ℝ) (hd : 0 < d) (n : ℤ) :
    0 < physicalSymbol T d n := by
  unfold physicalSymbol
  have h := scaleSq_pos T
  positivity

theorem physical_multiplier_exact (d : ℝ) (hd : 0 < d) (n : ℤ) :
    (scaleSq T:ℂ)⁻¹ * multiplier (d/scaleSq T) n =
      ((physicalSymbol T d n:ℂ)⁻¹) := by
  have h := physical_symbol_identity T d hd n
  have he : (physicalSymbol T d n:ℂ) = (d:ℂ)+c T^2*(n:ℂ)^2 := by
    unfold physicalSymbol
    push_cast
    rw [scaleSq_cast]
  rw [← he] at h
  have hn : (physicalSymbol T d n:ℂ) ≠ 0 := by
    exact_mod_cast (physicalSymbol_pos T d hd n).ne'
  apply mul_left_cancel₀ hn
  rw [h,mul_inv_cancel₀ hn]

def physicalMode (n : ℤ) : CircleL2 T := (@fourierBasis T inferInstance) n

theorem physical_mode_eigen (d : ℝ) (hd : 0 < d) (n : ℤ) :
    physicalInverse T d hd (physicalMode T n) =
      ((physicalSymbol T d n:ℂ)⁻¹) • physicalMode T n := by
  apply (fourierEquiv T).injective
  ext j
  rw [physical_inverse_coeff,map_smul,← mul_assoc,physical_multiplier_exact]
  change (physicalSymbol T d j:ℂ)⁻¹ * fourierEquiv T (physicalMode T n) j =
    (physicalSymbol T d n:ℂ)⁻¹ * fourierEquiv T (physicalMode T n) j
  change (physicalSymbol T d j:ℂ)⁻¹ * ((@fourierBasis T inferInstance).repr ((@fourierBasis T inferInstance) n)) j =
    (physicalSymbol T d n:ℂ)⁻¹ * ((@fourierBasis T inferInstance).repr ((@fourierBasis T inferInstance) n)) j
  rw [HilbertBasis.repr_self]
  by_cases h : j=n
  · subst j
    rfl
  · simp [lp.coeFn_single,Pi.single_eq_of_ne h]

theorem physical_inverse_injective (d : ℝ) (hd : 0 < d) :
    Function.Injective (physicalInverse T d hd) := by
  intro u v h
  apply (fourierEquiv T).injective
  ext n
  have hh := congrArg (fun f : CircleL2 T => fourierEquiv T f n) h
  rw [physical_inverse_coeff,physical_inverse_coeff,← mul_assoc,← mul_assoc,
    physical_multiplier_exact,physical_multiplier_exact] at hh
  have hn : (physicalSymbol T d n:ℂ) ≠ 0 := by
    exact_mod_cast (physicalSymbol_pos T d hd n).ne'
  exact mul_left_cancel₀ (inv_ne_zero hn) hh

end Manuscript15.PeriodicPhysicalEigenmodes20261202
#print axioms Manuscript15.PeriodicPhysicalEigenmodes20261202.physicalSymbol_pos
#print axioms Manuscript15.PeriodicPhysicalEigenmodes20261202.physical_multiplier_exact
#print axioms Manuscript15.PeriodicPhysicalEigenmodes20261202.physical_mode_eigen
#print axioms Manuscript15.PeriodicPhysicalEigenmodes20261202.physical_inverse_injective
