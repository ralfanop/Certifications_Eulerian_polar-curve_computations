import Manuscript15.PeriodicPhysicalSecondDomain20261202
import Manuscript15.PeriodicConstantInverse20261202

noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicPhysicalStaticInverse20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicPhysicalSecondDomain20261202
open Manuscript15.PeriodicSecondWeakDomain20261202
open Manuscript15.PeriodicConstantInverse20261202
variable (T : ℝ) [Fact (0 < T)]

def scaleSq : ℝ := (2*Real.pi/T)^2

theorem scaleSq_pos : 0 < scaleSq T := by
  have ht : 0 < T := Fact.out
  unfold scaleSq
  positivity

theorem scaleSq_cast : (scaleSq T:ℂ) = c T^2 := by
  unfold scaleSq c
  push_cast <;> rfl

def physicalInverse (d : ℝ) (hd : 0 < d) : CircleL2 T →L[ℂ] CircleL2 T :=
  ((scaleSq T:ℂ)⁻¹) • staticInverse T (d/scaleSq T) (div_pos hd (scaleSq_pos T))

theorem physical_inverse_compact (d : ℝ) (hd : 0 < d) :
    IsCompactOperator (physicalInverse T d hd) := by
  unfold physicalInverse
  exact (static_inverse_compact T _ (div_pos hd (scaleSq_pos T))).smul ((scaleSq T:ℂ)⁻¹)

theorem physical_inverse_coeff (d : ℝ) (hd : 0 < d) (f : CircleL2 T) (n : ℤ) :
    fourierEquiv T (physicalInverse T d hd f) n =
      (scaleSq T:ℂ)⁻¹ * (multiplier (d/scaleSq T) n * fourierEquiv T f n) := by
  unfold physicalInverse
  rw [ContinuousLinearMap.smul_apply,repr_smul,static_inverse_coeff]

theorem physical_symbol_identity (d : ℝ) (hd : 0 < d) (n : ℤ) :
    ((d:ℂ)+c T^2*(n:ℂ)^2) *
      ((scaleSq T:ℂ)⁻¹ * multiplier (d/scaleSq T) n) = 1 := by
  have hn : (scaleSq T:ℂ) ≠ 0 := by exact_mod_cast (scaleSq_pos T).ne'
  have h := symbol_mul_inverse (d/scaleSq T) (div_pos hd (scaleSq_pos T)) n
  have he : ((d:ℂ)+c T^2*(n:ℂ)^2) =
      (scaleSq T:ℂ)*(symbol (d/scaleSq T) n:ℂ) := by
    unfold symbol
    push_cast
    rw [← scaleSq_cast]
    field_simp <;> ring
  rw [he]
  calc
    _ = ((scaleSq T:ℂ)*(scaleSq T:ℂ)⁻¹) *
        ((symbol (d/scaleSq T) n:ℂ)*multiplier (d/scaleSq T) n) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hn,h,one_mul]

theorem physical_static_graph (d : ℝ) (hd : 0 < d) (u f : CircleL2 T) :
    u = physicalInverse T d hd f ↔
      physicalSecondModes T u ((d:ℂ) • u-f) := by
  constructor
  · intro h n
    rw [h,map_sub,map_smul]
    change (d:ℂ)*fourierEquiv T (physicalInverse T d hd f) n-fourierEquiv T f n =
      c T^2 * (-(n:ℂ)^2*fourierEquiv T (physicalInverse T d hd f) n)
    rw [physical_inverse_coeff]
    have hh := physical_symbol_identity T d hd n
    linear_combination fourierEquiv T f n * hh
  · intro h
    apply (fourierEquiv T).injective
    ext n
    have hh := h n
    rw [map_sub,map_smul] at hh
    change (d:ℂ)*fourierEquiv T u n-fourierEquiv T f n =
      c T^2 * (-(n:ℂ)^2*fourierEquiv T u n) at hh
    have he : ((d:ℂ)+c T^2*(n:ℂ)^2)*fourierEquiv T u n = fourierEquiv T f n := by
      linear_combination hh
    rw [physical_inverse_coeff,← he]
    calc
      _ = fourierEquiv T u n * 1 := by rw [mul_one]
      _ = _ := by
        have hp := physical_symbol_identity T d hd n
        linear_combination -fourierEquiv T u n * hp

end Manuscript15.PeriodicPhysicalStaticInverse20261202
#print axioms Manuscript15.PeriodicPhysicalStaticInverse20261202.scaleSq_pos
#print axioms Manuscript15.PeriodicPhysicalStaticInverse20261202.scaleSq_cast
#print axioms Manuscript15.PeriodicPhysicalStaticInverse20261202.physical_inverse_compact
#print axioms Manuscript15.PeriodicPhysicalStaticInverse20261202.physical_inverse_coeff
#print axioms Manuscript15.PeriodicPhysicalStaticInverse20261202.physical_symbol_identity
#print axioms Manuscript15.PeriodicPhysicalStaticInverse20261202.physical_static_graph
