import Manuscript15.PeriodicWeakFourierDomain20261202

/-! Exact second angular derivative domain, characterized by Fourier
coefficients of arbitrary L2 fields. Construct the intermediate
first derivative by square summability rather than assume existence. -/
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicSecondWeakDomain20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeakFourierDomain20261202

variable (T : ℝ) [Fact (0 < T)]

def secondModes (u w : CircleL2 T) : Prop :=
  ∀ n : ℤ, fourierEquiv T w n = -(n:ℂ)^2*fourierEquiv T u n

theorem first_sq_le (n : ℤ) (z : ℂ) :
    ‖Complex.I*(n:ℂ)*z‖^2 ≤ ‖z‖^2+‖(-(n:ℂ)^2)*z‖^2 := by
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,
    norm_mul,norm_neg,norm_pow,Complex.norm_intCast]
  have hn : 0 ≤ |(n:ℝ)| := abs_nonneg _
  have h : |(n:ℝ)|^2 ≤ 1+|(n:ℝ)|^4 := by
    nlinarith [sq_nonneg (|(n:ℝ)|^2-1)]
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (‖z‖))
  nlinarith [hh]

theorem intermediate_summable (u w : CircleL2 T) (h : secondModes T u w) :
    Memℓp (fun n : ℤ => Complex.I*(n:ℂ)*fourierEquiv T u n) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).2
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => ?_) ((sq_summable (fourierEquiv T u)).add (sq_summable (fourierEquiv T w)))
  rw [h n]
  exact first_sq_le n _

def intermediate (u w : CircleL2 T) (h : secondModes T u w) : CircleL2 T :=
  (fourierEquiv T).symm ⟨fun n => Complex.I*(n:ℂ)*fourierEquiv T u n,
    intermediate_summable T u w h⟩

theorem intermediate_first (u w : CircleL2 T) (h : secondModes T u w) :
    weakModes T u (intermediate T u w h) := by
  intro n
  unfold intermediate
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem intermediate_second (u w : CircleL2 T) (h : secondModes T u w) :
    weakModes T (intermediate T u w h) w := by
  intro n
  rw [h n,intermediate_first T u w h n]
  have hi := Complex.I_sq
  calc
    _ = (Complex.I^2)*(n:ℂ)^2*fourierEquiv T u n := by rw [hi]; ring
    _ = _ := by ring

theorem secondModes_iff (u w : CircleL2 T) :
    secondModes T u w ↔ ∃ v : CircleL2 T, weakModes T u v ∧ weakModes T v w := by
  constructor
  · intro h
    exact ⟨intermediate T u w h,intermediate_first T u w h,intermediate_second T u w h⟩
  · rintro ⟨v,hv,hw⟩ n
    rw [hw n,hv n]
    calc
      _ = Complex.I^2*(n:ℂ)^2*fourierEquiv T u n := by ring
      _ = _ := by rw [Complex.I_sq]; ring

theorem secondModes_unique (u w q : CircleL2 T)
    (hw : secondModes T u w) (hq : secondModes T u q) : w=q := by
  apply (fourierEquiv T).injective
  ext n
  exact (hw n).trans (hq n).symm

end Manuscript15.PeriodicSecondWeakDomain20261202
#print axioms Manuscript15.PeriodicSecondWeakDomain20261202.first_sq_le
#print axioms Manuscript15.PeriodicSecondWeakDomain20261202.intermediate_summable
#print axioms Manuscript15.PeriodicSecondWeakDomain20261202.intermediate_first
#print axioms Manuscript15.PeriodicSecondWeakDomain20261202.intermediate_second
#print axioms Manuscript15.PeriodicSecondWeakDomain20261202.secondModes_iff
#print axioms Manuscript15.PeriodicSecondWeakDomain20261202.secondModes_unique
