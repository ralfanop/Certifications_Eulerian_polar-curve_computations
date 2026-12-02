import Manuscript15.PeriodicConstantEigenmodes20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicConstantEigenSupport20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicConstantInverse20261202
open Manuscript15.PeriodicConstantEigenmodes20261202
variable (T : ℝ) [Fact (0 < T)]

theorem multiplier_eq_iff (d : ℝ) (hd : 0 < d) (n k : ℤ) :
    multiplier d n = multiplier d k ↔ n=k ∨ n= -k := by
  constructor
  · intro h
    have hn := symbol_mul_inverse d hd n
    have hk := symbol_mul_inverse d hd k
    have hz : multiplier d k ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hk
      exact zero_ne_one hk
    rw [h] at hn
    have he : (symbol d n:ℂ) = (symbol d k:ℂ) :=
      mul_right_cancel₀ hz (hn.trans hk.symm)
    have hr : symbol d n = symbol d k := by exact_mod_cast he
    unfold symbol at hr
    have hh : (n:ℝ)^2=(k:ℝ)^2 := by linarith
    have hz' : ((n:ℝ)-(k:ℝ))*((n:ℝ)+(k:ℝ))=0 := by nlinarith
    rcases mul_eq_zero.mp hz' with h1|h2
    · left
      exact_mod_cast (sub_eq_zero.mp h1)
    · right
      have h3 : (n:ℝ)= -(k:ℝ) := by linarith
      exact_mod_cast h3
  · rintro (rfl|h)
    · rfl
    · subst n
      unfold multiplier symbol
      push_cast
      rw [neg_sq]

theorem eigen_support (d : ℝ) (hd : 0 < d) (u : CircleL2 T) (k : ℤ)
    (hu : staticInverse T d hd u = multiplier d k • u) (n : ℤ)
    (hn : n ≠ k) (hk : n ≠ -k) : fourierEquiv T u n=0 := by
  have h := congrArg (fun f : CircleL2 T => fourierEquiv T f n) hu
  rw [static_inverse_coeff,map_smul] at h
  change multiplier d n*fourierEquiv T u n =
    multiplier d k*fourierEquiv T u n at h
  by_contra hz
  have he := (multiplier_eq_iff d hd n k).1 (mul_right_cancel₀ hz h)
  exact he.elim hn hk

theorem zero_mode_support (d : ℝ) (hd : 0 < d) (u : CircleL2 T)
    (hu : staticInverse T d hd u = multiplier d 0 • u) (n : ℤ) (hn : n ≠ 0) :
    fourierEquiv T u n=0 :=
  eigen_support T d hd u 0 hu n hn (by simpa using hn)

theorem zero_eigenvector (d : ℝ) (hd : 0 < d) (u : CircleL2 T)
    (hu : staticInverse T d hd u=0) : u=0 := by
  apply inverse_injective T d hd
  simpa using hu

end Manuscript15.PeriodicConstantEigenSupport20261202
#print axioms Manuscript15.PeriodicConstantEigenSupport20261202.multiplier_eq_iff
#print axioms Manuscript15.PeriodicConstantEigenSupport20261202.eigen_support
#print axioms Manuscript15.PeriodicConstantEigenSupport20261202.zero_mode_support
#print axioms Manuscript15.PeriodicConstantEigenSupport20261202.zero_eigenvector
