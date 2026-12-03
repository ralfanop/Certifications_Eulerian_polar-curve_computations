import Manuscript15.PeriodicConstantInverse20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicConstantEigenmodes20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicConstantInverse20261202
variable (T : ℝ) [Fact (0 < T)]

def mode (n : ℤ) : CircleL2 T := (@fourierBasis T inferInstance) n

theorem mode_coeff (n k : ℤ) :
    fourierEquiv T (mode T n) k = (lp.single 2 n (1:ℂ) :
      ↥Manuscript15.PeriodicFourierMultiplier20261201.Seq) k := by
  change (@fourierBasis T inferInstance).repr ((@fourierBasis T inferInstance) n) k = _
  rw [HilbertBasis.repr_self]

theorem inverse_mode (d : ℝ) (hd : 0 < d) (n : ℤ) :
    staticInverse T d hd (mode T n) = multiplier d n • mode T n := by
  apply (fourierEquiv T).injective
  ext k
  rw [static_inverse_coeff,map_smul]
  change multiplier d k*fourierEquiv T (mode T n) k =
    multiplier d n*fourierEquiv T (mode T n) k
  rw [mode_coeff]
  by_cases h : k=n
  · subst k
    rfl
  · simp [lp.coeFn_single,Pi.single_eq_of_ne h]

theorem inverse_injective (d : ℝ) (hd : 0 < d) :
    Function.Injective (staticInverse T d hd) := by
  intro u v h
  apply (fourierEquiv T).injective
  ext n
  have hh := congrArg (fun f : CircleL2 T => fourierEquiv T f n) h
  rw [static_inverse_coeff,static_inverse_coeff] at hh
  have hn : multiplier d n ≠ 0 := by
    intro hz
    have he := symbol_mul_inverse d hd n
    rw [hz,mul_zero] at he
    exact zero_ne_one he
  exact mul_left_cancel₀ hn hh

theorem mode_graph (d : ℝ) (hd : 0 < d) (n : ℤ) :
    mode T n = staticInverse T d hd ((symbol d n:ℂ) • mode T n) := by
  rw [map_smul,inverse_mode,smul_smul,symbol_mul_inverse d hd n,one_smul]

theorem eigenvalue_in_symbol (d : ℝ) (hd : 0 < d) (u : CircleL2 T) (hu : u ≠ 0)
    (r : ℂ) (hr : staticInverse T d hd u = r • u) :
    ∃ n : ℤ, r = multiplier d n := by
  have hn : ∃ n : ℤ, fourierEquiv T u n ≠ 0 := by
    by_contra h
    apply hu
    apply (fourierEquiv T).injective
    ext n
    push_neg at h
    simpa using h n
  obtain ⟨n,hn⟩ := hn
  have h := congrArg (fun f : CircleL2 T => fourierEquiv T f n) hr
  rw [static_inverse_coeff,map_smul] at h
  change multiplier d n*fourierEquiv T u n = r*fourierEquiv T u n at h
  exact ⟨n,(mul_right_cancel₀ hn h).symm⟩

end Manuscript15.PeriodicConstantEigenmodes20261202
#print axioms Manuscript15.PeriodicConstantEigenmodes20261202.mode_coeff
#print axioms Manuscript15.PeriodicConstantEigenmodes20261202.inverse_mode
#print axioms Manuscript15.PeriodicConstantEigenmodes20261202.inverse_injective
#print axioms Manuscript15.PeriodicConstantEigenmodes20261202.mode_graph
#print axioms Manuscript15.PeriodicConstantEigenmodes20261202.eigenvalue_in_symbol
