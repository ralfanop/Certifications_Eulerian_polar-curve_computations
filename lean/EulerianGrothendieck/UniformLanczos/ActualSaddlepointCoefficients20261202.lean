import UniformLanczos.ActualIntegratedPhase20261202
import Mathlib.Algebra.Polynomial.Div

noncomputable section
open Complex Polynomial Finset
open EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders
namespace EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202

/-- Actual rescaled centered phase polynomial in the small parameter.
The quadratic Gaussian is its constant coefficient. -/
def phasePolynomial (s z : ℝ) (N : ℕ) : ℂ[X] :=
  ∑ j ∈ range N, Polynomial.C (bz (j+2) s z)*Polynomial.X^j

theorem phase_eval (s z e : ℝ) (N : ℕ) :
    (phasePolynomial s z N).eval (e:ℂ) =
      ∑ j ∈ range N,bz (j+2) s z*(e:ℂ)^j := by
  simp [phasePolynomial,Polynomial.eval_finset_sum]

theorem phase_coeff (s z : ℝ) (N j : ℕ) :
    (phasePolynomial s z N).coeff j=if j<N then bz (j+2) s z else 0 := by
  classical
  unfold phasePolynomial
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j<N
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hj)).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j≠i := by have := Finset.mem_range.mp hi; omega
    simp [hne,Ne.symm hne]

theorem literal_scaled_phase (s z e : ℝ) (M N : ℕ)
    (hMe : (M:ℝ)*e^2=1) :
    (phasePolynomial s z N).eval (e:ℂ) =
      (M:ℂ)*centeredTaylor s (e*z) N := by
  have hMe' : (M:ℂ)*(e:ℂ)^2=1 := by exact_mod_cast hMe
  rw [phase_eval,centeredTaylor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold bz
  simp only [Complex.ofReal_mul]
  rw [show (e:ℂ)*(z:ℂ)*I=(e:ℂ)*((z:ℂ)*I) by ring,
    mul_pow (e:ℂ) ((z:ℂ)*I),pow_add (e:ℂ) j 2]
  calc
    _ = (M:ℂ)*(e:ℂ)^2*(ac (j+2) s*((z:ℂ)*I)^(j+2)*(e:ℂ)^j) := by rw [hMe',one_mul]
    _ = _ := by ring

theorem phase_constant (s z : ℝ) (N : ℕ) (hN : 0<N) :
    (phasePolynomial s z N).coeff 0 = -((κ 2 s*z^2/2:ℝ):ℂ) := by
  rw [phase_coeff,if_pos hN]
  simp [bz,ac_two,mul_pow,Complex.I_sq]
  <;> push_cast <;> ring

/-- The actual non-Gaussian polynomial and its exponential series,
before truncation by degree in the small parameter. -/
def phasePerturbation (s z : ℝ) (N : ℕ) : ℂ[X] :=
  phasePolynomial s z N-Polynomial.C ((phasePolynomial s z N).coeff 0)

def exponentialPolynomial (s z : ℝ) (N L : ℕ) : ℂ[X] :=
  ∑ m ∈ range L, Polynomial.C ((m.factorial:ℂ)⁻¹)*phasePerturbation s z N^m

theorem perturbation_divisible (s z : ℝ) (N : ℕ) :
    Polynomial.X^1 ∣ phasePerturbation s z N := by
  apply (Polynomial.X_pow_dvd_iff).2
  intro j hj
  have : j=0 := by omega
  subst j
  simp [phasePerturbation]

theorem exponential_eval (s z e : ℝ) (N L : ℕ) :
    (exponentialPolynomial s z N L).eval (e:ℂ) =
      ∑ m ∈ range L, ((phasePerturbation s z N).eval (e:ℂ))^m/(m.factorial:ℂ) := by
  simp [exponentialPolynomial,Polynomial.eval_finset_sum,div_eq_mul_inv,mul_comm]

theorem exponential_polynomial_remainder (s z e : ℝ) (N L : ℕ) :
    ‖Complex.exp ((phasePerturbation s z N).eval (e:ℂ)) -
      (exponentialPolynomial s z N L).eval (e:ℂ)‖ ≤
      ‖(phasePerturbation s z N).eval (e:ℂ)‖^L *
        Real.exp ‖(phasePerturbation s z N).eval (e:ℂ)‖ := by
  rw [exponential_eval]
  exact Complex.norm_exp_sub_sum_le_norm_mul_exp _ _

end EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
#print axioms EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202.phase_eval
#print axioms EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202.phase_coeff
#print axioms EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202.literal_scaled_phase
#print axioms EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202.phase_constant
#print axioms EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202.perturbation_divisible
#print axioms EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202.exponential_eval
#print axioms EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202.exponential_polynomial_remainder
