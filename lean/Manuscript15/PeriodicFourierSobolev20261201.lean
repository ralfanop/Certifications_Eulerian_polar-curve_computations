import Manuscript15.PeriodicFourierMultiplier20261201
import Mathlib.Analysis.Fourier.AddCircle

/-! Periodic spectral H1 model on the actual circle L2 space.
The weight sqrt(1+n²) defines a norm equivalent to the usual
periodic H1 norm; identifying the weak derivative and the manuscript's
variable-coefficient energy inner product is a separate obligation. -/
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal
namespace Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierMultiplier20261201

def weight (n : ℤ) : ℝ := Real.sqrt (1+(n:ℝ)^2)
def mult (n : ℤ) : ℂ := ((weight n)⁻¹ : ℝ)

theorem weight_ge_one (n : ℤ) : 1 ≤ weight n := by
  unfold weight
  calc
    1 = Real.sqrt 1 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (n:ℝ)])

theorem weight_pos (n : ℤ) : 0 < weight n :=
  lt_of_lt_of_le zero_lt_one (weight_ge_one n)

theorem weight_ge_abs (n : ℤ) : |(n:ℝ)| ≤ weight n := by
  unfold weight
  calc
    _ = Real.sqrt ((n:ℝ)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

theorem mult_bound (n : ℤ) : ‖mult n‖ ≤ 1 := by
  rw [mult,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (weight_pos n).le)]
  exact inv_le_one_of_one_le₀ (weight_ge_one n)

theorem mult_vanish (ε : ℝ) (he : 0 < ε) :
    ∃ s : Finset ℤ, ∀ n ∉ s, ‖mult n‖ ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨Finset.Icc (-(N:ℤ)) (N:ℤ), ?_⟩
  intro n hn
  have hN' : (1/ε:ℝ) < (N:ℝ) := hN
  have hout : n < -(N:ℤ) ∨ (N:ℤ) < n := by
    rw [Finset.mem_Icc] at hn
    omega
  have habs : (N:ℝ) < |(n:ℝ)| := by
    rcases hout with h | h
    · have h' : (n:ℝ) < -(N:ℝ) := by exact_mod_cast h
      have h0 : (0:ℝ) ≤ (N:ℝ) := by positivity
      rw [abs_of_neg (by linarith : (n:ℝ)<0)]
      linarith
    · have h' : (N:ℝ) < (n:ℝ) := by exact_mod_cast h
      exact h'.trans_le (le_abs_self _)
  have hw : 1/ε < weight n := hN'.trans (habs.trans_le (weight_ge_abs n))
  rw [mult,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (weight_pos n).le),← one_div]
  apply (div_le_iff₀ (weight_pos n)).2
  have hh := (div_lt_iff₀ he).1 hw
  nlinarith

def smoothing : Seq →L[ℂ] Seq :=
  diagonal mult 1 zero_le_one mult_bound

theorem smoothing_compact : IsCompactOperator smoothing :=
  compact_diagonal mult 1 zero_le_one mult_bound mult_vanish

theorem smoothing_apply (f : Seq) (n : ℤ) :
    smoothing f n = mult n*f n := rfl

theorem smoothing_injective : Function.Injective smoothing := by
  intro f g h
  ext n
  have hh := congrArg (fun x : Seq => x n) h
  rw [smoothing_apply,smoothing_apply] at hh
  have hm : mult n ≠ 0 := by
    unfold mult
    exact_mod_cast inv_ne_zero (weight_pos n).ne'
  exact mul_left_cancel₀ hm hh

variable (T : ℝ) [Fact (0 < T)]

abbrev CircleL2 := Lp ℂ 2 (@haarAddCircle T inferInstance)

def fourierEquiv : CircleL2 T ≃ₗᵢ[ℂ] Seq :=
  (@fourierBasis T inferInstance).repr

def inclusion : Seq →L[ℂ] CircleL2 T :=
  (fourierEquiv T).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp smoothing

theorem inclusion_compact : IsCompactOperator (inclusion T) := by
  exact smoothing_compact.clm_comp
    (fourierEquiv T).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem inclusion_injective : Function.Injective (inclusion T) :=
  (fourierEquiv T).symm.injective.comp smoothing_injective

theorem coefficient_inclusion (f : Seq) (n : ℤ) :
    fourierCoeff (inclusion T f) n = mult n*f n := by
  rw [← fourierBasis_repr]
  change fourierEquiv T ((fourierEquiv T).symm (smoothing f)) n = _
  rw [LinearIsometryEquiv.apply_symm_apply,smoothing_apply]

def spectralH1 (f : CircleL2 T) : Prop :=
  Memℓp (fun n : ℤ => (weight n:ℂ)*fourierCoeff f n) 2

theorem weighted_mult (n : ℤ) : (weight n:ℂ)*mult n = 1 := by
  unfold mult
  norm_cast
  exact mul_inv_cancel₀ (weight_pos n).ne'

theorem inclusion_range (f : CircleL2 T) :
    f ∈ Set.range (inclusion T) ↔ spectralH1 T f := by
  constructor
  · rintro ⟨g,rfl⟩
    unfold spectralH1
    have he : (fun n : ℤ => (weight n:ℂ)*fourierCoeff (inclusion T g) n) = fun n => g n := by
      funext n
      rw [coefficient_inclusion,← mul_assoc,weighted_mult,one_mul]
    rw [he]
    exact lp.memℓp g
  · intro hf
    let g : Seq := ⟨fun n => (weight n:ℂ)*fourierCoeff f n,hf⟩
    refine ⟨g,?_⟩
    apply (fourierEquiv T).injective
    ext n
    change (@fourierBasis T inferInstance).repr (inclusion T g) n = (@fourierBasis T inferInstance).repr f n
    rw [fourierBasis_repr, fourierBasis_repr]
    rw [coefficient_inclusion]
    change mult n*((weight n:ℂ)*fourierCoeff f n)=_
    rw [← mul_assoc,mul_comm (mult n),weighted_mult,one_mul]

end Manuscript15.PeriodicFourierSobolev20261201

#print axioms Manuscript15.PeriodicFourierSobolev20261201.weight_ge_one
#print axioms Manuscript15.PeriodicFourierSobolev20261201.weight_pos
#print axioms Manuscript15.PeriodicFourierSobolev20261201.weight_ge_abs
#print axioms Manuscript15.PeriodicFourierSobolev20261201.mult_bound
#print axioms Manuscript15.PeriodicFourierSobolev20261201.mult_vanish
#print axioms Manuscript15.PeriodicFourierSobolev20261201.smoothing_compact
#print axioms Manuscript15.PeriodicFourierSobolev20261201.smoothing_apply
#print axioms Manuscript15.PeriodicFourierSobolev20261201.smoothing_injective
#print axioms Manuscript15.PeriodicFourierSobolev20261201.inclusion_compact
#print axioms Manuscript15.PeriodicFourierSobolev20261201.inclusion_injective
#print axioms Manuscript15.PeriodicFourierSobolev20261201.coefficient_inclusion
#print axioms Manuscript15.PeriodicFourierSobolev20261201.weighted_mult
#print axioms Manuscript15.PeriodicFourierSobolev20261201.inclusion_range
