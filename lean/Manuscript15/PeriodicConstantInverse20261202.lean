import Manuscript15.PeriodicSecondWeakDomain20261202

/-! Actual constant-potential periodic angular operator. Its inverse
is built as a compact Fourier multiplier; the domain is characterized
by the second weak Fourier derivative, not assumed. -/
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicConstantInverse20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicSecondWeakDomain20261202
variable (T : ℝ) [Fact (0 < T)]

def symbol (d : ℝ) (n : ℤ) : ℝ := d+(n:ℝ)^2
def multiplier (d : ℝ) (n : ℤ) : ℂ := ((symbol d n)⁻¹:ℝ)

theorem symbol_pos (d : ℝ) (hd : 0 < d) (n : ℤ) :
    0 < symbol d n := by
  unfold symbol
  positivity

theorem multiplier_bound (d : ℝ) (hd : 0 < d) (n : ℤ) :
    ‖multiplier d n‖ ≤ d⁻¹ := by
  rw [multiplier,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (symbol_pos d hd n))]
  exact inv_anti₀ hd (by unfold symbol; linarith [sq_nonneg (n:ℝ)])

theorem multiplier_vanish (d : ℝ) (hd : 0 < d) :
    ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℤ, ∀ n ∉ s, ‖multiplier d n‖ ≤ ε := by
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (1/ε))
  refine ⟨Finset.Icc (-(N:ℤ)) (N:ℤ),?_⟩
  intro n hn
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
  have h1 : 1 < |(n:ℝ)| := (lt_of_le_of_lt (le_max_left _ _) hN).trans habs
  have h2 : 1/ε < |(n:ℝ)| := (lt_of_le_of_lt (le_max_right _ _) hN).trans habs
  have h3 : |(n:ℝ)| ≤ (n:ℝ)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr h1.le) (abs_nonneg (n:ℝ))
    rw [sub_mul,one_mul,← pow_two,sq_abs] at hh
    linarith
  have h4 : 1/ε ≤ symbol d n := by unfold symbol; linarith
  rw [multiplier,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (symbol_pos d hd n)),← one_div]
  apply (div_le_iff₀ (symbol_pos d hd n)).2
  have h5 := (div_le_iff₀ he).1 h4
  linarith [h5]

def coeffInverse (d : ℝ) (hd : 0 < d) : Seq →L[ℂ] Seq :=
  diagonal (multiplier d) d⁻¹ (inv_nonneg.mpr hd.le) (multiplier_bound d hd)

def staticInverse (d : ℝ) (hd : 0 < d) : CircleL2 T →L[ℂ] CircleL2 T :=
  (fourierEquiv T).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((coeffInverse d hd).comp (fourierEquiv T).toContinuousLinearEquiv.toContinuousLinearMap)

theorem static_inverse_compact (d : ℝ) (hd : 0 < d) :
    IsCompactOperator (staticInverse T d hd) := by
  have h : IsCompactOperator (coeffInverse d hd) :=
    compact_diagonal (multiplier d) d⁻¹ (inv_nonneg.mpr hd.le)
      (multiplier_bound d hd) (multiplier_vanish d hd)
  exact (h.comp_clm (fourierEquiv T).toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (fourierEquiv T).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem static_inverse_coeff (d : ℝ) (hd : 0 < d) (f : CircleL2 T) (n : ℤ) :
    fourierEquiv T (staticInverse T d hd f) n = multiplier d n*fourierEquiv T f n := by
  change fourierEquiv T ((fourierEquiv T).symm (coeffInverse d hd (fourierEquiv T f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem symbol_mul_inverse (d : ℝ) (hd : 0 < d) (n : ℤ) :
    (symbol d n:ℂ)*multiplier d n = 1 := by
  unfold multiplier
  norm_cast
  exact mul_inv_cancel₀ (symbol_pos d hd n).ne'

theorem static_graph (d : ℝ) (hd : 0 < d) (u f : CircleL2 T) :
    u = staticInverse T d hd f ↔ secondModes T u ((d:ℂ) • u-f) := by
  have hs (n : ℤ) : (symbol d n:ℂ) = (d:ℂ)+(n:ℂ)^2 := by
    unfold symbol
    push_cast <;> rfl
  constructor
  · intro h n
    rw [h,map_sub,map_smul]
    change (d:ℂ)*fourierEquiv T (staticInverse T d hd f) n-fourierEquiv T f n = _
    rw [static_inverse_coeff]
    have hh := symbol_mul_inverse d hd n
    rw [hs] at hh
    linear_combination (fourierEquiv T f n)*hh
  · intro h
    apply (fourierEquiv T).injective
    ext n
    have hh := h n
    rw [map_sub,map_smul] at hh
    change (d:ℂ)*fourierEquiv T u n-fourierEquiv T f n = _ at hh
    have he : (symbol d n:ℂ)*fourierEquiv T u n = fourierEquiv T f n := by
      rw [hs]
      linear_combination hh
    rw [static_inverse_coeff,← he]
    rw [← mul_assoc,mul_comm (multiplier d n),symbol_mul_inverse d hd n,one_mul]

end Manuscript15.PeriodicConstantInverse20261202
#print axioms Manuscript15.PeriodicConstantInverse20261202.symbol_pos
#print axioms Manuscript15.PeriodicConstantInverse20261202.multiplier_bound
#print axioms Manuscript15.PeriodicConstantInverse20261202.multiplier_vanish
#print axioms Manuscript15.PeriodicConstantInverse20261202.static_inverse_compact
#print axioms Manuscript15.PeriodicConstantInverse20261202.static_inverse_coeff
#print axioms Manuscript15.PeriodicConstantInverse20261202.symbol_mul_inverse
#print axioms Manuscript15.PeriodicConstantInverse20261202.static_graph
