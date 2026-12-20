import Mathlib
/-! M15 20261215 DEDEKIND_COMPLETE, prop:penrose-eulerian and
eq:penrose-conformal-energy, eq:penrose-z0-factor. The classical Kerr
area theorem and principal-character factorization are inputs, not
reproved. The finite scalar identities and inequalities are proved here.

Notation revision of 19 December 2026, 15.tex SHA-256
7ea8129df074ae52e82a915cf3b665f5ef17e3f4e30d22a8a6c20b797fd358ca.
The labels above now refer to Proposition 20.1 (p. 415), equation (1822)
(p. 415) and equation (1823) (p. 416). The parameter F is the signed
spin coordinate and argument F is the real parameter s_F. -/
noncomputable section
namespace Manuscript15.PenroseEulerFactor

def A (F : ℝ) := 1/(1+F^2)
def massRatio (F : ℝ) := 1/Real.sqrt (1+F^2)
def reservoir (F : ℝ) := 1-massRatio F
def argument (F : ℝ) := Real.log (1+F^2)/(2*Real.log 2)
def factor (u : ℝ) := 1-Real.exp (-u*Real.log 2)
def spinCoordinate (F : ℝ) := 2*F/(1+F^2)

theorem denominator_pos (F : ℝ) : 0<1+F^2 := by positivity

theorem irreducible_normalisation (F : ℝ) :
    Real.sqrt (A F)=massRatio F := by
  unfold A massRatio
  rw [Real.sqrt_div (by norm_num : 0≤(1:ℝ)),Real.sqrt_one]

theorem mass_ratio_squared (F : ℝ) : massRatio F ^ 2=A F := by
  unfold massRatio A
  rw [div_pow,one_pow,Real.sq_sqrt (denominator_pos F).le]

theorem mass_ratio_positive (F : ℝ) : 0 < massRatio F := by
  unfold massRatio
  exact div_pos (by norm_num) (Real.sqrt_pos.2 (denominator_pos F))

theorem mass_ratio_upper (F : ℝ) : massRatio F≤1 := by
  unfold massRatio
  have h : 1≤Real.sqrt (1+F^2) := by
    have h' := Real.sqrt_le_sqrt (show (1:ℝ)≤1+F^2 by nlinarith [sq_nonneg F])
    simpa using h'
  apply (div_le_iff₀ (Real.sqrt_pos.2 (denominator_pos F))).2
  simpa using h

theorem reservoir_nonnegative (F : ℝ) : 0≤reservoir F := by
  unfold reservoir
  linarith [mass_ratio_upper F]

theorem reservoir_even (F : ℝ) : reservoir (-F)=reservoir F := by
  unfold reservoir massRatio
  rw [neg_sq]

theorem reservoir_zero : reservoir 0=0 := by norm_num [reservoir,massRatio]

theorem reservoir_strict_abs (F G : ℝ) (h : |F| < |G|) :
    reservoir F < reservoir G := by
  have hp : 0 < |G| + |F| := by linarith [abs_nonneg F]
  have hs : F^2 < G^2 := by nlinarith [mul_pos (sub_pos.mpr h) hp,sq_abs F,sq_abs G]
  have hr : Real.sqrt (1+F^2) < Real.sqrt (1+G^2) :=
    Real.sqrt_lt_sqrt (denominator_pos F).le (by linarith)
  have hm : massRatio G < massRatio F := by
    unfold massRatio
    apply (div_lt_div_iff₀ (Real.sqrt_pos.2 (denominator_pos G))
      (Real.sqrt_pos.2 (denominator_pos F))).2
    simpa using hr
  unfold reservoir
  linarith

theorem reservoir_extremal : reservoir 1=1-1/Real.sqrt 2 := by norm_num [reservoir,massRatio]

theorem reservoir_extremal_bound (F : ℝ) (h : |F|≤1) :
    reservoir F≤1-1/Real.sqrt 2 := by
  rw [← reservoir_extremal]
  by_cases he : |F|=1
  · have hs : F^2=1 := by nlinarith [sq_abs F]
    simp [reservoir,massRatio,hs]
  · have hh : |F| < |(1:ℝ)| := by simpa using lt_of_le_of_ne h he
    exact (reservoir_strict_abs F 1 hh).le

theorem argument_nonnegative (F : ℝ) : 0≤argument F := by
  unfold argument
  exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg F])) (by positivity)

theorem argument_upper (F : ℝ) (h : |F|≤1) : argument F≤1/2 := by
  have hs : F^2≤1 := by
    have hh := abs_le.mp h
    nlinarith [mul_nonneg (show 0≤1-F by linarith) (show 0≤1+F by linarith)]
  have hl := Real.strictMonoOn_log.monotoneOn (show 1+F^2∈Set.Ioi (0:ℝ) by exact denominator_pos F)
    (show (2:ℝ)∈Set.Ioi (0:ℝ) by norm_num) (by linarith : 1+F^2≤2)
  unfold argument
  apply (div_le_iff₀ (by positivity : 0<2*Real.log 2)).2
  linarith

theorem argument_extremal : argument 1=1/2 := by
  unfold argument
  have h : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  norm_num
  field_simp [h]

theorem argument_exponent (F : ℝ) :
    -argument F*Real.log 2= -Real.log (1+F^2)/2 := by
  unfold argument
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))] <;> ring

theorem exp_half_log (F : ℝ) :
    Real.exp (Real.log (1+F^2)/2)=Real.sqrt (1+F^2) := by
  have hp := denominator_pos F
  have he : (Real.exp (Real.log (1+F^2)/2))^2=1+F^2 := by
    rw [pow_two,← Real.exp_add,show Real.log (1+F^2)/2+Real.log (1+F^2)/2=Real.log (1+F^2) by ring,Real.exp_log hp]
  have hs := Real.sq_sqrt hp.le
  have hn := Real.sqrt_nonneg (1+F^2)
  have hpos := Real.exp_pos (Real.log (1+F^2)/2)
  have hz : (Real.exp (Real.log (1+F^2)/2)-Real.sqrt (1+F^2))*
      (Real.exp (Real.log (1+F^2)/2)+Real.sqrt (1+F^2))=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h <;> linarith

theorem factor_identification (F : ℝ) : factor (argument F)=reservoir F := by
  unfold factor reservoir massRatio
  rw [argument_exponent,show -Real.log (1+F^2)/2= -(Real.log (1+F^2)/2) by ring,Real.exp_neg,exp_half_log,one_div]

theorem factor_three : factor 3=7/8 := by
  unfold factor
  have h : Real.exp (-3*Real.log 2)=1/8 := by
    rw [show -3*Real.log 2= -(Real.log 2+Real.log 2+Real.log 2) by ring,
      Real.exp_neg,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : 0<(2:ℝ))]
    norm_num
  rw [h]
  norm_num

theorem factor_half : factor (1/2)=1-1/Real.sqrt 2 := by
  rw [← argument_extremal,factor_identification,reservoir_extremal]

theorem quotient_from_factorization (L Z : ℂ) (u : ℝ) (hZ : Z≠0)
    (h : L=(factor u:ℂ)*Z) : L/Z=(factor u:ℂ) := by
  rw [h]
  field_simp [hZ]

theorem spin_inversion_bound (F : ℝ) : |spinCoordinate F|≤1 := by
  unfold spinCoordinate
  rw [abs_div,abs_of_pos (denominator_pos F),abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  apply (div_le_iff₀ (denominator_pos F)).2
  nlinarith [sq_nonneg (|F|-1),sq_abs F]

theorem spin_complement (F : ℝ) (h : |F|≤1) :
    Real.sqrt (1-spinCoordinate F ^ 2)=(1-F^2)/(1+F^2) := by
  have hs : F^2≤1 := by
    have hh := abs_le.mp h
    nlinarith [mul_nonneg (show 0≤1-F by linarith) (show 0≤1+F by linarith)]
  have he : 1-spinCoordinate F ^ 2=((1-F^2)/(1+F^2))^2 := by
    unfold spinCoordinate
    field_simp [ne_of_gt (denominator_pos F)] <;> ring
  rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg (div_nonneg (by linarith) (denominator_pos F).le)]

theorem half_angle_reservoir (F : ℝ) (h : Real.cos (Real.arctan F)=massRatio F) :
    reservoir F=2*Real.sin (Real.arctan F/2)^2 := by
  unfold reservoir
  rw [← h]
  have he := Real.cos_two_mul (Real.arctan F/2)
  rw [show 2*(Real.arctan F/2)=Real.arctan F by ring] at he
  linarith [Real.sin_sq_add_cos_sq (Real.arctan F/2)]

theorem reversible_energy_from_mass (F M E c : ℝ) (hM : 0<M) (hc : c≠0)
    (hE : E=(M-M*massRatio F)*c^2) :
    E/(M*c^2)=reservoir F := by
  rw [hE]
  unfold reservoir
  field_simp [ne_of_gt hM,hc] <;> ring

end Manuscript15.PenroseEulerFactor

#print axioms Manuscript15.PenroseEulerFactor.denominator_pos
#print axioms Manuscript15.PenroseEulerFactor.irreducible_normalisation
#print axioms Manuscript15.PenroseEulerFactor.mass_ratio_squared
#print axioms Manuscript15.PenroseEulerFactor.mass_ratio_positive
#print axioms Manuscript15.PenroseEulerFactor.mass_ratio_upper
#print axioms Manuscript15.PenroseEulerFactor.reservoir_nonnegative
#print axioms Manuscript15.PenroseEulerFactor.reservoir_even
#print axioms Manuscript15.PenroseEulerFactor.reservoir_zero
#print axioms Manuscript15.PenroseEulerFactor.reservoir_strict_abs
#print axioms Manuscript15.PenroseEulerFactor.reservoir_extremal
#print axioms Manuscript15.PenroseEulerFactor.reservoir_extremal_bound
#print axioms Manuscript15.PenroseEulerFactor.argument_nonnegative
#print axioms Manuscript15.PenroseEulerFactor.argument_upper
#print axioms Manuscript15.PenroseEulerFactor.argument_extremal
#print axioms Manuscript15.PenroseEulerFactor.argument_exponent
#print axioms Manuscript15.PenroseEulerFactor.exp_half_log
#print axioms Manuscript15.PenroseEulerFactor.factor_identification
#print axioms Manuscript15.PenroseEulerFactor.factor_three
#print axioms Manuscript15.PenroseEulerFactor.factor_half
#print axioms Manuscript15.PenroseEulerFactor.quotient_from_factorization
#print axioms Manuscript15.PenroseEulerFactor.spin_inversion_bound
#print axioms Manuscript15.PenroseEulerFactor.spin_complement
#print axioms Manuscript15.PenroseEulerFactor.half_angle_reservoir
#print axioms Manuscript15.PenroseEulerFactor.reversible_energy_from_mass
